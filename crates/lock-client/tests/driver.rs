//! Driver tests against the in-memory store, on tokio's paused clock.

use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::Arc;
use std::time::Duration;

use distributed_lock_client::*;

fn cfg() -> Config {
    Config {
        lease: Duration::from_secs(10),
        max_clock_rate_error_ppm: 1_000,
        max_pause: Duration::from_millis(500),
        heartbeat_period: Duration::from_secs(2),
        rpc_timeout: Duration::from_millis(500),
        retry_backoff: Duration::from_millis(50),
    }
}

#[test]
fn hold_time_follows_the_spec_formula() {
    // The largest H with (H + 1)/(1 - ρ) + δ <= (L - 1)/(1 + ρ):
    // (10000 - 1) * 0.999/1.001 - 500 * 0.999 - 1 = 9478.5..., rounded down.
    assert_eq!(cfg().hold().unwrap(), Duration::from_millis(9478));
    let bad = Config {
        heartbeat_period: Duration::from_secs(20),
        ..cfg()
    };
    assert!(LockClient::new(MemStore::new(), bad).is_err());
}

/// The exact hold window `(1 - ρ) * (L / (1 + ρ) - δ)` in nanoseconds, as a
/// real number, for comparison.
fn exact_hold_ns(c: &Config) -> f64 {
    let rho = c.max_clock_rate_error_ppm as f64 / 1e6;
    (1.0 - rho) * (c.lease.as_nanos() as f64 / (1.0 + rho) - c.max_pause.as_nanos() as f64)
}

#[test]
fn sub_millisecond_pause_bounds_round_up() {
    // L = 10 s and ρ = 1000 ppm: H = floor(9999 * 0.999/1.001
    // - ceil(δ) * 0.999) - 1, where 9999 * 0.999/1.001 = 9979.01...
    for (pause, expect_ms) in [
        (Duration::from_nanos(1), 9977),
        (Duration::from_micros(999), 9977),
        (Duration::from_micros(1_001), 9976),
        (Duration::from_millis(500), 9478),
    ] {
        let c = Config {
            max_pause: pause,
            ..cfg()
        };
        let h = c.hold().unwrap();
        assert_eq!(h, Duration::from_millis(expect_ms), "pause {pause:?}");
        // Never above the exact formula.
        assert!(
            (h.as_nanos() as f64) <= exact_hold_ns(&c),
            "pause {pause:?}: {h:?}"
        );
    }
    // A pause of 999 µs must cost as much as 1 ms, not nothing.
    let at = |p| {
        Config {
            max_pause: p,
            ..cfg()
        }
        .hold()
        .unwrap()
    };
    assert_eq!(at(Duration::from_micros(999)), at(Duration::from_millis(1)));
    assert!(at(Duration::from_micros(999)) < at(Duration::ZERO));
}

#[test]
fn sub_millisecond_leases_round_down() {
    let a = Config {
        lease: Duration::from_micros(10_000_999),
        ..cfg()
    };
    assert_eq!(a.hold().unwrap(), cfg().hold().unwrap());
    assert!((a.hold().unwrap().as_nanos() as f64) <= exact_hold_ns(&a));
}

#[test]
fn oversized_durations_are_rejected_not_truncated() {
    for c in [
        Config {
            lease: Duration::MAX,
            ..cfg()
        },
        Config {
            max_pause: Duration::MAX,
            ..cfg()
        },
        Config {
            lease: Duration::from_millis(i64::MAX as u64 + 1),
            ..cfg()
        },
    ] {
        assert!(matches!(c.hold(), Err(Error::Config(_))), "{c:?}");
    }
}

#[test]
fn configurations_that_break_the_timing_rules_are_rejected() {
    // cfg(): hold 9478 ms, heartbeat 2 s, rpc_timeout 500 ms.
    let rejected = |c: Config| {
        assert!(matches!(c.validate(), Err(Error::Config(_))), "{c:?}");
        assert!(
            matches!(LockClient::new(MemStore::new(), c), Err(Error::Config(_))),
            "{c:?}"
        );
    };
    let ms = Duration::from_millis;
    for c in [
        // Renewing (and polling) in a busy loop.
        Config {
            heartbeat_period: Duration::ZERO,
            ..cfg()
        },
        Config {
            heartbeat_period: Duration::from_micros(999),
            ..cfg()
        },
        // Retrying a failing read in a busy loop.
        Config {
            retry_backoff: Duration::ZERO,
            ..cfg()
        },
        // A heartbeat answered just inside its timeout would land after the
        // hold window it extends had run out, once the timers may run 0.1%
        // slow against the raw clock: (8969 + 500) / 0.999 > 9478.
        Config {
            heartbeat_period: ms(8_969),
            ..cfg()
        },
        // With rpc_timeout above the period, a heartbeat goes out only when
        // the previous one is answered, up to rpc_timeout after it was sent:
        // (4735 + 4735) / 0.999 > 9478.
        Config {
            rpc_timeout: ms(4_735),
            ..cfg()
        },
        // A heartbeat period longer than the lease itself.
        Config {
            heartbeat_period: Duration::from_secs(30),
            ..cfg()
        },
        // A clock bound of 100% or more.
        Config {
            max_clock_rate_error_ppm: 1_000_000,
            ..cfg()
        },
        // A lease too short for the pause bound.
        Config {
            lease: ms(400),
            ..cfg()
        },
    ] {
        rejected(c);
    }
    // One millisecond inside each limit is accepted.
    for c in [
        Config {
            heartbeat_period: ms(8_968),
            ..cfg()
        },
        Config {
            rpc_timeout: ms(4_734),
            ..cfg()
        },
        Config {
            heartbeat_period: ms(1),
            retry_backoff: ms(1),
            ..cfg()
        },
    ] {
        assert!(c.validate().is_ok(), "{c:?}");
        assert!(LockClient::new(MemStore::new(), c).is_ok(), "{c:?}");
    }
    assert!(Config::default().validate().is_ok());
}

#[tokio::test(start_paused = true)]
async fn a_client_runs_one_session_per_key() {
    let store = Arc::new(MemStore::new());
    let a = LockClient::with_owner(store.clone(), cfg(), 1)
        .unwrap()
        .with_tokio_clock();
    let b = LockClient::with_owner(store.clone(), cfg(), 2)
        .unwrap()
        .with_tokio_clock();
    let lease = a
        .acquire("k", Duration::from_secs(1))
        .await
        .unwrap()
        .unwrap();
    // A second session on the same key from the same client is refused,
    // without touching the store.
    let v = store.get("k").unwrap().record.version;
    assert_eq!(
        a.acquire("k", Duration::from_secs(1)).await.unwrap_err(),
        Error::KeyInUse("k".into())
    );
    assert_eq!(store.get("k").unwrap().record.version, v);
    // Other keys, and other clients, are unaffected.
    let other = a
        .acquire("j", Duration::from_secs(1))
        .await
        .unwrap()
        .unwrap();
    assert!(b
        .acquire("k", Duration::from_millis(100))
        .await
        .unwrap()
        .is_none());
    // Releasing frees the key at once.
    lease.release().await.unwrap();
    let again = a
        .acquire("k", Duration::from_secs(1))
        .await
        .unwrap()
        .unwrap();
    // So does dropping the Lease. The store still names A, which then waits
    // out one lease before taking the lock from itself.
    drop(again);
    assert!(a
        .acquire("k", Duration::from_secs(12))
        .await
        .unwrap()
        .is_some());
    drop(other);

    // An acquire in progress holds the key too, until it ends or is dropped.
    let lease_b = b
        .acquire("w", Duration::from_secs(1))
        .await
        .unwrap()
        .unwrap();
    let waiting = a.acquire("w", Duration::from_secs(5));
    tokio::pin!(waiting);
    assert!(tokio::time::timeout(Duration::from_secs(1), &mut waiting)
        .await
        .is_err());
    assert_eq!(
        a.acquire("w", Duration::from_secs(1)).await.unwrap_err(),
        Error::KeyInUse("w".into())
    );
    assert!(waiting.await.unwrap().is_none());
    let cancelled = a.acquire("w", Duration::from_secs(5));
    assert!(tokio::time::timeout(Duration::from_secs(1), cancelled)
        .await
        .is_err());
    assert!(matches!(
        a.acquire("w", Duration::from_millis(10)).await,
        Ok(None)
    ));
    drop(lease_b);
}

#[tokio::test(start_paused = true)]
async fn acquire_renew_release() {
    let store = Arc::new(MemStore::new());
    let a = LockClient::with_owner(store.clone(), cfg(), 1)
        .unwrap()
        .with_tokio_clock();
    let b = LockClient::with_owner(store.clone(), cfg(), 2)
        .unwrap()
        .with_tokio_clock();

    let lease = a
        .acquire("k", Duration::from_secs(1))
        .await
        .unwrap()
        .unwrap();
    assert_eq!(lease.fence(), 1);
    assert!(lease.is_valid());

    // Heartbeats keep the lease valid well past one lease duration.
    tokio::time::sleep(Duration::from_secs(30)).await;
    assert!(lease.is_valid());
    assert_eq!(lease.status(), LeaseStatus::Held);
    let v = store.get("k").unwrap().record.version;
    assert!(v > 10, "expected heartbeats, version is {v}");

    // B cannot take a live lock.
    assert!(b
        .acquire("k", Duration::from_secs(15))
        .await
        .unwrap()
        .is_none());

    lease.release().await.unwrap();
    let released = store.get("k").unwrap().record;
    assert!(released.released);

    // A released lock is free at once, with a larger fence.
    let start = tokio::time::Instant::now();
    let lease_b = b
        .acquire("k", Duration::from_secs(1))
        .await
        .unwrap()
        .unwrap();
    assert!(start.elapsed() < Duration::from_secs(1));
    assert_eq!(lease_b.fence(), released.version + 1);
}

#[tokio::test(start_paused = true)]
async fn crashed_holder_expires_after_one_lease() {
    let store = Arc::new(MemStore::new());
    let a = LockClient::with_owner(store.clone(), cfg(), 1)
        .unwrap()
        .with_tokio_clock();
    let b = LockClient::with_owner(store.clone(), cfg(), 2)
        .unwrap()
        .with_tokio_clock();
    let lease = a
        .acquire("k", Duration::from_secs(1))
        .await
        .unwrap()
        .unwrap();
    drop(lease); // stops heartbeats without releasing

    let start = tokio::time::Instant::now();
    let lease_b = b
        .acquire("k", Duration::from_secs(30))
        .await
        .unwrap()
        .unwrap();
    assert!(start.elapsed() >= Duration::from_secs(10));
    assert!(start.elapsed() < Duration::from_secs(12));
    assert_eq!(lease_b.fence(), 2);
}

#[tokio::test(start_paused = true)]
async fn acquire_gives_up_by_its_deadline() {
    let store = Arc::new(MemStore::new());
    let a = LockClient::with_owner(store.clone(), cfg(), 1)
        .unwrap()
        .with_tokio_clock();
    let b = LockClient::with_owner(store.clone(), cfg(), 2)
        .unwrap()
        .with_tokio_clock();
    let _lease = a
        .acquire("k", Duration::from_secs(1))
        .await
        .unwrap()
        .unwrap();
    let start = tokio::time::Instant::now();
    assert!(b
        .acquire("k", Duration::from_secs(3))
        .await
        .unwrap()
        .is_none());
    // P8: by the deadline plus one rpc timeout.
    assert!(start.elapsed() <= Duration::from_millis(3500));
}

#[tokio::test(start_paused = true)]
async fn a_stolen_lock_is_reported_lost_and_fenced_writes_stop() {
    let store = Arc::new(MemStore::new());
    let a = LockClient::with_owner(store.clone(), cfg(), 1)
        .unwrap()
        .with_tokio_clock();
    let mut lease = a
        .acquire("k", Duration::from_secs(1))
        .await
        .unwrap()
        .unwrap();
    let guard = lease.guard().unwrap();
    assert_eq!(store.fenced("k", guard.owner, guard.fence, || ()), Some(()));

    // Another writer takes the lock behind A's back.
    let cur = store.get("k").unwrap();
    let stolen = StoredRecord {
        record: Record {
            owner: 9,
            fence: cur.record.version + 1,
            version: cur.record.version + 1,
            released: false,
            writer: 99,
        },
        lease_ms: cur.lease_ms,
    };
    assert_eq!(
        store.cas_now("k", Some(cur.record.version), stolen),
        CasOutcome::Ok
    );

    // The old fence no longer passes, whatever A's clock says.
    assert_eq!(store.fenced("k", guard.owner, guard.fence, || ()), None);
    assert_eq!(lease.wait_lost().await, LeaseStatus::Lost);
    assert!(!lease.is_valid());
    assert!(lease.guard().is_none());
}

#[tokio::test(start_paused = true)]
async fn a_longer_lease_in_the_record_is_refused() {
    let store = Arc::new(MemStore::new());
    let long = Config {
        lease: Duration::from_secs(60),
        ..cfg()
    };
    let a = LockClient::with_owner(store.clone(), long, 1)
        .unwrap()
        .with_tokio_clock();
    let b = LockClient::with_owner(store.clone(), cfg(), 2)
        .unwrap()
        .with_tokio_clock();
    let _lease = a
        .acquire("k", Duration::from_secs(1))
        .await
        .unwrap()
        .unwrap();
    let err = b.acquire("k", Duration::from_secs(1)).await.unwrap_err();
    assert!(matches!(err, Error::LeaseMismatch { .. }));
}

/// Applies every write but reports every `n`th as Unknown, and every `m`th
/// as applied-then-retried by the SDK (a conflict against itself).
struct Flaky {
    inner: MemStore,
    count: AtomicU32,
}

impl Store for Flaky {
    async fn read(&self, key: &str) -> Result<Option<StoredRecord>, StoreError> {
        self.inner.read(key).await
    }

    async fn cas(&self, key: &str, expect: Option<u64>, new: StoredRecord) -> CasOutcome {
        let n = self.count.fetch_add(1, Ordering::SeqCst);
        let r = self.inner.cas_now(key, expect, new);
        match (n % 3, r) {
            (1, CasOutcome::Ok) => CasOutcome::Unknown("injected".into()),
            (2, CasOutcome::Ok) => self.inner.cas_now(key, expect, new), // the SDK retry
            (_, r) => r,
        }
    }
}

#[tokio::test(start_paused = true)]
async fn ambiguous_and_retried_writes_keep_the_lock() {
    let store = Arc::new(Flaky {
        inner: MemStore::new(),
        count: AtomicU32::new(0),
    });
    let a = LockClient::with_owner(store.clone(), cfg(), 1)
        .unwrap()
        .with_tokio_clock();
    let lease = a
        .acquire("k", Duration::from_secs(1))
        .await
        .unwrap()
        .unwrap();
    tokio::time::sleep(Duration::from_secs(40)).await;
    // Heartbeats hit both fault kinds; none of them looks like a loss.
    assert_eq!(lease.status(), LeaseStatus::Held);
    assert!(lease.is_valid());
    assert!(store.count.load(Ordering::SeqCst) >= 15);
    let r = store.inner.get("k").unwrap().record;
    assert_eq!((r.owner, r.fence), (1, 1));
}

/// Reads either never complete or fail at once; writes are never reached.
struct BrokenReads {
    hang: bool,
    reads: Arc<AtomicU32>,
}

impl BrokenReads {
    fn new(hang: bool) -> Self {
        BrokenReads {
            hang,
            reads: Arc::default(),
        }
    }
}

impl Store for BrokenReads {
    async fn read(&self, _key: &str) -> Result<Option<StoredRecord>, StoreError> {
        self.reads.fetch_add(1, Ordering::SeqCst);
        if self.hang {
            std::future::pending().await
        } else {
            Err(StoreError::Transient("injected".into()))
        }
    }

    async fn cas(&self, _key: &str, _expect: Option<u64>, _new: StoredRecord) -> CasOutcome {
        std::future::pending().await
    }
}

fn p8_cfg() -> Config {
    Config {
        rpc_timeout: Duration::from_millis(500),
        retry_backoff: Duration::from_millis(100),
        ..cfg()
    }
}

#[tokio::test(start_paused = true)]
async fn p8_holds_when_reads_hang() {
    // Each read times out after 500 ms and is retried after a jittered,
    // growing backoff. The worst case is a read that starts exactly at the
    // deadline and times out at 3500 ms; before the fix the driver then
    // slept the backoff and returned later. The jitter differs between
    // owners, so try many until one starts a read at the deadline.
    let mut worst = Duration::ZERO;
    for owner in 1..=400 {
        let c = LockClient::with_owner(BrokenReads::new(true), p8_cfg(), owner)
            .unwrap()
            .with_tokio_clock();
        let start = tokio::time::Instant::now();
        assert!(c
            .acquire("k", Duration::from_secs(3))
            .await
            .unwrap()
            .is_none());
        let took = start.elapsed();
        assert!(
            took <= Duration::from_millis(3501),
            "owner {owner}: P8 bound exceeded: {took:?}"
        );
        worst = worst.max(took);
    }
    // Since issue #20 a retry that would start after `deadline -
    // rpc_timeout` starts then instead, if it can, so few reads start at the
    // deadline itself; the worst case seen comes within 100 ms of the bound.
    assert!(
        worst >= Duration::from_millis(3400),
        "worst case not exercised: {worst:?}"
    );
}

#[tokio::test(start_paused = true)]
async fn p8_holds_when_reads_fail_at_once() {
    // Backoff is cut short at the deadline instead of running past it.
    let c = LockClient::with_owner(BrokenReads::new(false), p8_cfg(), 1)
        .unwrap()
        .with_tokio_clock();
    let start = tokio::time::Instant::now();
    assert!(c
        .acquire("k", Duration::from_secs(3))
        .await
        .unwrap()
        .is_none());
    let took = start.elapsed();
    assert!(took >= Duration::from_secs(3), "{took:?}");
    assert!(took <= Duration::from_millis(3001), "{took:?}");
}

/// Reads that fail at once, for a minute: the driver must back off to about
/// one read per heartbeat period, the rate a waiter polls a healthy store
/// at, instead of retrying every `retry_backoff` (50 ms here, 1,200 reads a
/// minute). A new `acquire` must not reset that.
#[tokio::test(start_paused = true)]
async fn failing_reads_back_off_to_the_polling_rate() {
    for one_long_acquire in [true, false] {
        let store = BrokenReads::new(false);
        let reads = store.reads.clone();
        let c = LockClient::with_owner(store, cfg(), 1)
            .unwrap()
            .with_tokio_clock();
        let start = tokio::time::Instant::now();
        while start.elapsed() < Duration::from_secs(60) {
            let wait = if one_long_acquire { 60 } else { 1 };
            assert!(c
                .acquire("k", Duration::from_secs(wait))
                .await
                .unwrap()
                .is_none());
        }
        let n = reads.load(Ordering::SeqCst);
        // Heartbeat period 2 s, delays jittered between half and all of it:
        // 30 to 60 reads, plus the first ten retries' shorter delays and
        // one read per acquire.
        let acquires = if one_long_acquire { 1 } else { 60 };
        assert!(
            (30..=70 + acquires).contains(&n),
            "{n} reads in a minute (one long acquire: {one_long_acquire})"
        );
    }
}

/// A heartbeat whose resolution takes several periods is not followed by a
/// burst of heartbeats making up for the missed ones.
#[tokio::test(start_paused = true)]
async fn missed_heartbeats_are_not_made_up_in_a_burst() {
    let fast = Config {
        heartbeat_period: Duration::from_secs(1),
        ..cfg()
    };
    let store = Arc::new(Switchable::new());
    let a = LockClient::with_owner(store.clone(), fast, 1)
        .unwrap()
        .with_tokio_clock();
    let start = tokio::time::Instant::now();
    let lease = a
        .acquire("k", Duration::from_secs(1))
        .await
        .unwrap()
        .unwrap();
    // The heartbeat at 1 s is ambiguous and the reads resolving it fail
    // until 6 s; one of the next, at most a period later, finds the record
    // unchanged, inside the hold window (9.4 s).
    store.set(PARTITIONED);
    tokio::time::sleep_until(start + Duration::from_secs(6)).await;
    store.set(WORKING);
    tokio::time::sleep_until(start + Duration::from_secs(12)).await;
    assert_eq!(lease.status(), LeaseStatus::Held);
    let at = store.cas_at.lock().unwrap().clone();
    let after: Vec<_> = at
        .iter()
        .filter(|t| **t >= start + Duration::from_secs(6))
        .map(|t| t.duration_since(start).as_millis())
        .collect();
    assert!(
        after.len() >= 4,
        "heartbeats after recovery at {after:?} ms"
    );
    for w in after.windows(2) {
        assert!(
            w[1] - w[0] >= 1_000,
            "heartbeats {} ms apart after recovery: {after:?} ms",
            w[1] - w[0]
        );
    }
    drop(lease);
}

#[tokio::test(start_paused = true)]
async fn an_unrepresentable_wait_means_no_deadline() {
    let c = LockClient::with_owner(MemStore::new(), cfg(), 1)
        .unwrap()
        .with_tokio_clock();
    // Duration::MAX used to be truncated to a u64 and added unchecked.
    let lease = c.acquire("k", Duration::MAX).await.unwrap().unwrap();
    assert_eq!(lease.fence(), 1);
}

/// A store that works until a test switches it to a failure mode.
struct Switchable {
    inner: MemStore,
    mode: std::sync::atomic::AtomicU8,
    /// When each conditional write arrived.
    cas_at: std::sync::Mutex<Vec<tokio::time::Instant>>,
}

const WORKING: u8 = 0;
/// Writes are ambiguous and reads fail, as in a long partition.
const PARTITIONED: u8 = 1;
/// Writes fail fatally.
const FATAL: u8 = 2;

impl Switchable {
    fn new() -> Self {
        Switchable {
            inner: MemStore::new(),
            mode: std::sync::atomic::AtomicU8::new(WORKING),
            cas_at: std::sync::Mutex::new(Vec::new()),
        }
    }

    fn set(&self, mode: u8) {
        self.mode.store(mode, Ordering::SeqCst);
    }
}

impl Store for Switchable {
    async fn read(&self, key: &str) -> Result<Option<StoredRecord>, StoreError> {
        match self.mode.load(Ordering::SeqCst) {
            PARTITIONED => Err(StoreError::Transient("injected".into())),
            _ => self.inner.read(key).await,
        }
    }

    async fn cas(&self, key: &str, expect: Option<u64>, new: StoredRecord) -> CasOutcome {
        self.cas_at
            .lock()
            .unwrap()
            .push(tokio::time::Instant::now());
        match self.mode.load(Ordering::SeqCst) {
            PARTITIONED => CasOutcome::Unknown("injected".into()),
            FATAL => CasOutcome::Fatal("injected fatal".into()),
            _ => self.inner.cas(key, expect, new).await,
        }
    }
}

/// Acquires "k" at time 0 and puts the store into `mode`, so the heartbeat
/// at 2 s is the first to see it.
async fn held_then(mode: u8) -> (Arc<Switchable>, Lease) {
    let store = Arc::new(Switchable::new());
    let a = LockClient::with_owner(store.clone(), cfg(), 1)
        .unwrap()
        .with_tokio_clock();
    let lease = a
        .acquire("k", Duration::from_secs(1))
        .await
        .unwrap()
        .unwrap();
    store.set(mode);
    (store, lease)
}

#[tokio::test(start_paused = true)]
async fn release_gives_up_on_a_heartbeat_that_never_resolves() {
    let start = tokio::time::Instant::now();
    let (store, lease) = held_then(PARTITIONED).await;
    // The heartbeat at 2 s is ambiguous; every read after it fails.
    tokio::time::sleep(Duration::from_secs(3)).await;
    assert_eq!(lease.status(), LeaseStatus::Held);
    let r = tokio::time::timeout(Duration::from_secs(60), lease.release())
        .await
        .expect("release hung behind the heartbeat's resolution reads");
    assert!(matches!(r, Err(Error::NotReleased(_))), "{r:?}");
    // It gave up when the lease ran out (hold = 9478 ms), not earlier.
    let took = start.elapsed();
    assert!(took >= Duration::from_millis(9478), "{took:?}");
    assert!(took <= Duration::from_millis(9600), "{took:?}");
    assert!(!store.inner.get("k").unwrap().record.released);
}

#[tokio::test(start_paused = true)]
async fn release_waits_for_a_heartbeat_that_resolves_in_time() {
    let (store, lease) = held_then(PARTITIONED).await;
    tokio::time::sleep(Duration::from_secs(3)).await;
    let release = tokio::spawn(lease.release());
    tokio::time::sleep(Duration::from_secs(2)).await;
    assert!(!release.is_finished());
    // The partition heals before the lease runs out: the resolution read
    // finds the heartbeat did not land, and the release goes ahead.
    store.set(WORKING);
    release.await.unwrap().unwrap();
    assert!(store.inner.get("k").unwrap().record.released);
}

#[tokio::test(start_paused = true)]
async fn release_after_a_fatal_heartbeat_reports_the_failure() {
    let (store, mut lease) = held_then(FATAL).await;
    assert!(matches!(lease.wait_lost().await, LeaseStatus::Failed(_)));
    // The failed session hands out no fence and is not valid, although its
    // last confirmed lease would not have run out yet.
    assert_eq!(lease.guard(), None);
    assert!(!lease.is_valid());
    store.set(WORKING);
    assert_eq!(
        lease.release().await,
        Err(Error::Store("injected fatal".into()))
    );
    assert!(!store.inner.get("k").unwrap().record.released);
}

#[tokio::test(start_paused = true)]
async fn release_during_a_fatal_heartbeat_reports_the_failure() {
    // A store whose heartbeat write hangs for a while, then fails fatally.
    struct SlowFatal(MemStore, std::sync::atomic::AtomicBool);
    impl Store for SlowFatal {
        async fn read(&self, key: &str) -> Result<Option<StoredRecord>, StoreError> {
            self.0.read(key).await
        }
        async fn cas(&self, key: &str, expect: Option<u64>, new: StoredRecord) -> CasOutcome {
            if self.1.load(Ordering::SeqCst) {
                tokio::time::sleep(Duration::from_millis(400)).await;
                CasOutcome::Fatal("injected fatal".into())
            } else {
                self.0.cas(key, expect, new).await
            }
        }
    }
    let store = Arc::new(SlowFatal(
        MemStore::new(),
        std::sync::atomic::AtomicBool::new(false),
    ));
    let a = LockClient::with_owner(store.clone(), cfg(), 1)
        .unwrap()
        .with_tokio_clock();
    let lease = a
        .acquire("k", Duration::from_secs(1))
        .await
        .unwrap()
        .unwrap();
    store.1.store(true, Ordering::SeqCst);
    // Ask for the release while the 2 s heartbeat's write is outstanding.
    tokio::time::sleep(Duration::from_millis(2_200)).await;
    assert_eq!(
        lease.release().await,
        Err(Error::Store("injected fatal".into()))
    );
}

#[test]
fn sub_millisecond_rpc_timeouts_are_rejected() {
    // P8 promises deadline + rpc_timeout, and the driver may need 1 ms past
    // the deadline to see it pass.
    for t in [
        Duration::ZERO,
        Duration::from_nanos(1),
        Duration::from_micros(999),
    ] {
        let c = Config {
            rpc_timeout: t,
            ..cfg()
        };
        assert!(
            matches!(LockClient::new(MemStore::new(), c), Err(Error::Config(_))),
            "{t:?}"
        );
    }
    let c = Config {
        rpc_timeout: Duration::from_millis(1),
        ..cfg()
    };
    assert!(LockClient::new(MemStore::new(), c).is_ok());
}

#[tokio::test(start_paused = true)]
async fn p8_holds_at_the_smallest_rpc_timeout() {
    // With rpc_timeout = 1 ms the bound leaves no slack: the last read fails
    // at the deadline, and the driver must see the deadline pass within 1 ms
    // of local time. Checked with fast and slow clocks too, since the bound
    // is on the client's own clock.
    let wait_ms = 3_000u64;
    for hang in [false, true] {
        for ppm in [0i64, 1_000, -1_000] {
            let c = Config {
                rpc_timeout: Duration::from_millis(1),
                retry_backoff: Duration::from_millis(100),
                ..cfg()
            };
            let client = LockClient::with_owner(BrokenReads::new(hang), c, 1)
                .unwrap()
                .with_tokio_clock()
                .with_clock_rate_error(ppm);
            let start = tokio::time::Instant::now();
            assert!(client
                .acquire("k", Duration::from_millis(wait_ms))
                .await
                .unwrap()
                .is_none());
            let took = start.elapsed();
            // deadline + rpc_timeout on the local clock, in real time.
            let local_us = (wait_ms + 1) as i128 * 1_000;
            let rate = 1_000_000 + ppm as i128;
            let bound_us = (local_us * 1_000_000 + rate - 1) / rate;
            let bound = Duration::from_micros(bound_us as u64);
            assert!(
                took <= bound + Duration::from_millis(1),
                "hang {hang}, {ppm} ppm: {took:?} > {bound:?}"
            );
        }
    }
}

#[tokio::test(start_paused = true)]
async fn read_is_bounded_by_the_rpc_timeout() {
    let c = LockClient::with_owner(BrokenReads::new(true), p8_cfg(), 1)
        .unwrap()
        .with_tokio_clock();
    let start = tokio::time::Instant::now();
    assert!(matches!(c.read("k").await, Err(Error::Store(_))));
    assert_eq!(start.elapsed(), Duration::from_millis(500));
}

#[tokio::test(start_paused = true)]
async fn an_outage_ends_the_lease_when_it_runs_out() {
    let start = tokio::time::Instant::now();
    let (store, mut lease) = held_then(PARTITIONED).await;
    // The heartbeat at 2 s is ambiguous and every read after it fails. With
    // no release pending, wait_lost() still returns once the lease is gone.
    let st = tokio::time::timeout(Duration::from_secs(60), lease.wait_lost())
        .await
        .expect("status stayed Held through the outage");
    assert_eq!(st, LeaseStatus::Expired);
    let took = start.elapsed();
    assert!(took >= Duration::from_millis(9478), "{took:?}");
    assert!(took <= Duration::from_millis(9600), "{took:?}");
    assert!(!lease.is_valid());
    assert_eq!(lease.guard(), None);
    assert!(matches!(lease.release().await, Err(Error::NotReleased(_))));
    assert!(!store.inner.get("k").unwrap().record.released);
}

#[tokio::test(start_paused = true)]
async fn a_waiter_takes_over_within_p9_after_a_holder_crash() {
    // The holder heartbeats (version 2) and then crashes. Before waiters
    // polled, the waiter's write at the end of its lease expected version 1,
    // conflicted, and waited a second lease: 17.9 s here.
    let c = cfg();
    let store = Arc::new(MemStore::new());
    let a = LockClient::with_owner(store.clone(), c, 1)
        .unwrap()
        .with_tokio_clock();
    let b = LockClient::with_owner(store.clone(), c, 2)
        .unwrap()
        .with_tokio_clock();
    let lease_a = a
        .acquire("k", Duration::from_secs(1))
        .await
        .unwrap()
        .unwrap();
    let waiter = tokio::spawn(async move {
        let l = b.acquire("k", Duration::from_secs(50)).await.unwrap();
        (l.is_some(), tokio::time::Instant::now())
    });
    tokio::time::sleep(Duration::from_millis(2_100)).await;
    assert_eq!(store.get("k").unwrap().record.version, 2);
    let crash_at = tokio::time::Instant::now();
    drop(lease_a);
    let (acquired, at) = waiter.await.unwrap();
    assert!(acquired);
    // Spec P9: lease * (1+rho)/(1-rho) + poll_interval + 2 * rpc_timeout,
    // with the heartbeat period as the poll interval.
    let rho = c.max_clock_rate_error_ppm as f64 / 1e6;
    let bound = Duration::from_secs_f64(c.lease.as_secs_f64() * (1.0 + rho) / (1.0 - rho))
        + c.heartbeat_period
        + 2 * c.rpc_timeout;
    let took = at - crash_at;
    assert!(took <= bound, "took {took:?}, P9 bound {bound:?}");
}

/// The first write is applied but its reply is lost; reads fail for 10 s
/// after it, so the core resolves its write only after the hold window.
struct SlowResolve {
    inner: MemStore,
    wrote: std::sync::atomic::AtomicBool,
    heal: tokio::time::Instant,
}

impl Store for SlowResolve {
    async fn read(&self, key: &str) -> Result<Option<StoredRecord>, StoreError> {
        if self.wrote.load(Ordering::SeqCst) && tokio::time::Instant::now() < self.heal {
            return Err(StoreError::Transient("unavailable".into()));
        }
        self.inner.read(key).await
    }
    async fn cas(&self, key: &str, expect: Option<u64>, new: StoredRecord) -> CasOutcome {
        let first = !self.wrote.swap(true, Ordering::SeqCst);
        match self.inner.cas(key, expect, new).await {
            CasOutcome::Ok if first => CasOutcome::Unknown("reply lost".into()),
            other => other,
        }
    }
}

/// Issue #1: a write resolved after its lease ran out must not end `acquire`
/// early. While `wait` remains, acquire tries again and gets the lock.
#[tokio::test(start_paused = true)]
async fn acquire_keeps_trying_after_a_slow_resolution() {
    let start = tokio::time::Instant::now();
    let store = SlowResolve {
        inner: MemStore::new(),
        wrote: Default::default(),
        heal: start + Duration::from_secs(10),
    };
    let client = LockClient::with_owner(store, cfg(), 1)
        .unwrap()
        .with_tokio_clock();
    let lease = client
        .acquire("k", Duration::from_secs(30))
        .await
        .unwrap()
        .expect("wait had not run out");
    assert_eq!(lease.fence(), 2);
    assert!(start.elapsed() < Duration::from_secs(30));
    // With a wait too short for resolution plus one lease, None is correct.
}

// Issue #20 (reproducer from the issue).
/// A lease is kept when the store is back seconds before it runs out.
#[tokio::test(start_paused = true)]
async fn a_store_back_before_the_lease_runs_out_keeps_the_lease() {
    /// Records when each read arrives.
    struct Reads(Switchable, std::sync::Mutex<Vec<tokio::time::Instant>>);
    impl Store for Reads {
        async fn read(&self, key: &str) -> Result<Option<StoredRecord>, StoreError> {
            self.1.lock().unwrap().push(tokio::time::Instant::now());
            self.0.read(key).await
        }
        async fn cas(&self, key: &str, expect: Option<u64>, new: StoredRecord) -> CasOutcome {
            self.0.cas(key, expect, new).await
        }
    }
    let c = Config::default();
    let store = Arc::new(Reads(Switchable::new(), Default::default()));
    let a = LockClient::with_owner(store.clone(), c, 18)
        .unwrap()
        .with_tokio_clock();
    let start = tokio::time::Instant::now();
    let mut lease = a.acquire("k", c.lease).await.unwrap().unwrap();
    // The store is down from 4.9 s to 14.0 s; the hold window is 17,960 ms.
    tokio::time::sleep_until(start + Duration::from_millis(4_900)).await;
    store.0.set(PARTITIONED);
    tokio::time::sleep_until(start + Duration::from_secs(14)).await;
    store.0.set(WORKING);
    let _ = tokio::time::timeout_at(start + c.lease, lease.wait_lost()).await;
    let at = store.1.lock().unwrap().clone();
    let reads: Vec<_> = at.iter().map(|t| (*t - start).as_millis()).collect();
    let end = start.elapsed().as_millis();
    let ctx = format!("reads at {reads:?} ms; lease ended at {end} ms");
    assert_eq!(lease.status(), LeaseStatus::Held, "{ctx}");
}

// Issue #14 (reproducer from the issue).
/// A failed read is retried within a heartbeat period, whatever
/// `retry_backoff` is (README, "Retries and load").
#[tokio::test(start_paused = true)]
async fn a_failed_read_is_retried_within_a_heartbeat_period() {
    let c = Config {
        retry_backoff: Duration::from_secs(30),
        ..Config::default()
    };
    let store = Arc::new(Switchable::new());
    let a = LockClient::with_owner(store.clone(), c, 1)
        .unwrap()
        .with_tokio_clock();
    let start = tokio::time::Instant::now();
    let mut lease = a.acquire("k", c.lease).await.unwrap().unwrap();
    // The store is down from 4.9 s to 5.1 s: the heartbeat at 5 s is
    // ambiguous and the read that resolves it fails.
    tokio::time::sleep(Duration::from_millis(4_900)).await;
    store.set(PARTITIONED);
    tokio::time::sleep(Duration::from_millis(200)).await;
    store.set(WORKING);
    let _ = tokio::time::timeout(c.lease, lease.wait_lost()).await;
    let at = store.cas_at.lock().unwrap().clone();
    let writes: Vec<_> = at.iter().map(|t| (*t - start).as_millis()).collect();
    let ctx = format!(
        "writes sent at {writes:?} ms; lease {:?} at {} ms",
        lease.status(),
        start.elapsed().as_millis()
    );
    // No heartbeat is sent while the one at 5 s is unresolved, so the one
    // due at 10 s is on time only if the read was retried within a period.
    assert!(writes.get(2).is_some_and(|&t| t <= 10_000), "{ctx}");
    assert_eq!(lease.status(), LeaseStatus::Held, "{ctx}");
}

// Issue #23 (reproducer from the issue).
/// A failed read that is not retried spends no retry token (README,
/// "Retries and load").
#[tokio::test(start_paused = true)]
async fn a_read_that_is_not_retried_spends_no_retry_token() {
    let mut seen = Vec::new();
    for unretried in [9, 10] {
        let store = Arc::new(Switchable::new());
        let c = LockClient::with_owner(store.clone(), Config::default(), 1)
            .unwrap()
            .with_tokio_clock();
        // Reads fail, and with no wait none of them is retried.
        store.set(PARTITIONED);
        for _ in 0..unretried {
            assert!(c.acquire("k", Duration::ZERO).await.unwrap().is_none());
        }
        // The store answers three requests, which resets the doubling.
        store.set(WORKING);
        let lease = c.acquire("k", Duration::ZERO).await.unwrap().unwrap();
        lease.release().await.unwrap();
        // The lock is free, one read fails, and there are 500 ms to retry it.
        store.set(PARTITIONED);
        let start = tokio::time::Instant::now();
        let (got, ()) = tokio::join!(c.acquire("k", Duration::from_millis(500)), async {
            tokio::time::sleep(Duration::from_millis(1)).await;
            store.set(WORKING);
        });
        seen.push((unretried, got.unwrap().is_some(), start.elapsed()));
    }
    assert!(
        seen.iter().all(|s| s.1),
        "(unretried reads, acquired, after): {seen:?}"
    );
}

// Issue #21 (reproducer from the issue).
/// After one missed heartbeat the overdue one goes out at once and the next
/// a period later (README, "Retries and load").
#[tokio::test(start_paused = true)]
async fn the_heartbeat_after_an_overdue_one_is_a_period_later() {
    let c = Config::default();
    let store = Arc::new(Switchable::new());
    let a = LockClient::with_owner(store.clone(), c, 1)
        .unwrap()
        .with_tokio_clock();
    let start = tokio::time::Instant::now();
    let lease = a.acquire("k", c.lease).await.unwrap().unwrap();
    // The heartbeat at 5 s is ambiguous. It is resolved after the one due at
    // 10 s was missed and before the one due at 15 s.
    store.set(PARTITIONED);
    tokio::time::sleep(Duration::from_secs(12)).await;
    store.set(WORKING);
    tokio::time::sleep(Duration::from_secs(9)).await;
    assert_eq!(lease.status(), LeaseStatus::Held);
    let at = store.cas_at.lock().unwrap().clone();
    let writes: Vec<_> = at.iter().map(|t| (*t - start).as_millis()).collect();
    let period = c.heartbeat_period.as_millis();
    assert!(
        writes.windows(2).all(|w| w[1] - w[0] >= period),
        "writes sent at {writes:?} ms"
    );
}
