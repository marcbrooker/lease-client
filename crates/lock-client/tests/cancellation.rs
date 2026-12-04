//! Cancellation and starvation tests: a future is dropped, or left unpolled,
//! at every await point it has, and the lock must stay safe and recover.
//!
//! The store yields to the scheduler before and after every operation, so a
//! caller can be dropped (or starved) with a request not yet sent, with a
//! write applied but its reply not yet seen, and at every timer wait.
//!
//! For each future the tests ask the two questions from the cancellation
//! review:
//!
//! 1. Is it cancel-safe? Dropped at any await, no invariant breaks: the next
//!    acquirer gets a larger fence, within one lease plus the polling and
//!    rpc slack, and nothing keeps driving the abandoned session.
//! 2. If it must not be cancelled, is it driven by something other than the
//!    caller? A future left unpolled must never end up reporting a lease
//!    that another client has since taken.

use std::future::{poll_fn, Future};
use std::pin::{pin, Pin};
use std::sync::Arc;
use std::task::Poll;
use std::time::Duration;

use distributed_lock_client::*;
use tokio::time::Instant;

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

/// The longest a second client may wait to take a lock from an abandoned
/// session, measured from the moment of abandonment: one lease, one poll
/// interval (at most a lease's worth of heartbeat periods is far looser than
/// the real poll; see spec P9) and four rpc timeouts.
fn takeover_bound(c: &Config) -> Duration {
    c.lease + c.heartbeat_period + 4 * c.rpc_timeout
}

/// A store that gives up the scheduler before and after each operation.
struct YieldStore(Arc<MemStore>);

impl Store for YieldStore {
    async fn read(&self, key: &str) -> Result<Option<StoredRecord>, StoreError> {
        tokio::task::yield_now().await;
        let r = self.0.read(key).await;
        tokio::task::yield_now().await;
        r
    }

    async fn cas(&self, key: &str, expect: Option<u64>, new: StoredRecord) -> CasOutcome {
        tokio::task::yield_now().await;
        let r = self.0.cas(key, expect, new).await;
        tokio::task::yield_now().await;
        r
    }
}

struct World {
    store: Arc<MemStore>,
    a: LockClient<YieldStore>,
    b: LockClient<YieldStore>,
}

fn world() -> World {
    let store = Arc::new(MemStore::new());
    let mk = |owner| {
        LockClient::with_owner(YieldStore(store.clone()), cfg(), owner)
            .unwrap()
            .with_tokio_clock()
    };
    World {
        a: mk(1),
        b: mk(2),
        store,
    }
}

/// Polls `fut` until it completes (`Some`) or has returned `Pending` `k`
/// times (`None`). The future is left where it stopped: dropping it is a
/// cancellation at that await, holding it is a starvation.
async fn advance<F: Future>(mut fut: Pin<&mut F>, k: usize) -> Option<F::Output> {
    let mut pendings = 0;
    poll_fn(|cx| match fut.as_mut().poll(cx) {
        Poll::Ready(out) => Poll::Ready(Some(out)),
        Poll::Pending => {
            pendings += 1;
            if pendings >= k {
                Poll::Ready(None)
            } else {
                Poll::Pending
            }
        }
    })
    .await
}

/// More awaits than any of these futures has; reaching it is a test bug.
const MAX_AWAITS: usize = 500;

/// Takes the lock with `b` and checks the abandoned-session rules: `b`
/// acquires within the takeover bound of `since`, with a fence above every
/// fence the record has carried, and then holds a valid lease.
async fn assert_takeover(w: &World, since: Instant, fence_before: u64, ctx: &str) -> Lease {
    let lease =
        w.b.acquire("k", Duration::from_secs(60))
            .await
            .unwrap_or_else(|e| panic!("{ctx}: b failed: {e:?}"))
            .unwrap_or_else(|| panic!("{ctx}: b did not take over within 60 s"));
    let waited = since.elapsed();
    assert!(
        waited <= takeover_bound(&cfg()),
        "{ctx}: takeover took {waited:?}, bound {:?}",
        takeover_bound(&cfg())
    );
    assert!(
        lease.fence() > fence_before,
        "{ctx}: fence {} not above {fence_before}",
        lease.fence()
    );
    assert!(lease.is_valid(), "{ctx}: b's lease is not valid");
    lease
}

fn fence_of(store: &MemStore) -> u64 {
    store.get("k").map_or(0, |r| r.record.fence)
}

/// `acquire` dropped at every await: the next acquirer takes over within the
/// bound, and the dropped client can acquire again (its key is freed).
#[tokio::test(start_paused = true)]
async fn acquire_dropped_at_every_await_leaves_the_lock_recoverable() {
    let mut completed = false;
    let mut orphans = 0;
    for k in 1..MAX_AWAITS {
        let w = world();
        let ctx = format!("acquire dropped at await {k}");
        {
            let fut = w.a.acquire("k", Duration::from_secs(5));
            let fut = pin!(fut);
            if advance(fut, k).await.is_some() {
                // Ran to the end before the k-th await: every await point
                // has been covered.
                completed = true;
                break;
            }
        } // dropped here
        let since = Instant::now();
        let fence = fence_of(&w.store);
        let orphan = w
            .store
            .get("k")
            .is_some_and(|r| r.record.owner == 1 && !r.record.released);
        let lease = assert_takeover(&w, since, fence, &ctx).await;
        if orphan {
            // Known cost of a cancelled acquire (README, "acquire"): the
            // claim stays until it expires.
            assert!(since.elapsed() >= cfg().lease, "{ctx}: orphan taken early");
            orphans += 1;
        }
        lease.release().await.unwrap();
        // The dropped acquire released its key in this client.
        assert!(
            !matches!(
                w.a.acquire("k", Duration::from_millis(10)).await,
                Err(Error::KeyInUse(_))
            ),
            "{ctx}: key still in use by the dropped acquire"
        );
    }
    assert!(
        completed,
        "acquire never completed within {MAX_AWAITS} awaits"
    );
    assert!(
        orphans > 0,
        "no await point left a claim behind; test is not reaching the write"
    );
}

/// A dropped `acquire` leaves nothing behind that keeps writing: the record
/// does not change after the drop, however long we wait.
#[tokio::test(start_paused = true)]
async fn acquire_dropped_at_every_await_leaves_no_background_driver() {
    for k in 1..MAX_AWAITS {
        let w = world();
        {
            let fut = w.a.acquire("k", Duration::from_secs(5));
            let fut = pin!(fut);
            if advance(fut, k).await.is_some() {
                return;
            }
        }
        // Let any request the drop left in flight land, then watch.
        tokio::task::yield_now().await;
        let settled = w.store.get("k");
        tokio::time::sleep(3 * cfg().lease).await;
        assert_eq!(
            w.store.get("k"),
            settled,
            "acquire dropped at await {k}: the record kept changing"
        );
    }
    panic!("acquire never completed within {MAX_AWAITS} awaits");
}

/// `acquire` dropped at every await while another client holds the lock: the
/// holder is unaffected, and still the only valid one.
#[tokio::test(start_paused = true)]
async fn acquire_dropped_at_every_await_never_disturbs_a_live_holder() {
    for k in 1..MAX_AWAITS {
        let w = world();
        let held =
            w.b.acquire("k", Duration::from_secs(1))
                .await
                .unwrap()
                .unwrap();
        {
            let fut = w.a.acquire("k", Duration::from_secs(30));
            let fut = pin!(fut);
            if advance(fut, k).await.is_some() {
                return;
            }
        }
        tokio::time::sleep(25 * Duration::from_secs(1)).await;
        assert!(
            held.is_valid(),
            "dropped at await {k}: holder lost validity"
        );
        assert_eq!(held.status(), LeaseStatus::Held, "dropped at await {k}");
        let r = w.store.get("k").unwrap().record;
        assert_eq!(r.owner, 2, "dropped at await {k}: record names the loser");
    }
    panic!("acquire never completed within {MAX_AWAITS} awaits");
}

/// `Lease::release` dropped at every await: the lock is either released or
/// expires; the next acquirer gets a larger fence within the bound.
#[tokio::test(start_paused = true)]
async fn release_dropped_at_every_await_leaves_the_lock_recoverable() {
    let mut completed = false;
    for k in 1..MAX_AWAITS {
        let w = world();
        let lease =
            w.a.acquire("k", Duration::from_secs(1))
                .await
                .unwrap()
                .unwrap();
        let fence = lease.fence();
        {
            let fut = lease.release();
            let fut = pin!(fut);
            if advance(fut, k).await.is_some() {
                completed = true;
                break;
            }
        }
        let since = Instant::now();
        let ctx = format!("release dropped at await {k}");
        let b = assert_takeover(&w, since, fence, &ctx).await;
        drop(b);
    }
    assert!(
        completed,
        "release never completed within {MAX_AWAITS} awaits"
    );
}

/// `acquire` that is held but not polled (starved) at every await, for longer
/// than a lease, while another client takes the lock. When it is polled again
/// it returns `None`: never a lease, live or dead, beside the new holder's.
///
/// This is the "relies on the caller to drive it" case: between the claim
/// write and the first poll after it, nothing renews the claim.
#[tokio::test(start_paused = true)]
async fn starved_acquire_never_yields_a_valid_lease_beside_a_new_holder() {
    let mut completed = false;
    for k in 1..MAX_AWAITS {
        let w = world();
        let ctx = format!("acquire starved at await {k}");
        let fut = w.a.acquire("k", Duration::from_secs(5));
        let mut fut = pin!(fut);
        if advance(fut.as_mut(), k).await.is_some() {
            completed = true;
            break;
        }
        // Not polled for three leases. Its own timers fire into nothing.
        tokio::time::sleep(3 * cfg().lease).await;
        let fence = fence_of(&w.store);
        let b =
            w.b.acquire("k", Duration::from_secs(60))
                .await
                .unwrap()
                .unwrap_or_else(|| panic!("{ctx}: b could not take over a starved claim"));
        assert!(
            b.fence() > fence || fence == 0,
            "{ctx}: fence went backwards"
        );
        // Poll the starved acquire again.
        let out = tokio::time::timeout(Duration::from_secs(60), fut)
            .await
            .unwrap_or_else(|_| panic!("{ctx}: acquire never finished once polled"));
        // A starved acquire never hands back a lease that is dead on
        // arrival: it reports `None`, as any acquire that gives up does.
        assert!(
            matches!(out, Ok(None)),
            "{ctx}: starved acquire returned {:?}",
            out.map(|l| l.map(|l| (l.fence(), l.is_valid())))
        );
        assert!(b.is_valid(), "{ctx}: new holder lost validity");
    }
    assert!(
        completed,
        "acquire never completed within {MAX_AWAITS} awaits"
    );
}

/// The same starvation, once the lease exists: a `Lease` the caller never
/// touches again keeps renewing, because its heartbeat is its own task.
#[tokio::test(start_paused = true)]
async fn lease_is_driven_without_the_caller_polling_anything() {
    let w = world();
    let lease =
        w.a.acquire("k", Duration::from_secs(1))
            .await
            .unwrap()
            .unwrap();
    tokio::time::sleep(5 * cfg().lease).await;
    assert!(lease.is_valid());
    assert_eq!(lease.status(), LeaseStatus::Held);
    assert!(w
        .b
        .acquire("k", Duration::from_secs(15))
        .await
        .unwrap()
        .is_none());
}

/// A store with one connection: each operation holds the permit across its
/// awaits, as a pool of size one (or a mutex around a connection) does.
struct PoolStore {
    inner: Arc<MemStore>,
    pool: Arc<tokio::sync::Semaphore>,
}

impl Store for PoolStore {
    async fn read(&self, key: &str) -> Result<Option<StoredRecord>, StoreError> {
        let _conn = self.pool.acquire().await.unwrap();
        tokio::task::yield_now().await;
        let r = self.inner.read(key).await;
        tokio::task::yield_now().await;
        r
    }

    async fn cas(&self, key: &str, expect: Option<u64>, new: StoredRecord) -> CasOutcome {
        let _conn = self.pool.acquire().await.unwrap();
        tokio::task::yield_now().await;
        let r = self.inner.cas(key, expect, new).await;
        tokio::task::yield_now().await;
        r
    }
}

/// Futurelock: one task polls an `acquire` until it holds the store's only
/// connection, stops polling it (as a `select!` does with a branch it keeps),
/// then awaits a second `acquire` that needs the connection. The second
/// waits for the first, and the first waits for the task to poll it.
///
/// The client does not lock up: every store call runs under `rpc_timeout`, so
/// the second `acquire` stops waiting for the connection, retries, and gives
/// up at its own deadline. It returns `Ok(None)` within `wait` plus one
/// `rpc_timeout`, as README promises. What it cannot do is get the lock: the
/// connection is held by a future nobody polls. That starvation lasts as long
/// as the caller keeps the first future alive.
#[tokio::test(start_paused = true)]
async fn acquire_stays_bounded_when_another_acquire_holds_the_store_connection() {
    let wait = Duration::from_secs(5);
    let mut completed = false;
    let mut starved = 0;
    for k in 1..MAX_AWAITS {
        let client = Arc::new(
            LockClient::with_owner(
                PoolStore {
                    inner: Arc::new(MemStore::new()),
                    pool: Arc::new(tokio::sync::Semaphore::new(1)),
                },
                cfg(),
                1,
            )
            .unwrap()
            .with_tokio_clock(),
        );
        let task = tokio::spawn({
            let client = client.clone();
            async move {
                let first = client.acquire("k1", wait);
                let mut first = pin!(first);
                if advance(first.as_mut(), k).await.is_some() {
                    return None;
                }
                let holds = client.store().pool.available_permits() == 0;
                // `first` stays alive, unpolled, while we wait here.
                let started = Instant::now();
                let second = client.acquire("k2", wait).await;
                let took = started.elapsed();
                let _ = &first;
                Some((holds, second.map(|l| l.is_some()), took))
            }
        });
        // Paused time jumps to this deadline if the task is stuck.
        let out = tokio::time::timeout(Duration::from_secs(600), task)
            .await
            .unwrap_or_else(|_| panic!("await {k}: futurelock: second acquire never finished"))
            .unwrap();
        let Some((holds, second, took)) = out else {
            completed = true;
            break;
        };
        assert!(
            took <= wait + cfg().rpc_timeout,
            "await {k}: second acquire took {took:?}"
        );
        if holds {
            assert_eq!(second, Ok(false), "await {k}: second got the lock");
            starved += 1;
        }
    }
    assert!(
        completed,
        "acquire never completed within {MAX_AWAITS} awaits"
    );
    assert!(starved > 0, "no await point left the connection held");
}

/// A store that gives up the scheduler before and after each operation, and
/// once armed, tells the test the moment its `target`-th yield (counting from
/// arming) is reached. The test then runs before the store call resumes, so
/// it can drop the lease with the holder task exactly there.
struct GateStore {
    inner: Arc<MemStore>,
    armed: std::sync::atomic::AtomicBool,
    count: std::sync::atomic::AtomicUsize,
    target: usize,
    reached: std::sync::Mutex<Option<tokio::sync::oneshot::Sender<()>>>,
}

impl GateStore {
    async fn gate(&self) {
        use std::sync::atomic::Ordering;
        if self.armed.load(Ordering::SeqCst) {
            let n = self.count.fetch_add(1, Ordering::SeqCst);
            if n == self.target {
                if let Some(tx) = self.reached.lock().unwrap().take() {
                    let _ = tx.send(());
                }
            }
        }
        tokio::task::yield_now().await;
    }
}

/// `Store` is not ours to implement for `Arc`.
struct GateHandle(Arc<GateStore>);

impl Store for GateHandle {
    async fn read(&self, key: &str) -> Result<Option<StoredRecord>, StoreError> {
        self.0.gate().await;
        let r = self.0.inner.read(key).await;
        self.0.gate().await;
        r
    }

    async fn cas(&self, key: &str, expect: Option<u64>, new: StoredRecord) -> CasOutcome {
        self.0.gate().await;
        let r = self.0.inner.cas(key, expect, new).await;
        self.0.gate().await;
        r
    }
}

/// Acquires with client `a` (owner 1) on a gated store, waits until the
/// holder task has reached its `k`-th store await, and drops the lease there.
/// Returns the store, a second client `b` on the same record, and the time of
/// the drop.
async fn drop_lease_at(k: usize) -> (Arc<MemStore>, LockClient<YieldStore>, Instant) {
    use std::sync::atomic::Ordering;
    let inner = Arc::new(MemStore::new());
    let (tx, rx) = tokio::sync::oneshot::channel();
    let gate = Arc::new(GateStore {
        inner: inner.clone(),
        armed: false.into(),
        count: 0.into(),
        target: k,
        reached: Some(tx).into(),
    });
    let a = LockClient::with_owner(GateHandle(gate.clone()), cfg(), 1)
        .unwrap()
        .with_tokio_clock();
    let b = LockClient::with_owner(YieldStore(inner.clone()), cfg(), 2)
        .unwrap()
        .with_tokio_clock();
    let lease = a
        .acquire("k", Duration::from_secs(1))
        .await
        .unwrap()
        .unwrap();
    gate.armed.store(true, Ordering::SeqCst);
    // Time passes until the holder's heartbeats reach the k-th await.
    tokio::time::timeout(Duration::from_secs(600), rx)
        .await
        .unwrap_or_else(|_| panic!("holder never reached store await {k}"))
        .unwrap();
    drop(lease);
    let at = Instant::now();
    (inner, b, at)
}

/// More store awaits than a few heartbeats make: each heartbeat is a write
/// (two awaits), and a few cycles cover reads, resolutions and timers.
const HOLDER_AWAITS: usize = 40;

/// A `Lease` dropped with its holder task at every store await (before a
/// heartbeat is sent, with it applied and unanswered, between heartbeats):
/// the next client takes over within the bound, with a larger fence.
#[tokio::test(start_paused = true)]
async fn lease_dropped_at_every_holder_await_leaves_the_lock_recoverable() {
    for k in 0..HOLDER_AWAITS {
        let (inner, b, since) = drop_lease_at(k).await;
        let fence = fence_of(&inner);
        let lease = b
            .acquire("k", Duration::from_secs(60))
            .await
            .unwrap()
            .unwrap_or_else(|| panic!("lease dropped at await {k}: b did not take over"));
        let waited = since.elapsed();
        assert!(
            waited <= takeover_bound(&cfg()),
            "lease dropped at await {k}: takeover took {waited:?}"
        );
        assert!(lease.fence() > fence, "lease dropped at await {k}: fence");
        assert!(lease.is_valid());
    }
}

/// After the drop, nothing keeps renewing, and no request the holder had in
/// flight is applied afterwards: the record is exactly as it was at the drop.
#[tokio::test(start_paused = true)]
async fn lease_dropped_at_every_holder_await_stops_renewing() {
    for k in 0..HOLDER_AWAITS {
        let (inner, _b, _) = drop_lease_at(k).await;
        // Nothing at all lands after the drop: an operation the holder had
        // not yet applied is cancelled with its task, not finished.
        let settled = inner.get("k");
        tokio::time::sleep(3 * cfg().lease).await;
        assert_eq!(
            inner.get("k"),
            settled,
            "lease dropped at await {k}: the record kept changing"
        );
    }
}

/// The runtime shuts down with a lease held: every task is dropped at once,
/// the holder's among them. The `Lease` outlives it. It must not claim to
/// be held, and dropping it must be harmless; another client, in a new
/// runtime, takes the lock after one lease.
#[test]
fn runtime_shutdown_with_a_lease_held() {
    let store = Arc::new(MemStore::new());
    let rt = || {
        tokio::runtime::Builder::new_current_thread()
            .enable_time()
            .start_paused(true)
            .build()
            .unwrap()
    };
    let rt1 = rt();
    let a = LockClient::with_owner(store.clone(), cfg(), 1)
        .unwrap()
        .with_tokio_clock();
    let mut lease = rt1.block_on(async {
        let lease = a
            .acquire("k", Duration::from_secs(1))
            .await
            .unwrap()
            .unwrap();
        tokio::time::sleep(Duration::from_secs(3)).await; // a heartbeat or two
        lease
    });
    drop(rt1);

    // No task renews it any more, and the lease says so.
    assert!(
        matches!(lease.status(), LeaseStatus::Failed(_)),
        "status after shutdown: {:?}",
        lease.status()
    );
    let rt2 = rt();
    let status = rt2.block_on(lease.wait_lost());
    assert!(matches!(status, LeaseStatus::Failed(_)), "{status:?}");
    drop(lease); // harmless

    let fence = store.get("k").unwrap().record.fence;
    let b = LockClient::with_owner(store.clone(), cfg(), 2)
        .unwrap()
        .with_tokio_clock();
    rt2.block_on(async {
        let start = Instant::now();
        let l = b
            .acquire("k", Duration::from_secs(60))
            .await
            .unwrap()
            .unwrap();
        assert!(start.elapsed() >= cfg().lease - Duration::from_secs(1));
        assert!(l.fence() > fence);
    });
}
