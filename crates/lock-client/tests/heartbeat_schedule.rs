//! Regression tests: the first heartbeat must be scheduled from the lease
//! start (the acquire write's send time), not from when the holder task
//! starts. Otherwise an acquire answered slowly, but within rpc_timeout,
//! pushes the first heartbeat late by that latency, and the rule
//! `heartbeat_period + rpc_timeout < hold` (`Config::validate`) no longer
//! keeps the lease valid. In-memory store, tokio's paused clock.

use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use distributed_lock_client::*;
use tokio::time::Instant;

const MS: fn(u64) -> Duration = Duration::from_millis;

/// cfg() of driver.rs with the heartbeat period one millisecond inside the
/// validation limit: hold 9478 ms, period 8968 ms, rpc_timeout 500 ms
/// ((8968 + 500) / 0.999 < 9478; driver.rs accepts this config).
fn cfg() -> Config {
    Config {
        lease: Duration::from_secs(10),
        max_clock_rate_error_ppm: 1_000,
        max_pause: MS(500),
        heartbeat_period: MS(8_968),
        rpc_timeout: MS(500),
        retry_backoff: MS(50),
    }
}

/// How the store answers the n-th conditional write.
#[derive(Clone, Copy)]
enum Answer {
    /// Applied after this long.
    After(Duration),
    /// Never answered (the driver's rpc_timeout fires).
    Hang,
}

/// A MemStore whose writes answer with scripted latencies; logs the send
/// time of every write and counts reads.
struct Slow {
    inner: MemStore,
    t0: Instant,
    script: Vec<Answer>,
    cas_sent: Mutex<Vec<u64>>,
    reads: AtomicU32,
}

impl Slow {
    fn new(script: Vec<Answer>) -> Arc<Self> {
        Arc::new(Slow {
            inner: MemStore::new(),
            t0: Instant::now(),
            script,
            cas_sent: Mutex::new(Vec::new()),
            reads: AtomicU32::new(0),
        })
    }
    fn ms(&self) -> u64 {
        (Instant::now() - self.t0).as_millis() as u64
    }
}

impl Store for Slow {
    async fn read(&self, key: &str) -> Result<Option<StoredRecord>, StoreError> {
        self.reads.fetch_add(1, Ordering::SeqCst);
        self.inner.read(key).await
    }

    async fn cas(&self, key: &str, expect: Option<u64>, new: StoredRecord) -> CasOutcome {
        let n = {
            let mut s = self.cas_sent.lock().unwrap();
            s.push(self.ms());
            s.len() - 1
        };
        match self
            .script
            .get(n)
            .copied()
            .unwrap_or(Answer::After(Duration::ZERO))
        {
            Answer::After(d) => {
                tokio::time::sleep(d).await;
                self.inner.cas_now(key, expect, new)
            }
            Answer::Hang => std::future::pending().await,
        }
    }
}

async fn acquire(store: &Arc<Slow>) -> Lease {
    assert!(cfg().validate().is_ok());
    let c = LockClient::with_owner(store.clone(), cfg(), 1)
        .unwrap()
        .with_tokio_clock();
    tokio::time::timeout(
        Duration::from_secs(5),
        c.acquire("k", Duration::from_secs(1)),
    )
    .await
    .expect("acquire hung")
    .unwrap()
    .expect("not acquired")
}

/// c2: the first heartbeat must be sent within heartbeat_period of the lease
/// start (the acquire write, sent at 0).
#[tokio::test(start_paused = true)]
async fn first_heartbeat_is_sent_within_one_period_of_the_lease_start() {
    // Acquire write answered after 499 ms, inside rpc_timeout 500 ms.
    let store = Slow::new(vec![Answer::After(MS(499)), Answer::After(Duration::ZERO)]);
    let lease = acquire(&store).await;
    tokio::time::sleep_until(store.t0 + MS(10_000)).await;
    let sent = store.cas_sent.lock().unwrap().clone();
    assert!(sent.len() >= 2, "no heartbeat by 10 s: {sent:?}");
    assert_eq!(
        sent[0], 0,
        "acquire write (lease start) sent at {}",
        sent[0]
    );
    assert!(
        sent[1] <= 8_968,
        "first heartbeat sent at {} ms, {} ms after the lease start; period is 8968 ms",
        sent[1],
        sent[1] - sent[0]
    );
    drop(lease);
}

/// c1: a heartbeat answered within rpc_timeout must keep the lease valid
/// without a gap (`Config::validate`).
#[tokio::test(start_paused = true)]
async fn an_in_time_first_heartbeat_leaves_no_validity_gap() {
    let store = Slow::new(vec![Answer::After(MS(499)), Answer::After(MS(499))]);
    let lease = acquire(&store).await;
    let mut invalid = Vec::new();
    // Sample validity every millisecond from 9000 to 10500 ms after the
    // lease start; the first heartbeat goes out and is answered in here.
    for t in 9_000..10_500u64 {
        tokio::time::sleep_until(store.t0 + MS(t)).await;
        if !lease.is_valid() {
            invalid.push(t);
        }
    }
    let sent = store.cas_sent.lock().unwrap().clone();
    assert_eq!(lease.status(), LeaseStatus::Held);
    assert!(
        invalid.is_empty(),
        "lease invalid from {} to {} ms ({} samples) although every write was answered \
         within rpc_timeout; writes sent at {sent:?}",
        invalid[0],
        invalid[invalid.len() - 1],
        invalid.len()
    );
}

/// c3 (representative): a first heartbeat that times out must still be
/// resolvable (`Config::validate`: "an unresolved one cannot be resolved
/// before the lease expires" is what the rule prevents). It must get a
/// resolution read, not end a fresh session as Expired.
#[tokio::test(start_paused = true)]
async fn a_timed_out_first_heartbeat_gets_a_read_not_expired() {
    let store = Slow::new(vec![Answer::After(MS(499)), Answer::Hang]);
    let mut lease = acquire(&store).await;
    let reads_before = store.reads.load(Ordering::SeqCst);
    let end = tokio::time::timeout(Duration::from_secs(12), lease.wait_lost()).await;
    let sent = store.cas_sent.lock().unwrap().clone();
    let reads = store.reads.load(Ordering::SeqCst) - reads_before;
    assert!(
        !matches!(end, Ok(LeaseStatus::Expired)) && reads >= 1,
        "session ended {end:?} at {} ms with {reads} resolution reads after one slow-but-in-time \
         acquire (499 ms) and one heartbeat timeout; writes sent at {sent:?}",
        store.ms()
    );
}

/// Control: with an instant acquire answer the same config and the same
/// heartbeat timeout do get a resolution read, so the config is sound and
/// the acquire latency is what breaks it.
#[tokio::test(start_paused = true)]
async fn control_instant_acquire_gets_a_read() {
    let store = Slow::new(vec![Answer::After(Duration::ZERO), Answer::Hang]);
    let mut lease = acquire(&store).await;
    let reads_before = store.reads.load(Ordering::SeqCst);
    let _ = tokio::time::timeout(Duration::from_secs(12), lease.wait_lost()).await;
    let sent = store.cas_sent.lock().unwrap().clone();
    assert_eq!(sent[1], 8_968, "{sent:?}");
    assert!(store.reads.load(Ordering::SeqCst) - reads_before >= 1);
}
