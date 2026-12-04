//! Random sequences of operations, with cancellation, starvation and faults.
//!
//! Three clients share one lock. A sequence of operations starts `acquire`
//! calls, polls them a few awaits at a time, drops them, leaves them
//! unpolled while time passes, releases leases (finishing or dropping the
//! call part-way), drops leases, and makes the store answer `Unknown` to a
//! write (applied or not) or fail a read. After every operation:
//!
//! - **P1.** At most one client holds a lease that is valid by its own
//!   clock, and that lease is the one the store names, at its fence.
//! - **P2.** Every lease handed out has a fence above every fence handed out
//!   before it.
//! - **One session per key.** A second `acquire` on a key the client is
//!   already using fails with `KeyInUse`.
//!
//! At the end, everything is dropped and a fresh client must take the lock
//! within the takeover bound, with a larger fence.
//!
//! `PROPTEST_CASES=n` sets the number of sequences (default 256); a failing
//! sequence is shrunk and printed.

use std::collections::VecDeque;
use std::future::{poll_fn, Future};
use std::pin::{pin, Pin};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::task::Poll;
use std::time::Duration;

use distributed_lock_client::*;
use proptest::prelude::*;
use tokio::time::Instant;

const CLIENTS: usize = 3;

/// What the sequences exercised, for the non-vacuity check at the end.
#[derive(Default)]
struct Stats {
    leases: AtomicUsize,
    valid_checked: AtomicUsize,
    acquires_dropped_pending: AtomicUsize,
    acquires_starved: AtomicUsize,
    releases_dropped: AtomicUsize,
    leases_dropped: AtomicUsize,
    faults_hit: AtomicUsize,
    key_in_use: AtomicUsize,
}

static STATS: std::sync::OnceLock<Stats> = std::sync::OnceLock::new();

fn stats() -> &'static Stats {
    STATS.get_or_init(Stats::default)
}

fn bump(c: &AtomicUsize) {
    c.fetch_add(1, Ordering::Relaxed);
}
const KEY: &str = "k";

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

fn takeover_bound(c: &Config) -> Duration {
    c.lease + c.heartbeat_period + 4 * c.rpc_timeout
}

/// A store that yields around every operation (so a drop can land between
/// request and reply) and answers `Unknown` or fails on request.
struct FaultStore {
    inner: Arc<MemStore>,
    /// For each upcoming write: `true` = not applied, `false` = applied,
    /// and in both cases the client is told `Unknown`.
    cas_faults: Arc<Mutex<VecDeque<bool>>>,
    read_faults: Arc<Mutex<usize>>,
}

impl Store for FaultStore {
    async fn read(&self, key: &str) -> Result<Option<StoredRecord>, StoreError> {
        tokio::task::yield_now().await;
        let fail = {
            let mut n = self.read_faults.lock().unwrap();
            if *n > 0 {
                *n -= 1;
                true
            } else {
                false
            }
        };
        let r = if fail {
            Err(StoreError::Transient("injected read failure".into()))
        } else {
            self.inner.read(key).await
        };
        tokio::task::yield_now().await;
        r
    }

    async fn cas(&self, key: &str, expect: Option<u64>, new: StoredRecord) -> CasOutcome {
        tokio::task::yield_now().await;
        let fault = self.cas_faults.lock().unwrap().pop_front();
        let r = match fault {
            Some(true) => CasOutcome::Unknown("injected: lost".into()),
            Some(false) => match self.inner.cas(key, expect, new).await {
                CasOutcome::Ok => CasOutcome::Unknown("injected: applied".into()),
                other => other,
            },
            None => self.inner.cas(key, expect, new).await,
        };
        tokio::task::yield_now().await;
        r
    }
}

#[derive(Clone, Debug)]
enum Op {
    /// Start an `acquire` (or, if the client is busy, check `KeyInUse`).
    Start { c: usize, wait_ms: u64 },
    /// Poll the client's pending `acquire` through `n` awaits.
    Poll { c: usize, n: usize },
    /// Drop the client's pending `acquire`.
    Cancel { c: usize },
    /// Let background tasks (holders' heartbeats) run for `n` awaits, with
    /// no time passing, so a later drop can land mid-request.
    Yield { n: usize },
    /// Let time pass. Pending `acquire`s are not polled meanwhile.
    Advance { ms: u64 },
    /// Release the client's lease, dropping the call after `n` awaits unless
    /// `finish`.
    Release { c: usize, n: usize, finish: bool },
    /// Drop the client's lease without releasing it.
    DropLease { c: usize },
    /// The next write answers `Unknown`; `lost`: it was not applied.
    CasFault { lost: bool },
    /// The next read fails.
    ReadFault,
}

fn op() -> impl Strategy<Value = Op> {
    let c = 0..CLIENTS;
    prop_oneof![
        4 => (c.clone(), 0u64..30_000).prop_map(|(c, wait_ms)| Op::Start { c, wait_ms }),
        8 => (c.clone(), 1usize..12).prop_map(|(c, n)| Op::Poll { c, n }),
        2 => c.clone().prop_map(|c| Op::Cancel { c }),
        5 => prop_oneof![3 => 0u64..500, 2 => 500u64..4_000, 1 => 4_000u64..15_000]
            .prop_map(|ms| Op::Advance { ms }),
        3 => (c.clone(), 1usize..5, prop::bool::weighted(0.3))
            .prop_map(|(c, n, finish)| Op::Release { c, n, finish }),
        3 => (1usize..7).prop_map(|n| Op::Yield { n }),
        2 => c.prop_map(|c| Op::DropLease { c }),
        1 => any::<bool>().prop_map(|lost| Op::CasFault { lost }),
        1 => Just(Op::ReadFault),
    ]
}

/// Polls `fut` until it completes (`Some`) or has returned `Pending` `k`
/// times (`None`).
async fn advance<F: Future + ?Sized>(mut fut: Pin<&mut F>, k: usize) -> Option<F::Output> {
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

type Acquire<'a> = Pin<Box<dyn Future<Output = Result<Option<Lease>, Error>> + 'a>>;

async fn run(ops: Vec<Op>) -> Result<(), TestCaseError> {
    let inner = Arc::new(MemStore::new());
    let cas_faults: Arc<Mutex<VecDeque<bool>>> = Arc::default();
    let read_faults = Arc::new(Mutex::new(0usize));
    let mk = |owner: u64| {
        LockClient::with_owner(
            FaultStore {
                inner: inner.clone(),
                cas_faults: cas_faults.clone(),
                read_faults: read_faults.clone(),
            },
            cfg(),
            owner,
        )
        .unwrap()
        .with_tokio_clock()
    };
    let clients: Vec<_> = (0..CLIENTS).map(|i| mk(i as u64 + 1)).collect();
    let mut pending: Vec<Option<Acquire<'_>>> = (0..CLIENTS).map(|_| None).collect();
    let mut leases: Vec<Option<Lease>> = (0..CLIENTS).map(|_| None).collect();
    let mut max_fence = 0u64;

    macro_rules! got_lease {
        ($c:expr, $l:expr) => {{
            let l: Lease = $l;
            prop_assert!(
                l.fence() > max_fence,
                "client {} was handed fence {} after fence {max_fence}",
                $c,
                l.fence()
            );
            max_fence = l.fence();
            bump(&stats().leases);
            // Handed out valid, never dead on arrival.
            prop_assert!(l.is_valid(), "client {} was handed a dead lease", $c);
            leases[$c] = Some(l);
        }};
    }

    for (step, op) in ops.iter().enumerate() {
        match *op {
            Op::Start { c, wait_ms } => {
                let busy = pending[c].is_some() || leases[c].is_some();
                let fut = clients[c].acquire(KEY, Duration::from_millis(wait_ms));
                if busy {
                    let r = advance(pin!(fut), 1).await;
                    bump(&stats().key_in_use);
                    prop_assert!(
                        matches!(r, Some(Err(Error::KeyInUse(_)))),
                        "step {step}: a second session on a key in use gave {r:?}",
                        r = r.map(|r| r.map(|l| l.map(|l| l.fence())))
                    );
                } else {
                    // `acquire` takes its key on the first poll, so poll once.
                    let mut fut: Acquire<'_> = Box::pin(fut);
                    match advance(fut.as_mut(), 1).await {
                        None => pending[c] = Some(fut),
                        Some(Ok(Some(l))) => got_lease!(c, l),
                        Some(Ok(None)) => {}
                        Some(Err(e)) => prop_assert!(false, "step {step}: acquire failed: {e:?}"),
                    }
                }
            }
            Op::Poll { c, n } => {
                if let Some(mut fut) = pending[c].take() {
                    match advance(fut.as_mut(), n).await {
                        None => pending[c] = Some(fut),
                        Some(Ok(Some(l))) => got_lease!(c, l),
                        Some(Ok(None)) => {}
                        Some(Err(e)) => prop_assert!(false, "step {step}: acquire failed: {e:?}"),
                    }
                }
            }
            Op::Cancel { c } => {
                if pending[c].take().is_some() {
                    bump(&stats().acquires_dropped_pending);
                }
            }
            Op::Yield { n } => {
                for _ in 0..n {
                    tokio::task::yield_now().await;
                }
            }
            Op::Advance { ms } => {
                if pending.iter().any(Option::is_some) {
                    bump(&stats().acquires_starved);
                }
                tokio::time::sleep(Duration::from_millis(ms)).await
            }
            Op::Release { c, n, finish } => {
                if let Some(l) = leases[c].take() {
                    let fut = l.release();
                    let mut fut = pin!(fut);
                    if finish {
                        let _ = tokio::time::timeout(Duration::from_secs(60), fut).await;
                    } else {
                        if advance(fut.as_mut(), n).await.is_none() {
                            bump(&stats().releases_dropped);
                        }
                    }
                }
            }
            Op::DropLease { c } => {
                if leases[c].take().is_some() {
                    bump(&stats().leases_dropped);
                    // With no other lease alive, nothing writes the record
                    // any more: the dropped holder's in-flight request is
                    // cancelled with its task, not finished.
                    if leases.iter().all(Option::is_none) {
                        let at_drop = inner.get(KEY);
                        for _ in 0..4 {
                            tokio::task::yield_now().await;
                        }
                        prop_assert!(
                            inner.get(KEY) == at_drop,
                            "step {step}: the record changed after the lease was dropped"
                        );
                    }
                }
            }
            Op::CasFault { lost } => cas_faults.lock().unwrap().push_back(lost),
            Op::ReadFault => *read_faults.lock().unwrap() += 1,
        }

        // The invariants, after every step.
        let record = inner.get(KEY);
        let mut valid = vec![];
        for (c, l) in leases.iter().enumerate() {
            let Some(l) = l else { continue };
            if l.is_valid() {
                valid.push(c);
                bump(&stats().valid_checked);
                let r = record.map(|r| r.record);
                prop_assert!(
                    r.is_some_and(|r| r.owner == c as u64 + 1 && r.fence == l.fence()),
                    "step {step} ({op:?}): client {c} holds a valid lease at fence {} \
                     but the store has {r:?}",
                    l.fence()
                );
            }
        }
        prop_assert!(
            valid.len() <= 1,
            "step {step} ({op:?}): clients {valid:?} all hold valid leases"
        );
    }

    // Everything is dropped; a fresh client must be able to take the lock.
    pending.iter_mut().for_each(|p| *p = None);
    leases.iter_mut().for_each(|l| *l = None);
    if cas_faults.lock().unwrap().len()
        < ops
            .iter()
            .filter(|o| matches!(o, Op::CasFault { .. }))
            .count()
    {
        bump(&stats().faults_hit);
    }
    cas_faults.lock().unwrap().clear();
    *read_faults.lock().unwrap() = 0;
    let since = Instant::now();
    let fresh = mk(99);
    let lease = fresh
        .acquire(KEY, Duration::from_secs(60))
        .await
        .map_err(|e| TestCaseError::fail(format!("final acquire failed: {e:?}")))?;
    let lease = lease.ok_or_else(|| TestCaseError::fail("the lock was never freed"))?;
    prop_assert!(
        since.elapsed() <= takeover_bound(&cfg()),
        "takeover took {:?}",
        since.elapsed()
    );
    prop_assert!(
        lease.fence() > max_fence,
        "final fence {} not above {max_fence}",
        lease.fence()
    );
    Ok(())
}

#[test]
fn random_operations_with_cancellation_keep_the_lock_safe() {
    use proptest::test_runner::{Config as RunnerConfig, TestRunner};
    let cases = std::env::var("PROPTEST_CASES")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(256);
    let mut runner = TestRunner::new(RunnerConfig {
        cases,
        max_shrink_iters: 2_000,
        failure_persistence: None,
        ..RunnerConfig::default()
    });
    let result = runner.run(&proptest::collection::vec(op(), 0..80), |ops| {
        let rt = tokio::runtime::Builder::new_current_thread()
            .enable_time()
            .start_paused(true)
            .build()
            .unwrap();
        rt.block_on(run(ops))
    });
    if let Err(e) = result {
        panic!("{e}");
    }

    // Non-vacuity: the sequences reached the cases this test is about.
    let st = stats();
    let n = |c: &AtomicUsize| c.load(Ordering::Relaxed);
    eprintln!(
        "{cases} sequences: {} leases, {} valid-lease checks, {} acquires dropped, \
         {} times time passed with an acquire unpolled, {} releases dropped part-way, \
         {} leases dropped, {} sequences with a write fault consumed, {} KeyInUse checks",
        n(&st.leases),
        n(&st.valid_checked),
        n(&st.acquires_dropped_pending),
        n(&st.acquires_starved),
        n(&st.releases_dropped),
        n(&st.leases_dropped),
        n(&st.faults_hit),
        n(&st.key_in_use),
    );
    if cases >= 100 {
        for (what, v) in [
            ("leases", &st.leases),
            ("valid-lease checks", &st.valid_checked),
            ("dropped acquires", &st.acquires_dropped_pending),
            ("starved acquires", &st.acquires_starved),
            ("dropped releases", &st.releases_dropped),
            ("dropped leases", &st.leases_dropped),
            ("KeyInUse checks", &st.key_in_use),
        ] {
            assert!(n(v) > 0, "the sequences never reached: {what}");
        }
    }
}
