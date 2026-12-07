//! Shuttle tests of the client's own concurrency: callers on several tasks,
//! the holder task, and the store, under every interleaving Shuttle's
//! schedulers pick (random and PCT).
//!
//! Built only with `--cfg shuttle`, which swaps the client's runtime for
//! Shuttle's executor and a virtual clock (src/rt.rs). Run:
//!
//! ```sh
//! scripts/shuttle.sh                 # SHUTTLE_ITERATIONS=n per test, default 2000
//! ```
//!
//! The last test runs the DSQL store's connection slot (`conn_slot`) on a
//! fake connection, since the real store needs tokio's network I/O.
//!
//! A failure prints a schedule; `SHUTTLE_REPLAY=<schedule>` with
//! `--test shuttle <name>` replays it.
//!
//! Time moves only when a task sleeps, so any task can be arbitrarily late
//! relative to the others. The store yields a random number of times before
//! and after each operation, and on request answers `Unknown` (applied or
//! not) or fails a read, so timeouts and ambiguous writes are explored too.
#![cfg(shuttle)]

use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::Duration;

use distributed_lock_client::shuttle_time::{sleep, Instant};
use distributed_lock_client::*;
use shuttle::future::{block_on, spawn, yield_now};
use shuttle::rand::Rng;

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

/// Executions that reached the property they check, by test, for the
/// non-vacuity check after each test (plain statics: they span executions).
static REACHED: [AtomicUsize; 6] = [const { AtomicUsize::new(0) }; 6];

fn reached(test: usize) {
    REACHED[test].fetch_add(1, Ordering::Relaxed);
}

/// Every test must reach its property in at least a quarter of executions.
fn assert_reached(test: usize) {
    if std::env::var("SHUTTLE_REPLAY").is_ok() {
        return;
    }
    let n = REACHED[test].load(Ordering::Relaxed);
    let runs = 2 * iterations();
    eprintln!("test {test}: property reached in {n} of {runs} executions");
    assert!(
        n * 4 >= runs,
        "only {n} of {runs} executions reached the property"
    );
}

fn iterations() -> usize {
    std::env::var("SHUTTLE_ITERATIONS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(2_000)
}

/// Runs `f` under the random scheduler and then under PCT, or replays one
/// schedule from `SHUTTLE_REPLAY`.
///
/// PCT sizes its search from its first execution, counting only steps where
/// two tasks could run, and panics ("test closure did not exercise any
/// concurrency") if there were none. A test whose first `acquire` fails
/// returns before it spawns anything, and the store's faults make that
/// happen in some first executions (`SHUTTLE_RANDOM_SEED=1` reproduces it
/// for `status_guard_and_validity_agree_across_tasks`). So every execution,
/// under both schedulers and in a replay, starts a thread that does
/// nothing, which gives PCT at least one such step.
fn check(f: impl Fn() + Send + Sync + 'static) {
    let f = Arc::new(move || {
        let t = shuttle::thread::spawn(|| {});
        f();
        t.join().unwrap();
    });
    if let Ok(schedule) = std::env::var("SHUTTLE_REPLAY") {
        shuttle::replay(move || f(), &schedule);
        return;
    }
    let g = f.clone();
    shuttle::check_random(move || g(), iterations());
    shuttle::check_pct(move || f(), iterations(), 3);
}

async fn yields(min: u32, max: u32) {
    let n = shuttle::rand::thread_rng().gen_range(min..=max);
    for _ in 0..n {
        yield_now().await;
    }
}

/// The in-memory store, with yields around each operation, optional faults,
/// and a count of writes each owner had applied.
#[derive(Clone)]
struct TestStore {
    inner: Arc<MemStore>,
    /// Each operation faults one time in this many (0: never).
    faults: u32,
    /// Some write faults are fatal (access denied, say), ending the session
    /// with `Failed`.
    fatal: bool,
    /// Writes applied, by owner (index = owner id).
    applied: Arc<[AtomicUsize; 8]>,
    /// Ambiguous outcomes and failed reads handed out, and calls the caller
    /// dropped before they finished (its `rpc_timeout`, or a cancel): either
    /// way the caller does not know what happened.
    injected: Arc<AtomicUsize>,
}

/// Counts a store call as abandoned if it is dropped before it finishes.
struct Abandoned<'a> {
    count: &'a AtomicUsize,
    done: bool,
}

impl Drop for Abandoned<'_> {
    fn drop(&mut self) {
        if !self.done {
            self.count.fetch_add(1, Ordering::SeqCst);
        }
    }
}

impl TestStore {
    fn new(faults: u32) -> Self {
        TestStore {
            inner: Arc::new(MemStore::new()),
            faults,
            fatal: false,
            applied: Arc::new(Default::default()),
            injected: Arc::default(),
        }
    }

    fn fault(&self) -> bool {
        self.faults > 0 && shuttle::rand::thread_rng().gen_range(0..self.faults) == 0
    }
}

impl Store for TestStore {
    async fn read(&self, key: &str) -> Result<Option<StoredRecord>, StoreError> {
        let mut call = Abandoned {
            count: &self.injected,
            done: false,
        };
        // At least one wait before the operation takes effect, as over a
        // network: an operation that completes without ever returning
        // `Pending` would let an aborted task run on past its abort.
        yields(1, 3).await;
        let r = if self.fault() {
            self.injected.fetch_add(1, Ordering::SeqCst);
            Err(StoreError::Transient("injected".into()))
        } else {
            self.inner.read(key).await
        };
        yields(0, 3).await;
        call.done = true;
        r
    }

    async fn cas(&self, key: &str, expect: Option<u64>, new: StoredRecord) -> CasOutcome {
        let mut call = Abandoned {
            count: &self.injected,
            done: false,
        };
        // At least one wait before the operation takes effect, as over a
        // network: an operation that completes without ever returning
        // `Pending` would let an aborted task run on past its abort.
        yields(1, 3).await;
        let lost = self.fault();
        let r = if lost && self.fatal && shuttle::rand::thread_rng().gen_range(0..3) == 0 {
            CasOutcome::Fatal("injected: access denied".into())
        } else if lost {
            CasOutcome::Unknown("injected: lost".into())
        } else {
            let r = self.inner.cas(key, expect, new).await;
            if r == CasOutcome::Ok {
                self.applied[new.record.owner as usize].fetch_add(1, Ordering::SeqCst);
            }
            r
        };
        let r = if !lost && r == CasOutcome::Ok && self.fault() {
            CasOutcome::Unknown("injected: applied".into())
        } else {
            r
        };
        if matches!(r, CasOutcome::Unknown(_)) {
            self.injected.fetch_add(1, Ordering::SeqCst);
        }
        yields(0, 3).await;
        call.done = true;
        r
    }
}

fn client(store: &TestStore, owner: u64) -> LockClient<TestStore> {
    LockClient::with_owner(store.clone(), cfg(), owner)
        .unwrap()
        .with_tokio_clock()
        .with_nonce_seed(owner)
}

/// What one look at a lease from another task shows.
struct Look {
    status: LeaseStatus,
    guard: Option<FenceGuard>,
}

fn look(l: &Lease) -> Look {
    let status = l.status();
    let guard = l.guard();
    Look { status, guard }
}

/// A task reads a `Lease`'s status, guard and validity while its holder
/// task heartbeats, the store faults, and a second client steals the lock
/// once the lease runs out. Checked on every look:
///
/// - once the status has left `Held` (the session was lost, ran out, or
///   failed on a fatal store error), the guard is `None` and stays so;
/// - a guard, while there is one, carries the lease's own fence;
/// - when the two leases are read at one instant of the virtual clock, they
///   are not both valid (P1).
#[test]
fn status_guard_and_validity_agree_across_tasks() {
    check(|| {
        block_on(async {
            let store = TestStore {
                fatal: true,
                ..TestStore::new(3)
            };
            let a = client(&store, 1);
            let b = Arc::new(client(&store, 2));
            let Ok(Some(lease)) = a.acquire(KEY, Duration::from_secs(5)).await else {
                return;
            };
            let lease = Arc::new(lease);
            let b_lease: Arc<shuttle::sync::Mutex<Option<Lease>>> = Arc::default();
            let done = Arc::new(AtomicBool::new(false));

            let thief = spawn({
                let (b, slot) = (b.clone(), b_lease.clone());
                async move {
                    if let Ok(Some(l)) = b.acquire(KEY, Duration::from_secs(30)).await {
                        *slot.lock().unwrap() = Some(l);
                    }
                }
            });
            let observer = spawn({
                let (lease, slot, done) = (lease.clone(), b_lease.clone(), done.clone());
                async move {
                    let mut ended = false;
                    let mut gone = false;
                    while !done.load(Ordering::SeqCst) {
                        let seen = look(&lease);
                        // `look` reads the status first, so a guard read
                        // after a status that has left `Held` must be gone.
                        if seen.status != LeaseStatus::Held {
                            assert!(
                                seen.guard.is_none(),
                                "status {:?} with a guard {:?}",
                                seen.status,
                                seen.guard
                            );
                        }
                        if ended {
                            assert!(seen.guard.is_none(), "a guard after the session ended");
                        }
                        if seen.status != LeaseStatus::Held && !ended {
                            ended = true;
                            let i = match seen.status {
                                LeaseStatus::Lost => 0,
                                LeaseStatus::Expired => 1,
                                LeaseStatus::Failed(_) => 2,
                                _ => 3,
                            };
                            ENDINGS[i].fetch_add(1, Ordering::Relaxed);
                        }
                        if gone {
                            assert!(seen.guard.is_none(), "the guard came back");
                        }
                        match &seen.guard {
                            Some(g) => assert_eq!(g.fence, lease.fence(), "guard fence"),
                            None => gone = true,
                        }
                        let t0 = Instant::now();
                        let va = lease.is_valid();
                        let vb = slot.lock().unwrap().as_ref().is_some_and(|l| l.is_valid());
                        if Instant::now() == t0 {
                            assert!(!(va && vb), "two valid leases at one instant");
                        }
                        yield_now().await;
                    }
                }
            });
            // Let virtual time run on, in steps, past a lease or two.
            for _ in 0..shuttle::rand::thread_rng().gen_range(0..12) {
                sleep(Duration::from_secs(2)).await;
            }
            thief.await.unwrap();
            done.store(true, Ordering::SeqCst);
            observer.await.unwrap();
            drop(b_lease.lock().unwrap().take());
            reached(0);
        });
    });
    assert_reached(0);
    let e = |i: usize| ENDINGS[i].load(Ordering::Relaxed);
    if std::env::var("SHUTTLE_REPLAY").is_err() {
        eprintln!(
            "test 0: the observer saw the session end as Lost {}, Expired {}, Failed {}",
            e(0),
            e(1),
            e(2)
        );
        // Lost is rare here (a heartbeat must meet the thief's record), so
        // only Expired and Failed are required.
        assert!(
            e(1) > 0 && e(2) > 0,
            "the observer never saw both an Expired and a Failed ending"
        );
    }
}

/// How the sessions in `status_guard_and_validity_agree_across_tasks`
/// ended, as its observer saw them: Lost, Expired, Failed, other.
static ENDINGS: [AtomicUsize; 4] = [const { AtomicUsize::new(0) }; 4];

/// `release` on one task while the heartbeat finds the lock stolen, runs out
/// of lease, or times out. `release` always returns; and with
/// no fault injected and no store call timed out, an `Ok` leaves the record released or no longer this
/// session's.
#[test]
fn release_returns_and_agrees_with_the_store() {
    check(|| {
        block_on(async {
            let store = TestStore::new(0);
            let a = client(&store, 1);
            let b = client(&store, 2);
            let Ok(Some(lease)) = a.acquire(KEY, Duration::from_secs(5)).await else {
                return;
            };
            let fence = lease.fence();
            let thief = spawn(async move {
                let l = b.acquire(KEY, Duration::from_secs(30)).await;
                drop(l);
            });
            // Release after a random delay, racing heartbeats and the thief.
            for _ in 0..shuttle::rand::thread_rng().gen_range(0..8) {
                sleep(Duration::from_secs(2)).await;
            }
            let before = store.injected.load(Ordering::SeqCst);
            let r = lease.release().await;
            let faults = store.injected.load(Ordering::SeqCst) - before;
            if r.is_ok() && faults == 0 {
                let rec = store.inner.get(KEY).unwrap().record;
                assert!(
                    rec.released || rec.owner != 1 || rec.fence != fence,
                    "release said Ok but the record is still this session's: {rec:?}"
                );
                reached(1);
            }
            thief.await.unwrap();
        });
    });
    assert_reached(1);
}

/// A `Lease` dropped at a random point on one task while its holder task is
/// mid-heartbeat. `abort` takes effect at the holder's next await, so at
/// most one write it had started can still land. Then another client takes
/// the lock with a larger fence.
#[test]
fn a_dropped_lease_writes_at_most_once_more() {
    check(|| {
        block_on(async {
            let store = TestStore::new(0);
            let a = client(&store, 1);
            let b = client(&store, 2);
            let Ok(Some(lease)) = a.acquire(KEY, Duration::from_secs(30)).await else {
                return; // timed out until the deadline: nothing to drop
            };
            let fence = lease.fence();
            let n = shuttle::rand::thread_rng().gen_range(0..40);
            for _ in 0..n {
                yield_now().await;
                if shuttle::rand::thread_rng().gen_range(0..4) == 0 {
                    sleep(Duration::from_millis(700)).await;
                }
            }
            drop(lease);
            let at_drop = store.applied[1].load(Ordering::SeqCst);
            // `b` may not get the lock in time: here time moves only when a
            // task sleeps, so `rpc_timeout` can end each of its takeover
            // writes before the store applies it, and each such `Unknown`
            // restarts its wait (issue #6; seen in 4 of 640 runs, #29). Then
            // only the write count is checked.
            let l = b.acquire(KEY, Duration::from_secs(60)).await.unwrap();
            let after = store.applied[1].load(Ordering::SeqCst) - at_drop;
            assert!(after <= 1, "{after} writes by the dropped lease landed");
            let Some(l) = l else {
                assert_eq!(store.inner.get(KEY).unwrap().record.owner, 1);
                sleep(cfg().lease * 2).await;
                assert_eq!(
                    store.applied[1].load(Ordering::SeqCst) - at_drop,
                    after,
                    "the dropped lease kept writing"
                );
                return;
            };
            assert!(l.fence() > fence);
            sleep(cfg().lease * 2).await;
            assert_eq!(
                store.applied[1].load(Ordering::SeqCst) - at_drop,
                after,
                "the dropped lease kept writing"
            );
            drop(l);
            reached(2);
        });
    });
    assert_reached(2);
}

/// Two tasks call `acquire` on the same key of one client, and either may
/// be cancelled part-way. At most one gets a lease; the other gets
/// `KeyInUse`, or `None`, or is cancelled. Once both have ended and any
/// lease is dropped, the key is free again in this client.
#[test]
fn concurrent_acquires_on_one_client_share_one_session() {
    check(|| {
        block_on(async {
            let store = TestStore::new(8);
            let a = Arc::new(client(&store, 1));
            let leases: Arc<shuttle::sync::Mutex<Vec<Lease>>> = Arc::default();
            let mut tasks = vec![];
            for _ in 0..2 {
                let (a, leases) = (a.clone(), leases.clone());
                let cancel_after = shuttle::rand::thread_rng().gen_range(0..30u32);
                let cancels = shuttle::rand::thread_rng().gen_bool(0.5);
                tasks.push(spawn(async move {
                    let fut = a.acquire(KEY, Duration::from_secs(5));
                    let r = if cancels {
                        let polls = async {
                            for _ in 0..cancel_after {
                                yield_now().await;
                            }
                        };
                        tokio::select! {
                            biased;
                            r = fut => Some(r),
                            _ = polls => None,
                        }
                    } else {
                        Some(fut.await)
                    };
                    match r {
                        Some(Ok(Some(l))) => leases.lock().unwrap().push(l),
                        Some(Ok(None)) | Some(Err(Error::KeyInUse(_))) | None => {}
                        Some(Err(e)) => panic!("acquire failed: {e:?}"),
                    }
                }));
            }
            for t in tasks {
                t.await.unwrap();
            }
            let n = leases.lock().unwrap().len();
            assert!(n <= 1, "{n} leases for one key in one client");
            leases.lock().unwrap().clear();
            let again = a.acquire(KEY, Duration::from_secs(30)).await;
            assert!(
                !matches!(again, Err(Error::KeyInUse(_))),
                "the key stayed in use after every session ended"
            );
            reached(3);
        });
    });
    assert_reached(3);
}

/// A fake connection for `ConnSlot`, with an id so the test can tell
/// connections apart.
struct FakeConn {
    id: usize,
    closed: Arc<AtomicBool>,
}

impl distributed_lock_client::conn_slot::Conn for FakeConn {
    fn is_closed(&self) -> bool {
        self.closed.load(Ordering::SeqCst)
    }
}

/// Marks a connection abandoned if the request using it is dropped part-way.
struct InUse<'a> {
    id: usize,
    busy: &'a AtomicUsize,
    abandoned: &'a shuttle::sync::Mutex<Vec<usize>>,
    done: bool,
}

impl Drop for InUse<'_> {
    fn drop(&mut self) {
        self.busy.fetch_sub(1, Ordering::SeqCst);
        if !self.done {
            self.abandoned.lock().unwrap().push(self.id);
        }
    }
}

/// The DSQL store's connection slot, shared by several requests, some
/// cancelled part-way, some bounded by a wait, with connects that are slow,
/// fail, or hand out a connection that later closes. Checked:
///
/// - one request uses the connection at a time;
/// - a connection whose request was dropped part-way is never used again
///   (it may be half-open, or carry the unfinished request);
/// - at most one connect runs at a time;
/// - the hold-off error appears only after a connect failed;
/// - every request ends (Shuttle reports a deadlock otherwise), and the slot
///   is free afterwards.
#[test]
fn the_connection_slot_under_concurrent_and_cancelled_requests() {
    use distributed_lock_client::conn_slot::ConnSlot;
    check(|| {
        block_on(async {
            let connects = Arc::new(AtomicUsize::new(0));
            let connecting = Arc::new(AtomicUsize::new(0));
            let failed = Arc::new(AtomicBool::new(false));
            let slot = {
                let (connects, connecting, failed) =
                    (connects.clone(), connecting.clone(), failed.clone());
                Arc::new(ConnSlot::new(
                    Arc::new(move || {
                        let (connects, connecting, failed) =
                            (connects.clone(), connecting.clone(), failed.clone());
                        Box::pin(async move {
                            let n = connecting.fetch_add(1, Ordering::SeqCst);
                            assert_eq!(n, 0, "two connects at once");
                            // The slot's connect limit can end a connect
                            // part-way (under Shuttle any timeout may fire
                            // early): it is over then, and has failed.
                            struct Over(Arc<AtomicUsize>, Arc<AtomicBool>, bool);
                            impl Drop for Over {
                                fn drop(&mut self) {
                                    self.0.fetch_sub(1, Ordering::SeqCst);
                                    if !self.2 {
                                        self.1.store(true, Ordering::SeqCst);
                                    }
                                }
                            }
                            let mut over = Over(connecting.clone(), failed.clone(), false);
                            let id = connects.fetch_add(1, Ordering::SeqCst);
                            yields(0, 4).await;
                            if shuttle::rand::thread_rng().gen_range(0..4) == 0 {
                                yields(0, 20).await; // a slow connect
                            }
                            let r = if shuttle::rand::thread_rng().gen_range(0..4) == 0 {
                                failed.store(true, Ordering::SeqCst);
                                Err(StoreError::Transient("53300 too many connections".into()))
                            } else {
                                Ok(FakeConn {
                                    id,
                                    closed: Arc::default(),
                                })
                            };
                            over.2 = true;
                            drop(over);
                            r
                        })
                    }),
                    Duration::from_secs(3600),
                ))
            };
            let busy = Arc::new(AtomicUsize::new(0));
            let abandoned: Arc<shuttle::sync::Mutex<Vec<usize>>> = Arc::default();
            let mut tasks = vec![];
            for _ in 0..3 {
                let (slot, busy, abandoned, failed) = (
                    slot.clone(),
                    busy.clone(),
                    abandoned.clone(),
                    failed.clone(),
                );
                let mut rng = shuttle::rand::thread_rng();
                let cancel_after = rng.gen_range(0..25u32);
                let cancels = rng.gen_bool(0.5);
                let bounded = rng.gen_bool(0.5);
                let requests = rng.gen_range(1..4);
                tasks.push(spawn(async move {
                    for _ in 0..requests {
                        let (busy, abandoned_) = (busy.clone(), abandoned.clone());
                        let req = slot.with_conn(
                            bounded.then_some(Duration::from_millis(300)),
                            Duration::from_secs(3600),
                            move |c: &mut FakeConn| {
                                Box::pin(async move {
                                    let abandoned = abandoned_;
                                    let n = busy.fetch_add(1, Ordering::SeqCst);
                                    let mut use_ = InUse {
                                        id: c.id,
                                        busy: &busy,
                                        abandoned: &abandoned,
                                        done: false,
                                    };
                                    assert_eq!(n, 0, "two requests on one connection");
                                    assert!(
                                        !abandoned.lock().unwrap().contains(&c.id),
                                        "connection {} reused after its request was dropped",
                                        c.id
                                    );
                                    yields(0, 4).await;
                                    if shuttle::rand::thread_rng().gen_range(0..6) == 0 {
                                        c.closed.store(true, Ordering::SeqCst);
                                    }
                                    use_.done = true;
                                })
                            },
                        );
                        let out = if cancels {
                            let polls = async {
                                for _ in 0..cancel_after {
                                    yield_now().await;
                                }
                            };
                            tokio::select! {
                                biased;
                                r = req => Some(r),
                                _ = polls => None,
                            }
                        } else {
                            Some(req.await)
                        };
                        if let Some(Err(StoreError::Transient(m))) = &out {
                            if m.contains("not reconnecting") {
                                assert!(failed.load(Ordering::SeqCst), "held off with no failure");
                                SLOT_SEEN[2].fetch_add(1, Ordering::Relaxed);
                            } else if m.contains("timed out waiting") {
                                SLOT_SEEN[3].fetch_add(1, Ordering::Relaxed);
                            }
                        }
                        if out.is_none() {
                            break;
                        }
                        sleep(Duration::from_millis(
                            shuttle::rand::thread_rng().gen_range(0..300),
                        ))
                        .await;
                    }
                }));
            }
            for t in tasks {
                t.await.unwrap();
            }
            // A dropped request's task is aborted, which takes effect at its
            // next await: give those tasks their turn.
            for _ in 0..1000 {
                if slot.is_free() {
                    break;
                }
                yield_now().await;
            }
            assert!(
                slot.is_free(),
                "the slot is still held after every request ended"
            );
            if !abandoned.lock().unwrap().is_empty() {
                SLOT_SEEN[0].fetch_add(1, Ordering::Relaxed);
            }
            if failed.load(Ordering::SeqCst) {
                SLOT_SEEN[1].fetch_add(1, Ordering::Relaxed);
            }
            reached(4);
        });
    });
    assert_reached(4);
    if std::env::var("SHUTTLE_REPLAY").is_err() {
        let n = |i: usize| SLOT_SEEN[i].load(Ordering::Relaxed);
        eprintln!(
            "test 4: executions with a request dropped on its connection {}, with a failed \
             connect {}; requests held off {}, timed out waiting for the slot {}",
            n(0),
            n(1),
            n(2),
            n(3)
        );
        assert!((0..4).all(|i| n(i) > 0), "the slot test missed a case");
    }
}

/// What the slot test reached: executions with a request dropped on its
/// connection, executions with a failed connect, requests held off,
/// requests that timed out waiting for the slot.
static SLOT_SEEN: [AtomicUsize; 4] = [const { AtomicUsize::new(0) }; 4];

/// A session that ends `Lost`, with a task reading the `Lease` meanwhile.
/// `Lost` is rare in `status_guard_and_validity_agree_across_tasks` (about
/// 1 run in 1,500), so there its rule had almost no coverage: once the
/// status has left `Held`, the guard is gone, and it never comes back. Here
/// another session takes the lock straight in the store at a random point,
/// so every run ends `Lost`.
#[test]
fn a_lost_session_drops_its_guard() {
    check(|| {
        block_on(async {
            let store = TestStore::new(0);
            let a = client(&store, 1);
            let Ok(Some(lease)) = a.acquire(KEY, Duration::from_secs(5)).await else {
                return;
            };
            let lease = Arc::new(lease);
            let done = Arc::new(AtomicBool::new(false));
            let observer = spawn({
                let (lease, done) = (lease.clone(), done.clone());
                async move {
                    let mut ended = false;
                    while !done.load(Ordering::SeqCst) {
                        let seen = look(&lease);
                        if seen.status != LeaseStatus::Held || ended {
                            ended = true;
                            assert!(
                                seen.guard.is_none(),
                                "status {:?} with a guard",
                                seen.status
                            );
                        }
                        yield_now().await;
                    }
                }
            });
            // Another session takes the lock, at a random point.
            for _ in 0..shuttle::rand::thread_rng().gen_range(0..4) {
                sleep(Duration::from_secs(1)).await;
            }
            // A heartbeat may land between the read and the write: retry.
            loop {
                let cur = store.inner.get(KEY).unwrap();
                let mut stolen = cur;
                stolen.record.owner = 2;
                stolen.record.fence = cur.record.version + 1;
                stolen.record.version = cur.record.version + 1;
                stolen.record.writer = 99;
                if store.inner.cas_now(KEY, Some(cur.record.version), stolen) == CasOutcome::Ok {
                    break;
                }
            }
            // The next heartbeat meets the new record.
            for _ in 0..20 {
                if lease.status() != LeaseStatus::Held {
                    break;
                }
                sleep(Duration::from_millis(500)).await;
            }
            // Time moves only when a task sleeps, so the holder may not have
            // run yet: nothing to check then.
            let st = lease.status();
            if st == LeaseStatus::Held {
                done.store(true, Ordering::SeqCst);
                observer.await.unwrap();
                return;
            }
            // Usually `Lost`; `Expired` if the heartbeat timed out first.
            assert!(
                matches!(st, LeaseStatus::Lost | LeaseStatus::Expired),
                "{st:?}"
            );
            assert!(
                lease.guard().is_none(),
                "{st:?} with a guard {:?}; status now {:?}; store {:?}",
                lease.guard(),
                lease.status(),
                store.inner.get(KEY)
            );
            done.store(true, Ordering::SeqCst);
            observer.await.unwrap();
            if st == LeaseStatus::Lost {
                reached(5);
            }
        });
    });
    assert_reached(5);
}
