//! A store's one connection, shared by every request, and the pacing of
//! reconnects after a failed connect.
//!
//! The DSQL store keeps one Postgres connection (`DsqlStore`). This module
//! is that logic without the database, generic over the connection, so the
//! Shuttle tests (`tests/shuttle.rs`) can run it against a fake connection
//! under every interleaving of the requests sharing it.

use std::future::Future;
use std::pin::Pin;
use std::sync::Arc;
use std::time::Duration;

use crate::rt::{self, AsyncMutex, Instant, JoinHandle, Mutex};
use crate::store::StoreError;

/// A connection: all the slot needs to know is whether it has closed.
pub trait Conn: Send + 'static {
    fn is_closed(&self) -> bool;
}

/// Opens a new connection. Each call runs in its own task.
pub type Connector<C> =
    Arc<dyn Fn() -> Pin<Box<dyn Future<Output = Result<C, StoreError>> + Send>> + Send + Sync>;

/// Paces reconnects after a connect fails. A connect costs the server far
/// more than a query (TLS, IAM authentication, a session), and the failures
/// that are worth retrying (53300 too many connections, 57P03 cannot
/// connect now) mean the server is short of exactly that. So after a failed
/// connect, requests fail at once with the same error, without connecting,
/// until a delay has passed: 100 ms doubled for each consecutive failure, up
/// to 5 s, with equal jitter. A successful connect resets it. The driver's
/// own retry backoff still applies on top.
#[derive(Default)]
pub(crate) struct Reconnect {
    failures: u32,
    pub(crate) not_before: Option<Instant>,
    last: Option<StoreError>,
}

impl Reconnect {
    const BASE: Duration = Duration::from_millis(100);
    const MAX: Duration = Duration::from_secs(5);

    /// The error to return instead of connecting, while backing off.
    pub(crate) fn holding_off(&self, now: Instant) -> Option<StoreError> {
        match (self.not_before, &self.last) {
            (Some(t), Some(e)) if now < t => Some(match e {
                StoreError::Fatal(m) => StoreError::Fatal(m.clone()),
                StoreError::Transient(m) => StoreError::Transient(format!(
                    "{m} (not reconnecting for {} ms after the failed connect)",
                    (t - now).as_millis()
                )),
            }),
            _ => None,
        }
    }

    pub(crate) fn failed(&mut self, now: Instant, e: &StoreError) {
        self.failures = self.failures.saturating_add(1);
        let doublings = (self.failures - 1).min(16);
        let d = Self::BASE.saturating_mul(1 << doublings).min(Self::MAX);
        let ms = d.as_millis() as u64;
        let jittered = ms / 2 + rt::random_inclusive(0, ms - ms / 2);
        self.not_before = Some(now + Duration::from_millis(jittered));
        self.last = Some(e.clone());
    }

    pub(crate) fn succeeded(&mut self) {
        *self = Reconnect::default();
    }
}

enum Slot<C> {
    Empty,
    /// A connect running in its own task, so a request that is cancelled
    /// while it waits (the driver's `rpc_timeout`) does not cancel it.
    /// The connect's result comes with when it finished, since the
    /// request that started it may have given up long before.
    Connecting(JoinHandle<(Result<C, StoreError>, Instant)>),
    Ready(C),
}

/// Clears the connection slot on drop unless the request finished.
struct Discard<'a, C> {
    conn: &'a mut Slot<C>,
    done: bool,
}

impl<C> Drop for Discard<'_, C> {
    fn drop(&mut self) {
        if !self.done {
            *self.conn = Slot::Empty;
        }
    }
}

/// The one connection, and how to get a new one.
pub struct ConnSlot<C> {
    slot: Arc<AsyncMutex<Slot<C>>>,
    /// After a failed connect, when the next may start (`Reconnect`).
    reconnect: Arc<Mutex<Reconnect>>,
    connector: Connector<C>,
    /// The limit on one connect, enforced here whatever the connector does.
    connect_limit: Duration,
}

impl<C: Conn> ConnSlot<C> {
    /// `connect_limit` bounds each connect, whatever `connector` does: a
    /// connect that does not finish in time fails `Transient`.
    pub fn new(connector: Connector<C>, connect_limit: Duration) -> Self {
        ConnSlot {
            connect_limit,
            slot: Arc::new(AsyncMutex::new(Slot::Empty)),
            reconnect: Arc::default(),
            connector,
        }
    }

    #[cfg(any(test, shuttle))]
    /// Replaces the limit on one connect (tests).
    pub fn set_connect_limit(&mut self, limit: Duration) {
        self.connect_limit = limit;
    }

    #[cfg(any(test, shuttle))]
    /// Replaces how new connections are made (tests).
    pub fn set_connector(&mut self, connector: Connector<C>) {
        self.connector = connector;
    }

    #[cfg(any(test, shuttle))]
    /// Puts a connection in the slot, as a connect would have (tests).
    pub async fn install(&self, c: C) {
        // await-audit: local: tests only, with no request in flight.
        *self.slot.lock().await = Slot::Ready(c);
    }

    #[cfg(any(test, shuttle))]
    /// True if the slot holds no connection and no connect is running
    /// (tests).
    pub async fn is_empty(&self) -> bool {
        // await-audit: local: tests only, with no request in flight.
        matches!(*self.slot.lock().await, Slot::Empty)
    }

    #[cfg(any(test, shuttle))]
    /// True if no request holds the slot now (tests).
    pub fn is_free(&self) -> bool {
        #[cfg(not(shuttle))]
        return self.slot.try_lock().is_ok();
        #[cfg(shuttle)]
        return self.slot.try_lock().is_some();
    }

    /// Runs `f` on a live connection, reconnecting if the old one closed,
    /// and returns what it returned, or `Ok(None)` if `f` ran out of
    /// `limit`.
    ///
    /// The whole request (the wait for the connection, the reconnect if one
    /// is needed, and `f`) runs in its own task, not in the caller's future.
    /// So a caller that polls this once and then keeps the future without
    /// polling it does not hold the connection: the task runs to its end,
    /// within `wait` and `limit`, and the next request gets the connection.
    /// Before, such a future held the connection for as long as the caller
    /// kept it, and the client's heartbeats on other keys could not get
    /// through (issues #12, #19).
    ///
    /// Dropping this future aborts the task. If `f` had started, the
    /// connection is discarded: it may be half-open, or still carry the
    /// unfinished request, and `is_closed()` would not say so until TCP
    /// gives up. The next call reconnects. A request abandoned this way is
    /// one the driver already treats as `Unknown`. A request that had not
    /// yet been given the connection has sent nothing.
    ///
    /// A reconnect runs in a task of its own too. If the request waiting for
    /// it is aborted, the connect goes on, and the next request waits for
    /// the same connect instead of starting a new one, so a connect slower
    /// than `rpc_timeout` still completes and fills the slot.
    ///
    /// `wait` bounds the wait for the connection (`None`: unbounded; every
    /// holder is bounded by its own `limit`). A request that gives up there
    /// has sent nothing. `limit` bounds `f` once it has the connection; it is
    /// not optional, so no request can hold the connection for ever. If `f`
    /// runs out of time, the connection is
    /// discarded as for an aborted request: `f` has started, so it may have
    /// sent something.
    pub async fn with_conn<T, F>(
        &self,
        wait: Option<Duration>,
        limit: Duration,
        f: F,
    ) -> Result<Option<T>, StoreError>
    where
        T: Send + 'static,
        F: for<'c> FnOnce(&'c mut C) -> Pin<Box<dyn Future<Output = T> + Send + 'c>>
            + Send
            + 'static,
    {
        let task = AbortOnDrop(rt::spawn(request(
            self.slot.clone(),
            self.reconnect.clone(),
            self.connector.clone(),
            self.connect_limit,
            wait,
            limit,
            f,
        )));
        // await-audit: task: the request runs in its own spawned task, bounded by `wait` and `limit` (and every other holder of the slot is bounded alike); dropping this aborts it.
        match task.await {
            Ok(r) => r,
            Err(e) => Err(StoreError::Transient(format!("request task failed: {e}"))),
        }
    }
}

/// Aborts the task when dropped.
struct AbortOnDrop<T>(JoinHandle<T>);

impl<T> Drop for AbortOnDrop<T> {
    fn drop(&mut self) {
        self.0.abort();
    }
}

impl<T> Future for AbortOnDrop<T> {
    type Output = <JoinHandle<T> as Future>::Output;
    fn poll(
        mut self: Pin<&mut Self>,
        cx: &mut std::task::Context<'_>,
    ) -> std::task::Poll<Self::Output> {
        Pin::new(&mut self.0).poll(cx)
    }
}

/// One request, in its own task (`ConnSlot::with_conn`).
async fn request<C, T, F>(
    slot: Arc<AsyncMutex<Slot<C>>>,
    reconnect: Arc<Mutex<Reconnect>>,
    connector: Connector<C>,
    connect_limit: Duration,
    wait: Option<Duration>,
    limit: Duration,
    f: F,
) -> Result<Option<T>, StoreError>
where
    C: Conn,
    F: for<'c> FnOnce(&'c mut C) -> Pin<Box<dyn Future<Output = T> + Send + 'c>>,
{
    let mut guard = match wait {
        // await-audit: bounded: every holder of the slot is a request task bounded by its own `wait` and `limit`, and a connect is bounded by the connect timeout.
        None => slot.lock_owned().await,
        Some(d) => rt::timeout(d, slot.lock_owned())
            .await
            .map_err(|_| StoreError::Transient("timed out waiting for the connection".into()))?,
    };
    // A connect that a request gave up on stays in the slot, and may finish
    // long before the next request comes: if it failed, its hold-off counts
    // from when it failed, and once that is over this request connects
    // again; if its connection has closed meanwhile, this request connects
    // again too (issue #27). One fresh connect at most per request.
    let arrived = Instant::now();
    let mut fresh = false;
    loop {
        if matches!(&*guard, Slot::Ready(c) if c.is_closed()) {
            *guard = Slot::Empty;
        }
        if matches!(*guard, Slot::Empty) {
            let held = reconnect.lock().unwrap().holding_off(Instant::now());
            if let Some(e) = held {
                return Err(e);
            }
            let connect = connector();
            *guard = Slot::Connecting(rt::spawn(async move {
                let r = match rt::timeout(connect_limit, connect).await {
                    Ok(r) => r,
                    Err(_) => Err(StoreError::Transient(format!(
                        "connect did not finish within {connect_limit:?}"
                    ))),
                };
                (r, Instant::now())
            }));
            fresh = true;
        }
        let connected = match &mut *guard {
            // Awaited by reference: aborting this task leaves the connect task
            // and its handle in the slot.
            // await-audit: task: the connect runs in its own spawned task, bounded by the 10 s connect timeout; this waits on its handle by reference.
            Slot::Connecting(h) => Some(h.await),
            _ => None,
        };
        match connected {
            Some(Ok((Ok(c), _))) => {
                reconnect.lock().unwrap().succeeded();
                *guard = Slot::Ready(c);
                if !fresh && matches!(&*guard, Slot::Ready(c) if c.is_closed()) {
                    continue;
                }
            }
            Some(Ok((Err(e), at))) => {
                *guard = Slot::Empty;
                let held = {
                    let mut r = reconnect.lock().unwrap();
                    r.failed(at, &e);
                    r.holding_off(Instant::now()).is_some()
                };
                if !fresh && at < arrived && !held {
                    continue;
                }
                return Err(e);
            }
            Some(Err(e)) => {
                *guard = Slot::Empty;
                return Err(StoreError::Transient(format!("connect task failed: {e}")));
            }
            None => {}
        }
        break;
    }
    let mut slot = Discard {
        conn: &mut guard,
        done: false,
    };
    let Slot::Ready(client) = &mut *slot.conn else {
        unreachable!("connected above");
    };
    let out = match rt::timeout(limit, f(client)).await {
        Ok(out) => out,
        // `slot` is not done, so dropping it discards the connection.
        Err(_) => return Ok(None),
    };
    slot.done = true;
    Ok(Some(out))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};

    struct Fake;

    impl Conn for Fake {
        fn is_closed(&self) -> bool {
            false
        }
    }

    /// Issue #27 (reproducer from the issue). A request an hour after a
    /// connect failed unseen connects again.
    #[tokio::test(start_paused = true)]
    async fn a_request_long_after_a_failed_connect_connects() {
        let connects = Arc::new(AtomicUsize::new(0));
        let n = connects.clone();
        // The first connect fails after 3 s; later ones succeed at once.
        let slot = ConnSlot::new(
            Arc::new(move || {
                let first = n.fetch_add(1, SeqCst) == 0;
                Box::pin(async move {
                    if first {
                        tokio::time::sleep(Duration::from_secs(3)).await;
                        return Err(StoreError::Fatal("28P01 (the first connect)".into()));
                    }
                    Ok(Fake)
                })
            }),
            Duration::from_secs(3600),
        );
        // A request gives up after 2 s, the default `rpc_timeout`.
        let request = slot.with_conn(None, Duration::from_secs(3600), |_: &mut Fake| {
            Box::pin(async {})
        });
        let gave_up = tokio::time::timeout(Duration::from_secs(2), request).await;
        assert!(gave_up.is_err());
        tokio::time::sleep(Duration::from_secs(3600)).await;
        // The request an hour later, and the connects started.
        let out = slot
            .with_conn(None, Duration::from_secs(3600), |_: &mut Fake| {
                Box::pin(async {})
            })
            .await;
        assert_eq!((out, connects.load(SeqCst)), (Ok(Some(())), 2));
    }

    struct Closing(Arc<std::sync::atomic::AtomicBool>);

    impl Conn for Closing {
        fn is_closed(&self) -> bool {
            self.0.load(SeqCst)
        }
    }

    /// Issue #27, its second case. A connect a request gave up on succeeds,
    /// and its server closes the connection before the next request: that
    /// request connects again instead of using the closed connection.
    #[tokio::test(start_paused = true)]
    async fn a_kept_connection_that_closed_is_replaced() {
        let connects = Arc::new(AtomicUsize::new(0));
        let first_closed = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let (n, fc) = (connects.clone(), first_closed.clone());
        let slot = ConnSlot::new(
            Arc::new(move || {
                let first = n.fetch_add(1, SeqCst) == 0;
                let fc = fc.clone();
                Box::pin(async move {
                    if first {
                        tokio::time::sleep(Duration::from_secs(3)).await;
                        return Ok(Closing(fc));
                    }
                    Ok(Closing(Arc::default()))
                })
            }),
            Duration::from_secs(3600),
        );
        let request = slot.with_conn(None, Duration::from_secs(3600), |_: &mut Closing| {
            Box::pin(async {})
        });
        assert!(tokio::time::timeout(Duration::from_secs(2), request)
            .await
            .is_err());
        tokio::time::sleep(Duration::from_secs(10)).await;
        first_closed.store(true, SeqCst);
        let out = slot
            .with_conn(None, Duration::from_secs(3600), |c: &mut Closing| {
                Box::pin(async move { c.is_closed() })
            })
            .await;
        assert_eq!((out, connects.load(SeqCst)), (Ok(Some(false)), 2));
    }
}
