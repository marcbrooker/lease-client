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
    Connecting(JoinHandle<Result<C, StoreError>>),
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
}

impl<C: Conn> ConnSlot<C> {
    pub fn new(connector: Connector<C>) -> Self {
        ConnSlot {
            slot: Arc::new(AsyncMutex::new(Slot::Empty)),
            reconnect: Arc::default(),
            connector,
        }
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
    /// has sent nothing. `limit` bounds `f` once it has the connection
    /// (`None`: no limit). If `f` runs out of time, the connection is
    /// discarded as for an aborted request: `f` has started, so it may have
    /// sent something.
    pub async fn with_conn<T, F>(
        &self,
        wait: Option<Duration>,
        limit: Option<Duration>,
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
    wait: Option<Duration>,
    limit: Option<Duration>,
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
    if matches!(&*guard, Slot::Ready(c) if c.is_closed()) {
        *guard = Slot::Empty;
    }
    if matches!(*guard, Slot::Empty) {
        let held = reconnect.lock().unwrap().holding_off(Instant::now());
        if let Some(e) = held {
            return Err(e);
        }
        *guard = Slot::Connecting(rt::spawn(connector()));
    }
    let connected = match &mut *guard {
        // Awaited by reference: aborting this task leaves the connect task
        // and its handle in the slot.
        // await-audit: task: the connect runs in its own spawned task, bounded by the 10 s connect timeout; this waits on its handle by reference.
        Slot::Connecting(h) => Some(h.await),
        _ => None,
    };
    match connected {
        Some(Ok(Ok(c))) => {
            reconnect.lock().unwrap().succeeded();
            *guard = Slot::Ready(c);
        }
        Some(Ok(Err(e))) => {
            *guard = Slot::Empty;
            reconnect.lock().unwrap().failed(Instant::now(), &e);
            return Err(e);
        }
        Some(Err(e)) => {
            *guard = Slot::Empty;
            return Err(StoreError::Transient(format!("connect task failed: {e}")));
        }
        None => {}
    }
    let mut slot = Discard {
        conn: &mut guard,
        done: false,
    };
    let Slot::Ready(client) = &mut *slot.conn else {
        unreachable!("connected above");
    };
    let out = match limit {
        None => f(client).await,
        Some(d) => match rt::timeout(d, f(client)).await {
            Ok(out) => out,
            // `slot` is not done, so dropping it discards the connection.
            Err(_) => return Ok(None),
        },
    };
    slot.done = true;
    Ok(Some(out))
}
