//! The runtime pieces the client is built on: tasks, timers, locks and
//! channels. None of this is public API.
//!
//! Normal builds use tokio and `std::sync::Mutex`, exactly as before this
//! module existed. Built with `--cfg shuttle` (`scripts/shuttle.sh`,
//! `tests/shuttle.rs`), they are Shuttle's executor and locks, `futures`'
//! channels, and a virtual clock, so that Shuttle can explore the
//! interleavings of callers, holder tasks and the store. That build is for
//! those tests only; the network stores (DynamoDB, DSQL) need tokio's I/O
//! and do not run in it.

#[cfg(not(shuttle))]
mod imp {
    use std::future::Future;

    pub(crate) use std::sync::Mutex;
    #[cfg(feature = "dsql")]
    pub(crate) use tokio::sync::Mutex as AsyncMutex;
    pub(crate) use tokio::sync::{mpsc, oneshot, watch};
    pub(crate) use tokio::task::JoinHandle;
    pub(crate) use tokio::time::{sleep, sleep_until, timeout, Instant};

    pub(crate) fn spawn<F>(f: F) -> JoinHandle<F::Output>
    where
        F: Future + Send + 'static,
        F::Output: Send + 'static,
    {
        tokio::spawn(f)
    }

    /// A random number in `lo..=hi`.
    #[allow(dead_code)]
    pub(crate) fn random_inclusive(lo: u64, hi: u64) -> u64 {
        // The OS generator, not `rand`'s thread generator, which `fork`
        // copies: forked workers would draw the same reconnect delays
        // (issue #34).
        use rand::TryRngCore;
        rand::Rng::random_range(&mut rand::rngs::OsRng.unwrap_err(), lo..=hi)
    }
}

#[cfg(shuttle)]
mod imp {
    use std::future::Future;
    use std::ops::{Add, AddAssign, Sub};
    use std::sync::atomic::Ordering;
    use std::time::Duration;

    pub(crate) use futures::channel::oneshot;
    pub(crate) use futures::lock::Mutex as AsyncMutex;
    pub(crate) use shuttle::future::JoinHandle;
    pub(crate) use shuttle::sync::Mutex;

    pub(crate) fn spawn<F>(f: F) -> JoinHandle<F::Output>
    where
        F: Future + Send + 'static,
        F::Output: Send + 'static,
    {
        shuttle::future::spawn(f)
    }

    /// A random number in `lo..=hi`, from Shuttle's generator, so a failing
    /// schedule replays.
    #[allow(dead_code)]
    pub(crate) fn random_inclusive(lo: u64, hi: u64) -> u64 {
        use shuttle::rand::Rng;
        shuttle::rand::thread_rng().gen_range(lo..=hi)
    }

    shuttle::lazy_static! {
        /// Virtual time in nanoseconds. Shuttle resets lazy statics for
        /// every execution, so each schedule starts at the same time.
        static ref CLOCK: shuttle::sync::atomic::AtomicU64 =
            shuttle::sync::atomic::AtomicU64::new(START);
    }

    /// An hour in, so nothing subtracts below zero.
    const START: u64 = 3_600_000_000_000;

    /// A point on the virtual clock. Time moves only when a task sleeps:
    /// a sleep until `t` yields a random number of times, moves the clock to
    /// `t` if it is behind, and yields again. So every wait can end early or late relative to
    /// the other tasks, as Shuttle's schedule decides, and the clock never
    /// goes back.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub struct Instant(u64);

    impl Instant {
        pub fn now() -> Instant {
            Instant(CLOCK.load(Ordering::SeqCst))
        }

        pub fn elapsed(&self) -> Duration {
            Instant::now().saturating_duration_since(*self)
        }

        pub fn saturating_duration_since(&self, earlier: Instant) -> Duration {
            Duration::from_nanos(self.0.saturating_sub(earlier.0))
        }

        pub fn duration_since(&self, earlier: Instant) -> Duration {
            self.saturating_duration_since(earlier)
        }

        pub fn checked_sub(&self, d: Duration) -> Option<Instant> {
            u64::try_from(d.as_nanos())
                .ok()
                .and_then(|n| self.0.checked_sub(n))
                .map(Instant)
        }

        fn add_nanos(self, d: Duration) -> Instant {
            Instant(
                self.0
                    .saturating_add(u64::try_from(d.as_nanos()).unwrap_or(u64::MAX)),
            )
        }
    }

    impl Add<Duration> for Instant {
        type Output = Instant;
        fn add(self, d: Duration) -> Instant {
            self.add_nanos(d)
        }
    }

    impl AddAssign<Duration> for Instant {
        fn add_assign(&mut self, d: Duration) {
            *self = self.add_nanos(d);
        }
    }

    impl Sub<Duration> for Instant {
        type Output = Instant;
        fn sub(self, d: Duration) -> Instant {
            self.checked_sub(d).unwrap_or(Instant(0))
        }
    }

    impl Sub<Instant> for Instant {
        type Output = Duration;
        fn sub(self, earlier: Instant) -> Duration {
            self.saturating_duration_since(earlier)
        }
    }

    pub async fn sleep_until(t: Instant) {
        // Already due: ready at once, as tokio's is.
        if Instant::now() >= t {
            return;
        }
        // A random number of yields first, so a timeout races the operation
        // it bounds (which also yields) and either can win.
        for _ in 0..random_inclusive(1, 8) {
            shuttle::future::yield_now().await;
        }
        CLOCK.fetch_max(t.0, Ordering::SeqCst);
        shuttle::future::yield_now().await;
    }

    pub async fn sleep(d: Duration) {
        sleep_until(Instant::now() + d).await
    }

    /// The future did not finish in time.
    #[derive(Debug)]
    pub struct Elapsed(());

    pub async fn timeout<F: Future>(d: Duration, f: F) -> Result<F::Output, Elapsed> {
        let deadline = Instant::now() + d;
        tokio::select! {
            biased;
            r = f => Ok(r),
            _ = sleep_until(deadline) => Err(Elapsed(())),
        }
    }

    /// tokio's `mpsc` interface, over `futures`' channel.
    pub(crate) mod mpsc {
        use futures::{SinkExt, StreamExt};

        pub struct Sender<T>(futures::channel::mpsc::Sender<T>);
        pub struct Receiver<T>(futures::channel::mpsc::Receiver<T>);

        #[derive(Debug)]
        pub struct SendError;

        pub fn channel<T>(n: usize) -> (Sender<T>, Receiver<T>) {
            let (s, r) = futures::channel::mpsc::channel(n.saturating_sub(1));
            (Sender(s), Receiver(r))
        }

        impl<T> Sender<T> {
            pub async fn send(&self, v: T) -> Result<(), SendError> {
                // await-audit: task: as tokio's `send`; the one receiver is the holder task, spawned and always polled.
                self.0.clone().send(v).await.map_err(|_| SendError)
            }
        }

        impl<T> Receiver<T> {
            pub async fn recv(&mut self) -> Option<T> {
                // await-audit: task: as tokio's `recv`: the holder task waits for release requests, and the `Lease` that sends them closes the channel when dropped.
                self.0.next().await
            }
        }
    }

    /// tokio's `watch` interface, on Shuttle's locks.
    pub(crate) mod watch {
        use std::ops::Deref;
        use std::sync::Arc;
        use std::task::{Poll, Waker};

        use shuttle::sync::{Mutex, MutexGuard};

        struct State<T> {
            value: T,
            version: u64,
            closed: bool,
            wakers: Vec<Waker>,
        }

        pub struct Sender<T>(Arc<Mutex<State<T>>>);
        pub struct Receiver<T> {
            shared: Arc<Mutex<State<T>>>,
            seen: u64,
        }

        #[derive(Debug)]
        pub struct SendError;
        #[derive(Debug)]
        pub struct RecvError;

        pub struct Ref<'a, T>(MutexGuard<'a, State<T>>);

        impl<T> Deref for Ref<'_, T> {
            type Target = T;
            fn deref(&self) -> &T {
                &self.0.value
            }
        }

        pub fn channel<T>(init: T) -> (Sender<T>, Receiver<T>) {
            let shared = Arc::new(Mutex::new(State {
                value: init,
                version: 0,
                closed: false,
                wakers: vec![],
            }));
            (Sender(shared.clone()), Receiver { shared, seen: 0 })
        }

        fn wake_all<T>(s: &mut State<T>) {
            for w in s.wakers.drain(..) {
                w.wake();
            }
        }

        impl<T> Sender<T> {
            pub fn send(&self, v: T) -> Result<(), SendError> {
                let mut s = self.0.lock().unwrap();
                s.value = v;
                s.version += 1;
                wake_all(&mut s);
                Ok(())
            }
        }

        impl<T> Drop for Sender<T> {
            fn drop(&mut self) {
                let mut s = self.0.lock().unwrap_or_else(|p| p.into_inner());
                s.closed = true;
                wake_all(&mut s);
            }
        }

        impl<T> Receiver<T> {
            pub fn borrow(&self) -> Ref<'_, T> {
                Ref(self.shared.lock().unwrap())
            }

            pub fn borrow_and_update(&mut self) -> Ref<'_, T> {
                let g = self.shared.lock().unwrap();
                self.seen = g.version;
                Ref(g)
            }

            pub async fn changed(&mut self) -> Result<(), RecvError> {
                std::future::poll_fn(|cx| {
                    let mut s = self.shared.lock().unwrap();
                    if s.version > self.seen {
                        self.seen = s.version;
                        Poll::Ready(Ok(()))
                    } else if s.closed {
                        Poll::Ready(Err(RecvError))
                    } else {
                        s.wakers.push(cx.waker().clone());
                        Poll::Pending
                    }
                })
                .await
            }
        }
    }
}

pub(crate) use imp::*;

/// The virtual clock and timers of the Shuttle build, for its tests.
#[cfg(shuttle)]
pub mod shuttle_time {
    pub use super::imp::{sleep, sleep_until, Instant};
}
