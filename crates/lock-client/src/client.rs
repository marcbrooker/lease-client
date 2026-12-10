//! The async driver: it runs the verified `lock_core::step` state machine,
//! performs each command against a [`Store`], and feeds the result back.
//!
//! Everything that decides anything lives in `lock_core`. This module only
//! moves bytes and time: it reads the raw monotonic clock, draws nonces, applies
//! timeouts, and maps store results to core events. Those duties are the
//! hypotheses of the refinement theorem (`docs/refinement.md`): the event
//! must reflect what the store returned, `now` must be the time the event
//! happened, and nonces must be fresh.

use std::collections::HashSet;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::time::Duration;

use crate::rt::{self, mpsc, oneshot, watch, Instant, Mutex};
use lock_core::{Command, Event, Record, State};

use crate::store::{CasOutcome, Store, StoreError, StoredRecord};

/// Timing configuration. All clients of a lock must use the same `lease`
/// (assumption A2), and the same clock and pause bounds, since each holder
/// derives its hold window from its own bounds on the assumption that every
/// waiter's clock meets them too.
///
/// [`LockClient::new`] (and [`Config::validate`]) reject a configuration
/// unless:
///
/// - the lease leaves a hold window ([`Config::hold`]) after the clock and
///   pause allowances, and the lease, pause bound and heartbeat period each
///   fit in an `i64` of milliseconds;
/// - `max_clock_rate_error_ppm` is below 1,000,000;
/// - `heartbeat_period`, `rpc_timeout` and `retry_backoff` are each at least
///   1 ms;
/// - `max(heartbeat_period, rpc_timeout) + rpc_timeout`, stretched by the
///   clock rate error, is shorter than the hold window, so a heartbeat
///   answered within its timeout renews the lease before it lapses. (A heartbeat goes out only once the previous one is
///   answered, so sends can be `rpc_timeout` apart when that is longer than
///   the period.)
#[derive(Clone, Copy, Debug)]
pub struct Config {
    /// How long a waiter waits for an unchanged record before taking it.
    pub lease: Duration,
    /// Bound on the clock rate error ρ of every client, in parts per million
    /// (assumption A1). Validity is judged on CLOCK_MONOTONIC_RAW, but the
    /// heartbeat timer and `rpc_timeout` run on tokio's CLOCK_MONOTONIC,
    /// which NTP slews, so ρ must also bound how fast or slow the slewed
    /// clock runs against the raw one (chrony's default `maxslewrate` is
    /// 83,333 ppm; ntpd slews at most 500 ppm).
    pub max_clock_rate_error_ppm: u32,
    /// Bound δ on the time between a holder's validity check and the effect
    /// of the action it guards (assumption A3).
    pub max_pause: Duration,
    /// How often the holder renews. A waiter re-reads the record at the same
    /// interval. The larger of this and `rpc_timeout`, plus `rpc_timeout`,
    /// must be shorter than the hold time.
    pub heartbeat_period: Duration,
    /// Timeout for one store request. A write that times out is `Unknown`.
    /// At least 1 ms (spec P8).
    pub rpc_timeout: Duration,
    /// The first delay before a failed read is retried. At least 1 ms; a
    /// value above the heartbeat period acts as the heartbeat period.
    /// Later retries double it, up to the heartbeat period, and once the
    /// client's retry budget is spent every retry waits the full heartbeat
    /// period; each delay is jittered between half and all of its value. So
    /// a client facing a failing store reads about as often as it polls a
    /// healthy one ([README, "Retries and load"](https://github.com/marcbrooker/lease-client#retries-and-load)).
    pub retry_backoff: Duration,
}

impl Default for Config {
    fn default() -> Self {
        Config {
            lease: Duration::from_secs(20),
            max_clock_rate_error_ppm: 1_000,
            max_pause: Duration::from_secs(2),
            heartbeat_period: Duration::from_secs(5),
            rpc_timeout: Duration::from_secs(2),
            retry_backoff: Duration::from_millis(100),
        }
    }
}

/// Largest millisecond value the backends can store (`bigint`).
const MAX_MS: u128 = i64::MAX as u128;

/// `d` in whole milliseconds, rounded down. For quantities where shorter is
/// the safe direction (the lease a waiter waits).
fn ms_floor(what: &str, d: Duration) -> Result<u64, Error> {
    let ms = d.as_nanos() / 1_000_000;
    if ms > MAX_MS {
        return Err(Error::Config(format!("{what} {d:?} is too large")));
    }
    Ok(ms as u64)
}

/// `d` in whole milliseconds, rounded up. For quantities where longer is the
/// safe direction (the pause bound the hold window must allow for).
fn ms_ceil(what: &str, d: Duration) -> Result<u64, Error> {
    let ms = d.as_nanos().div_ceil(1_000_000);
    if ms > MAX_MS {
        return Err(Error::Config(format!("{what} {d:?} is too large")));
    }
    Ok(ms as u64)
}

impl Config {
    /// The holder's validity window (spec 3.2), from
    /// [`lock_core::hold_window`]: the largest whole number of milliseconds
    /// `H` with `(H + 1) / (1 - ρ) + δ <= (L - 1) / (1 + ρ)`. The lease rounds
    /// down and the pause bound up. Proved in Lean (`hold_window_spec`).
    pub fn hold(&self) -> Result<Duration, Error> {
        let l = ms_floor("lease", self.lease)?;
        let d = ms_ceil("max_pause", self.max_pause)?;
        let ppm = self.max_clock_rate_error_ppm;
        if ppm >= 1_000_000 {
            return Err(Error::Config("clock rate error must be below 100%".into()));
        }
        match lock_core::hold_window(l, d, ppm) {
            Some(h) => Ok(Duration::from_millis(h)),
            None => Err(Error::Config(
                "lease is too short for the pause bound and clock error".into(),
            )),
        }
    }

    /// Checks the configuration as [`LockClient::new`] does, without a
    /// store. See [`Config`] for the rules.
    pub fn validate(&self) -> Result<(), Error> {
        self.core().map(|_| ())
    }

    fn core(&self) -> Result<lock_core::Config, Error> {
        let hold = self.hold()?;
        let ms = Duration::from_millis(1);
        // The core's clock counts whole milliseconds, so the driver may need
        // up to 1 ms past the deadline to see it pass (see `backoff`). An
        // rpc_timeout of at least that keeps acquire within P8's
        // `deadline + rpc_timeout`.
        if self.rpc_timeout < ms {
            return Err(Error::Config(format!(
                "rpc_timeout {:?} must be at least 1 ms",
                self.rpc_timeout
            )));
        }
        // A zero period would renew (and poll, as a waiter) in a busy loop.
        if self.heartbeat_period < ms {
            return Err(Error::Config(format!(
                "heartbeat period {:?} must be at least 1 ms",
                self.heartbeat_period
            )));
        }
        // A zero backoff would retry a read that fails at once (throttling,
        // say) in a busy loop against the store.
        if self.retry_backoff < ms {
            return Err(Error::Config(format!(
                "retry_backoff {:?} must be at least 1 ms",
                self.retry_backoff
            )));
        }
        // A renewed lease is dated from when its heartbeat was sent, so it
        // keeps the lease valid without a gap only if its response can
        // arrive, within rpc_timeout, before the hold window that heartbeat
        // extends runs out. Otherwise a heartbeat that is slow but in time
        // leaves the holder unable to act, and an unresolved one cannot be
        // resolved before the lease expires.
        //
        // The holder sends a heartbeat only once the previous one is
        // answered, so consecutive sends are up to max(heartbeat_period,
        // rpc_timeout) apart, not heartbeat_period: with rpc_timeout above
        // the period, a slow answer delays the next send past the schedule.
        //
        // Both are measured by tokio's timers, which run on CLOCK_MONOTONIC,
        // while validity is judged on CLOCK_MONOTONIC_RAW. NTP slews the
        // first and not the second, so a timer can run slow by up to the
        // clock rate error ρ: the rule is checked on the longest raw time
        // the timers can take, (spacing + rpc_timeout) / (1 - ρ)
        // (`lock_core::heartbeat_fits`, proved in Lean).
        if !lock_core::heartbeat_fits(
            self.heartbeat_period.as_nanos(),
            self.rpc_timeout.as_nanos(),
            self.max_clock_rate_error_ppm,
            hold.as_millis() as u64,
        ) {
            return Err(Error::Config(format!(
                "the larger of heartbeat period {:?} and rpc_timeout {:?}, plus rpc_timeout, \
                 allowing for the clock rate error, must be shorter than the hold time {:?} \
                 (the lease {:?} less the clock and pause allowances)",
                self.heartbeat_period, self.rpc_timeout, hold, self.lease
            )));
        }
        // The same roundings `hold` used, so the waiter waits exactly the
        // lease the hold window was derived from. The core sets the hold
        // window, and the poll interval from the heartbeat period
        // (`config_spec`).
        lock_core::config(
            ms_floor("lease", self.lease)?,
            ms_ceil("max_pause", self.max_pause)?,
            self.max_clock_rate_error_ppm,
            ms_floor("heartbeat_period", self.heartbeat_period)?,
        )
        .ok_or_else(|| {
            Error::Config("lease is too short for the pause bound and clock error".into())
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    Config(String),
    /// The store failed in a way retrying will not fix.
    Store(String),
    /// A record carries a longer lease than this client is configured for,
    /// so waiting `Config::lease` would not be safe (assumption A2).
    LeaseMismatch {
        record_ms: u64,
        configured_ms: u64,
    },
    /// The core returned a command the driver did not expect.
    Internal(String),
    /// `Lease::release` could not write the release: a heartbeat was still
    /// unresolved when the lease ran out. Nothing was released; the lock
    /// expires on its own after one lease.
    NotReleased(String),
    /// This client already has an `acquire` in progress, or a live `Lease`,
    /// for this key. A client runs at most one session per lock (the
    /// verified model has one session per client id): release or drop the
    /// `Lease`, or let the other `acquire` finish, first.
    KeyInUse(String),
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for Error {}

/// A fresh random identifier in `1..=i64::MAX`, so it fits every backend's
/// integer type and is never the "no nonce" value 0.
///
/// Drawn from the operating system's generator (`getrandom`), not `rand`'s
/// thread generator: `fork` copies the thread generator's state, so workers
/// forked without `exec` would draw the same owner ids and nonces and hold
/// one lock at once (issue #11). The OS generator is not copied.
pub fn random_id() -> u64 {
    use rand::TryRngCore;
    rand::Rng::random_range(&mut rand::rngs::OsRng.unwrap_err(), 1..=i64::MAX as u64)
}

/// The fencing check a store-side fenced write must perform: the lock record
/// for `key` still names `owner` at `fence` and is not released (spec 3.5).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FenceGuard {
    pub key: String,
    pub owner: u64,
    pub fence: u64,
}

/// Where a client's clock reads time from.
#[derive(Clone, Copy)]
enum Source {
    /// The raw hardware clock, which NTP does not adjust: on Linux
    /// `CLOCK_MONOTONIC_RAW`, elsewhere `std::time::Instant` (on macOS
    /// `CLOCK_UPTIME_RAW`, likewise unadjusted). Read at the epoch.
    Raw(RawInstant),
    /// tokio's clock, which follows tokio's paused time in tests and in the
    /// turmoil simulation. On Linux it is `CLOCK_MONOTONIC`, which NTP slews.
    /// Only `with_tokio_clock` (a test hook) and unit tests choose it.
    #[cfg_attr(not(distributed_lock_test_hooks), allow(dead_code))]
    Tokio(Instant),
}

/// A reading of the raw clock.
#[derive(Clone, Copy)]
struct RawInstant {
    #[cfg(target_os = "linux")]
    ns: u128,
    #[cfg(not(target_os = "linux"))]
    at: std::time::Instant,
}

impl RawInstant {
    fn now() -> Self {
        #[cfg(target_os = "linux")]
        {
            let t = rustix::time::clock_gettime(rustix::time::ClockId::MonotonicRaw);
            RawInstant {
                ns: t.tv_sec as u128 * 1_000_000_000 + t.tv_nsec as u128,
            }
        }
        #[cfg(not(target_os = "linux"))]
        RawInstant {
            at: std::time::Instant::now(),
        }
    }

    fn elapsed(&self) -> Duration {
        #[cfg(target_os = "linux")]
        {
            let ns = RawInstant::now().ns.saturating_sub(self.ns);
            Duration::from_nanos(ns.min(u64::MAX as u128) as u64)
        }
        #[cfg(not(target_os = "linux"))]
        self.at.elapsed()
    }
}

/// The client's local clock: time since the epoch, by its source, scaled by
/// a rate error. The rate error is zero except in simulation tests, which
/// use it to check assumption A1.
#[derive(Clone, Copy)]
struct Clock {
    source: Source,
    rate_ppm: i64,
}

impl Clock {
    fn raw() -> Self {
        Clock {
            source: Source::Raw(RawInstant::now()),
            rate_ppm: 0,
        }
    }

    fn elapsed(&self) -> Duration {
        match self.source {
            Source::Raw(epoch) => epoch.elapsed(),
            Source::Tokio(epoch) => epoch.elapsed(),
        }
    }

    fn now(&self) -> u64 {
        let real = self.elapsed().as_micros() as i128;
        (real * (1_000_000 + self.rate_ppm as i128) / 1_000_000_000) as u64
    }

    /// The first tokio instant at which the local clock reads `t`. Exact for
    /// the tokio source; for the raw source, measured from now.
    fn real_instant(&self, t: u64) -> Instant {
        let rate = 1_000_000 + self.rate_ppm as i128;
        let us = (t as i128 * 1_000_000_000 + rate - 1) / rate;
        let us = Duration::from_micros(us.clamp(0, u64::MAX as i128) as u64);
        match self.source {
            Source::Tokio(epoch) => epoch + us,
            Source::Raw(_) => {
                let (at, elapsed) = (Instant::now(), self.elapsed());
                match us.checked_sub(elapsed) {
                    Some(ahead) => at + ahead,
                    None => at.checked_sub(elapsed - us).unwrap_or(at),
                }
            }
        }
    }

    /// Sleeps until local time `t`, at least 1 ms, so a wake time of `now`
    /// (the deadline, say) cannot turn into a busy loop. The sleep is on
    /// tokio's clock; with the raw source it can end a little before or
    /// after `t` (by the rate at which NTP is slewing tokio's clock). The
    /// core reads the clock itself on waking, so an early wake costs an
    /// extra read and a late one a late action; neither is unsafe.
    async fn sleep_until(&self, t: u64) {
        let ahead_local = t.saturating_sub(self.now()) as i128;
        let real_ms = ahead_local * 1_000_000 / (1_000_000 + self.rate_ppm as i128);
        rt::sleep(Duration::from_millis(real_ms.max(1) as u64)).await;
    }
}

/// A lease's validity, as an observer installed with the test hooks
/// (`cfg(distributed_lock_test_hooks)`) sees it: whenever the lease's state changes, the real time at
/// which `Lease::is_valid` stops being true (`None`: it is not valid now).
#[derive(Clone, Copy, Debug)]
#[cfg_attr(not(distributed_lock_test_hooks), allow(dead_code))]
pub struct Validity {
    pub owner: u64,
    pub fence: u64,
    pub until: Option<Instant>,
    /// The lease is being released: the client has stopped acting on it.
    pub releasing: bool,
}

type Observer = Arc<dyn Fn(Validity) + Send + Sync>;

/// One step of the core, as a step observer installed with the test hooks
/// (`cfg(distributed_lock_test_hooks)`) sees it: the state before, the event, the local time the core was
/// given, the state after and the command.
pub type StepObserver = Arc<dyn Fn(State, Event, u64, State, Command) + Send + Sync>;

struct Driver<S> {
    store: Arc<S>,
    cfg: Config,
    core: lock_core::Config,
    me: u64,
    clock: Clock,
    observer: Option<Observer>,
    steps: Option<StepObserver>,
    /// Where nonces come from: `None` is the OS generator (`random_id`); a
    /// seeded RNG only
    /// with the test hooks (`cfg(distributed_lock_test_hooks)`), so a
    /// simulation replays exactly.
    nonces: Option<Arc<Mutex<rand::rngs::StdRng>>>,
    /// Shared by every session of one `LockClient`.
    retries: Arc<Mutex<RetryBudget>>,
}

impl<S> Clone for Driver<S> {
    fn clone(&self) -> Self {
        Driver {
            store: self.store.clone(),
            cfg: self.cfg,
            core: self.core,
            me: self.me,
            clock: self.clock,
            observer: self.observer.clone(),
            steps: self.steps.clone(),
            nonces: self.nonces.clone(),
            retries: self.retries.clone(),
        }
    }
}

/// How the driver paces the reads it retries: a failed read while
/// acquiring, while resolving a write whose outcome is `Unknown`, and while
/// resolving a heartbeat.
///
/// Retries are where a client adds load to a store that is already failing,
/// often because it is overloaded. Two mechanisms bound that load. The delay
/// before a retry doubles with each consecutive failed request of the
/// client, from `retry_backoff` up to the heartbeat period. And retries
/// spend from a token bucket of 10 tokens that every successful request
/// refills by a tenth of a token, counted exactly (`lock_core::Budget`,
/// proved in Lean; issue #40). While the bucket
/// has a token, retries follow the doubling delays; once it is empty, every
/// retry waits the full heartbeat period. A waiter reads once per heartbeat
/// period anyway, so a client facing a failing store reads about as often
/// as it would facing a healthy one. The bucket also caps the extra load at
/// partial failure rates, where successes keep resetting the doubling: past
/// about one failure in eleven requests the bucket drains. The caller adds
/// jitter (`Driver::spread`). The budget belongs to the `LockClient`, so a new
/// `acquire` does not reset it, and all its keys share it.
///
/// None of this changes what the core decides; it only changes when the
/// driver performs a read the core asked for again.
#[derive(Debug)]
pub(crate) struct RetryBudget(lock_core::Budget);

impl Default for RetryBudget {
    fn default() -> Self {
        RetryBudget(lock_core::budget_full())
    }
}

/// The arithmetic is the core's, counted in tenths of a token, and proved
/// in Lean (`lock_core::budget_note`, `has_token`, `budget_spend`,
/// `doubled`; issue #40).
impl RetryBudget {
    /// Whole tokens in a full bucket.
    #[cfg(test)]
    pub(crate) const CAPACITY: usize = 10;

    fn note(&mut self, ok: bool) {
        self.0 = lock_core::budget_note(self.0, ok);
    }

    fn streak(&self) -> u32 {
        self.0.streak
    }

    /// The delay before the next retry, in milliseconds, before jitter:
    /// `base` doubled for each earlier failure in the streak, at most `cap`,
    /// or `cap` when the bucket is empty.
    #[cfg(test)]
    fn delay(&mut self, base: u64, cap: u64) -> u64 {
        let (doubled, has_token) = self.doubled(base);
        let core = lock_core::Config {
            lease: cap,
            hold: cap,
            poll: cap,
        };
        self.spend();
        lock_core::retry_delay(core, doubled, has_token)
    }

    /// `base` doubled for each earlier failure in the streak, and whether
    /// a token is left. `lock_core::retry_delay` caps it.
    fn doubled(&self, base: u64) -> (u64, bool) {
        (
            lock_core::doubled(self.0, base),
            lock_core::has_token(self.0),
        )
    }

    /// Spends a token for a retry, if there is one.
    fn spend(&mut self) {
        self.0 = lock_core::budget_spend(self.0);
    }
}

impl<S: Store> Driver<S> {
    fn now(&self) -> u64 {
        self.clock.now()
    }

    fn step(&self, s: State, ev: Event) -> (State, Command) {
        let nonce = match &self.nonces {
            Some(rng) => rand::Rng::random_range(&mut *rng.lock().unwrap(), 1..=i64::MAX as u64),
            None => random_id(),
        };
        let now = self.now();
        let (s2, cmd) = lock_core::step(self.core, self.me, s, ev, now, nonce);
        if let Some(observe) = &self.steps {
            observe(s, ev, now, s2, cmd);
        }
        (s2, cmd)
    }

    fn check_lease(&self, r: &Option<StoredRecord>) -> Result<Option<Record>, Error> {
        match r {
            None => Ok(None),
            Some(sr) => {
                let configured_ms = self.core.lease;
                if !sr.record.released && sr.lease_ms > configured_ms {
                    return Err(Error::LeaseMismatch {
                        record_ms: sr.lease_ms,
                        configured_ms,
                    });
                }
                Ok(Some(sr.record))
            }
        }
    }

    /// A number in `0..=n` that differs between clients: a hash of the
    /// owner id (random, so unrelated between clients), the local time and
    /// `salt`. Deterministic, so a test or a simulation run replays.
    fn spread(&self, n: u64, salt: u64) -> u64 {
        // splitmix64's finaliser.
        let mut z = self.me ^ self.now().rotate_left(21) ^ salt.rotate_left(42);
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^= z >> 31;
        match n.checked_add(1) {
            Some(m) => z % m,
            None => z,
        }
    }

    /// Records the outcome of one store request in the retry budget.
    fn note(&self, ok: bool) {
        self.retries.lock().unwrap().note(ok);
    }

    /// Waits before a failed read is retried (see [`RetryBudget`]), but
    /// never past the deadline (an acquisition's, or the end of the lease
    /// while a heartbeat is unresolved): once it has passed the core gives
    /// up on the next step, so there is nothing to wait for (spec P8).
    ///
    /// The delay is capped at the heartbeat period, whatever
    /// `retry_backoff` is (issue #14). If the delay would end after the last
    /// moment a read can still be answered before the deadline
    /// (`deadline - rpc_timeout`), the retry goes out at that moment
    /// instead, so a store that came back in time is still seen (issue
    /// #20). If that moment has passed too, the retry goes out as due if
    /// that is by the deadline. Otherwise nothing is retried: the driver
    /// wakes 1 ms past the deadline for the core to give up, and spends no
    /// retry token (issue #23).
    async fn backoff(&self, deadline: Option<u64>) {
        let base = ms_floor("retry_backoff", self.cfg.retry_backoff).unwrap_or(u64::MAX);
        let ((doubled, has_token), streak) = {
            let r = self.retries.lock().unwrap();
            (r.doubled(base), r.streak())
        };
        let delay = lock_core::retry_delay(self.core, doubled, has_token);
        // Equal jitter: half the delay, plus up to the other half, differing
        // between clients, so clients that failed together do not retry
        // together.
        let backoff = (delay / 2 + self.spread(delay - delay / 2, streak as u64)).max(1);
        let now = self.now();
        let rpc = ms_ceil("rpc_timeout", self.cfg.rpc_timeout).unwrap_or(u64::MAX);
        let until = match lock_core::retry_at(now, backoff, deadline, rpc) {
            lock_core::Retry::At(t) => {
                self.retries.lock().unwrap().spend();
                t
            }
            lock_core::Retry::GiveUp(t) => t,
        };
        if until > now {
            self.clock.sleep_until(until).await;
        }
    }

    async fn perform(
        &self,
        key: &str,
        cmd: Command,
        deadline: Option<u64>,
    ) -> Result<Option<Event>, Error> {
        match cmd {
            Command::Read => match rt::timeout(self.cfg.rpc_timeout, self.store.read(key)).await {
                Ok(Ok(r)) => {
                    self.note(true);
                    Ok(Some(Event::ReadDone(self.check_lease(&r)?)))
                }
                Ok(Err(StoreError::Fatal(e))) => Err(Error::Store(e)),
                Ok(Err(StoreError::Transient(_))) | Err(_) => {
                    self.note(false);
                    self.backoff(deadline).await;
                    Ok(Some(Event::ReadFailed))
                }
            },
            Command::Cas { expect, new } => {
                let stored = StoredRecord {
                    record: new,
                    lease_ms: self.core.lease,
                };
                let fut = self.store.cas(key, expect, stored);
                match rt::timeout(self.cfg.rpc_timeout, fut).await {
                    Ok(CasOutcome::Ok) => {
                        self.note(true);
                        Ok(Some(Event::CasOk))
                    }
                    Ok(CasOutcome::Conflict(r)) => {
                        self.note(true);
                        Ok(Some(Event::CasConflict(self.check_lease(&r)?)))
                    }
                    // A timed-out write may still be applied later.
                    Ok(CasOutcome::Unknown(_)) | Err(_) => {
                        self.note(false);
                        Ok(Some(Event::CasUnknown))
                    }
                    Ok(CasOutcome::Fatal(e)) => Err(Error::Store(e)),
                }
            }
            Command::SleepUntil(t) => {
                self.clock.sleep_until(t).await;
                Ok(Some(Event::Wake))
            }
            _ => Ok(None),
        }
    }

    /// Steps the core from `s` on `ev` and keeps performing commands until
    /// one ends the drive. `on_state` sees every intermediate state.
    async fn drive(
        &self,
        key: &str,
        mut s: State,
        mut ev: Event,
        on_state: &(dyn Fn(State) + Send + Sync),
    ) -> Result<(State, Command), Error> {
        loop {
            let (s2, cmd) = self.step(s, ev);
            s = s2;
            on_state(s);
            match self
                .perform(key, cmd, lock_core::give_up_at(self.core, s))
                .await?
            {
                Some(next) => ev = next,
                None => return Ok((s, cmd)),
            }
        }
    }
}

/// Keys with a session (an `acquire` in progress or a live `Lease`) in one
/// `LockClient`.
type Active = Arc<Mutex<HashSet<String>>>;

/// Marks a key as in use by this client until dropped.
struct Claim {
    active: Active,
    key: String,
}

impl Drop for Claim {
    fn drop(&mut self) {
        // A drop must not panic: it may run while another panic unwinds,
        // which would abort the process. The set holds plain strings, so a
        // poisoned lock still holds a usable set.
        self.active
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
            .remove(&self.key);
    }
}

/// A lock client for one store. Each client has its own owner id.
pub struct LockClient<S> {
    driver: Driver<S>,
    active: Active,
}

impl<S: Store> LockClient<S> {
    /// A client with a fresh random owner id. Fails if `cfg` breaks one of
    /// the rules on [`Config`].
    pub fn new(store: S, cfg: Config) -> Result<Self, Error> {
        Self::with_owner(store, cfg, random_id())
    }

    /// A client with a chosen owner id. Ids must be unique among the clients
    /// of a lock and in `1..=i64::MAX`. Two clients with the same id are two
    /// sessions the protocol cannot tell apart; prefer [`LockClient::new`].
    pub fn with_owner(store: S, cfg: Config, owner: u64) -> Result<Self, Error> {
        if owner == 0 || owner > i64::MAX as u64 {
            return Err(Error::Config("owner id must be in 1..=i64::MAX".into()));
        }
        Ok(LockClient {
            driver: Driver {
                store: Arc::new(store),
                core: cfg.core()?,
                cfg,
                me: owner,
                clock: Clock::raw(),
                observer: None,
                steps: None,
                nonces: None,
                retries: Arc::default(),
            },
            active: Arc::default(),
        })
    }

    /// Reads time from tokio's clock instead of the raw hardware clock, for
    /// tests under tokio's paused time (`start_paused`, `time::advance`) and
    /// simulations such as turmoil, where only tokio's clock moves.
    ///
    /// Not for production: on Linux tokio's clock is `CLOCK_MONOTONIC`,
    /// which NTP slews (chrony by up to 83,333 ppm by default), possibly
    /// beyond `max_clock_rate_error_ppm`. By default a client uses
    /// `CLOCK_MONOTONIC_RAW`, which NTP does not adjust. Under paused time
    /// the raw clock does not move, so a client without this waits in real
    /// time, spinning through tokio's auto-advanced sleeps.
    ///
    /// Only built with the `distributed_lock_test_hooks` cfg, which
    /// production builds must not enable.
    #[cfg(distributed_lock_test_hooks)]
    pub fn with_tokio_clock(mut self) -> Self {
        self.driver.clock.source = Source::Tokio(Instant::now());
        self
    }

    /// Makes this client's clock run fast (positive) or slow (negative) by
    /// `ppm` parts per million. For simulation tests of assumption A1 only.
    #[cfg(distributed_lock_test_hooks)]
    pub fn with_clock_rate_error(mut self, ppm: i64) -> Self {
        assert!(ppm.abs() < 1_000_000);
        self.driver.clock.rate_ppm = ppm;
        self
    }

    /// Calls `f` whenever a lease of this client changes state, with the
    /// real time until which it is valid. For a simulation's mutual-exclusion
    /// oracle only.
    #[cfg(distributed_lock_test_hooks)]
    pub fn with_validity_observer(mut self, f: impl Fn(Validity) + Send + Sync + 'static) -> Self {
        self.driver.observer = Some(Arc::new(f));
        self
    }

    /// Calls `f` on every step of the core, for a simulation's transition
    /// coverage and its model monitor only.
    #[cfg(distributed_lock_test_hooks)]
    pub fn with_step_observer(
        mut self,
        f: impl Fn(State, Event, u64, State, Command) + Send + Sync + 'static,
    ) -> Self {
        self.driver.steps = Some(Arc::new(f));
        self
    }

    /// Draws nonces from an RNG seeded with `seed` instead of the OS
    /// generator, so a simulation run replays exactly. For simulation only: every
    /// client of a lock needs a different seed, or their nonces collide and
    /// one client can take another's write for its own (spec 3.4).
    #[cfg(distributed_lock_test_hooks)]
    pub fn with_nonce_seed(mut self, seed: u64) -> Self {
        use rand::SeedableRng;
        self.driver.nonces = Some(Arc::new(Mutex::new(rand::rngs::StdRng::seed_from_u64(
            seed,
        ))));
        self
    }

    pub fn owner(&self) -> u64 {
        self.driver.me
    }

    pub fn store(&self) -> &S {
        &self.driver.store
    }

    /// Tries to acquire `key`, giving up after `wait`. Returns `None` if the
    /// lock was not acquired by then. Taking a lock someone else holds needs
    /// `wait` of at least one lease. Returns within `wait` plus one
    /// `rpc_timeout` (spec P8): no request starts after the deadline, and no
    /// backoff runs more than 1 ms past it, which `rpc_timeout` covers. A
    /// `wait` too large to represent means no deadline.
    ///
    /// A conditional write may land after `acquire` stopped waiting for it:
    /// when the future is dropped (cancelled, or under a caller's timeout)
    /// with a write in flight, or when `None` is returned because the write
    /// timed out at the deadline. The store then names this client with no
    /// `Lease` to renew or release it, and other clients wait out one lease
    /// (spec 3.4, P5). That is safe, but costs that wait.
    ///
    /// Fails with [`Error::KeyInUse`] if this client already has an
    /// `acquire` in progress or a live `Lease` for `key`.
    pub async fn acquire(&self, key: &str, wait: Duration) -> Result<Option<Lease>, Error> {
        let claim = {
            let mut active = self.active.lock().unwrap();
            if !active.insert(key.to_string()) {
                return Err(Error::KeyInUse(key.to_string()));
            }
            Claim {
                active: self.active.clone(),
                key: key.to_string(),
            }
        };
        let wait_ms = u64::try_from(wait.as_millis()).unwrap_or(u64::MAX);
        let deadline = self.driver.now().saturating_add(wait_ms);
        let (s, cmd) = loop {
            let (s, cmd) = self
                .driver
                .drive(key, State::Idle, Event::Acquire { deadline }, &|_| {})
                .await?;
            // The caller may not have polled this future for a while after
            // the claim was written (it was starved, or the runtime was
            // stalled), or the core resolved an unknown write only after the
            // lease had run out. If the lease has already run out by our own
            // clock, another client may hold the lock, so never hand back a
            // lease that is dead on arrival. While `wait` has not run out,
            // acquire again (the record may still name us, so this waits out
            // one lease, as after any acquire that gives up). Past the
            // deadline, report that nothing was acquired.
            if matches!(cmd, Command::Acquired { .. })
                && !lock_core::is_valid(self.driver.core, s, self.driver.now())
            {
                if self.driver.now() < deadline {
                    continue;
                }
                return Ok(None);
            }
            break (s, cmd);
        };
        match cmd {
            Command::Acquired { fence } => Ok(Some(Lease::start(
                self.driver.clone(),
                key,
                fence,
                s,
                claim,
            ))),
            Command::NotAcquired => Ok(None),
            other => Err(Error::Internal(format!("acquire ended with {other:?}"))),
        }
    }

    /// Reads the lock record without acquiring it, within `rpc_timeout`.
    pub async fn read(&self, key: &str) -> Result<Option<StoredRecord>, Error> {
        let read = self.driver.store.read(key);
        match rt::timeout(self.driver.cfg.rpc_timeout, read).await {
            Ok(Ok(r)) => Ok(r),
            Ok(Err(StoreError::Fatal(e)) | Err(StoreError::Transient(e))) => Err(Error::Store(e)),
            Err(_) => Err(Error::Store(format!(
                "read timed out after {:?}",
                self.driver.cfg.rpc_timeout
            ))),
        }
    }
}

/// What the holder's background task reports.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LeaseStatus {
    Held,
    /// A heartbeat found another owner.
    Lost,
    /// A heartbeat failed fatally; the lease will run out.
    Failed(String),
    /// The lease ran out while a heartbeat was unresolved (the store was
    /// unreachable, say). The lock was not released; it expires on its own.
    Expired,
    Released,
}

struct Shared {
    state: Mutex<State>,
    core: lock_core::Config,
    clock: Clock,
    owner: u64,
    fence: u64,
    observer: Option<Observer>,
    /// Why the holder task stopped, if it failed: what a later `release`
    /// returns.
    terminal: Mutex<Option<Error>>,
    /// Set by `Lease::drop`. `abort` stops the holder task only when its
    /// current poll returns, and one poll can run on past several ready
    /// awaits (a heartbeat timer already due, say), so the holder checks
    /// this before it starts a heartbeat.
    dropped: AtomicBool,
}

impl Shared {
    fn now(&self) -> u64 {
        self.clock.now()
    }

    /// Records the core's new state, and tells the observer, if any, how
    /// long the lease is now valid.
    fn set(&self, s: State) {
        *self.state.lock().unwrap() = s;
        if let Some(observe) = &self.observer {
            // `is_valid` holds while the local clock reads at most
            // lease_start + hold.
            let until = lock_core::lease_start(s).map(|start| {
                self.clock
                    .real_instant(start.saturating_add(self.core.hold).saturating_add(1))
            });
            observe(Validity {
                owner: self.owner,
                fence: self.fence,
                until,
                releasing: matches!(s, State::Releasing),
            });
        }
    }
}

/// A held lock. A background task renews it every `heartbeat_period` until
/// it is released, lost, or dropped. Dropping a `Lease` stops the heartbeats
/// without releasing; the lock then expires after one lease.
pub struct Lease {
    key: String,
    owner: u64,
    fence: u64,
    shared: Arc<Shared>,
    release_tx: mpsc::Sender<oneshot::Sender<Result<(), Error>>>,
    status: watch::Receiver<LeaseStatus>,
    task: rt::JoinHandle<()>,
    /// Frees the key for this client's next `acquire` when the `Lease` goes.
    _claim: Claim,
}

impl Lease {
    fn start<S: Store>(driver: Driver<S>, key: &str, fence: u64, s: State, claim: Claim) -> Lease {
        let shared = Arc::new(Shared {
            state: Mutex::new(s),
            core: driver.core,
            clock: driver.clock,
            owner: driver.me,
            fence,
            observer: driver.observer.clone(),
            terminal: Mutex::new(None),
            dropped: AtomicBool::new(false),
        });
        shared.set(s);
        let (release_tx, release_rx) = mpsc::channel(1);
        let (status_tx, status) = watch::channel(LeaseStatus::Held);
        // The session's end is tied to the task's future, made here, not to
        // its body: a future is dropped without running when its runtime
        // shuts down before polling it, and the body never starts (issue
        // #39).
        let task = rt::spawn(holder_task(
            driver.clone(),
            key.to_string(),
            SessionOver(shared.clone()),
            release_rx,
            status_tx,
        ));
        Lease {
            key: key.to_string(),
            owner: driver.me,
            fence,
            shared,
            release_tx,
            status,
            task,
            _claim: claim,
        }
    }

    pub fn key(&self) -> &str {
        &self.key
    }

    pub fn owner(&self) -> u64 {
        self.owner
    }

    /// The fencing token: strictly larger than every earlier holder's (P2).
    pub fn fence(&self) -> u64 {
        self.fence
    }

    /// True while this client may act on the lease, by its own clock
    /// (spec 3.2). Mutual exclusion (P1) rests on the timing assumptions; use
    /// [`Lease::guard`] with a fenced write where that matters.
    pub fn is_valid(&self) -> bool {
        let s = *self.shared.state.lock().unwrap();
        lock_core::is_valid(self.shared.core, s, self.shared.now())
    }

    /// The check a fenced write must make in the store, while this client
    /// still believes it holds the lock. It does not depend on the lease being
    /// valid: the store decides (spec 3.5, P3).
    pub fn guard(&self) -> Option<FenceGuard> {
        let s = *self.shared.state.lock().unwrap();
        lock_core::fence(s).map(|fence| FenceGuard {
            key: self.key.clone(),
            owner: self.owner,
            fence,
        })
    }

    /// The renewal task's state. If the task stopped without reporting (its
    /// runtime was shut down, or it was aborted), the lease is no longer
    /// renewed, so this is `Failed` and not a stale `Held`.
    pub fn status(&self) -> LeaseStatus {
        // Whether the task has finished is read first: it sends its final
        // status before it finishes, so a status read after that is final.
        // Read the other way round, a session that just ended `Lost` could
        // be reported `Failed` (issue #24).
        let finished = self.task.is_finished();
        let s = self.status.borrow().clone();
        if s == LeaseStatus::Held && finished {
            return LeaseStatus::Failed("the lease's renewal task stopped".into());
        }
        s
    }

    /// Once the holder task has dropped its channels it is ending: wait for
    /// it to finish, so `status` no longer says `Held` (issue #24).
    async fn task_ended(&mut self) {
        if !self.task.is_finished() {
            // await-audit: task: the holder task has dropped its channels, so it is ending; this waits for it to finish.
            let _ = (&mut self.task).await;
        }
    }

    /// Waits until the status changes from `Held`.
    pub async fn wait_lost(&mut self) -> LeaseStatus {
        while *self.status.borrow_and_update() == LeaseStatus::Held {
            // await-audit: task: the watch channel is fed by the holder task, which is spawned and always polled; if it ends the sender drops and this returns Err.
            if self.status.changed().await.is_err() {
                self.task_ended().await;
                break;
            }
        }
        self.status()
    }

    /// Releases the lock. If a heartbeat is outstanding, waits for it to
    /// resolve first, but only while the lease is still valid: a heartbeat
    /// still unresolved when the lease runs out (the store unreachable, say)
    /// is abandoned and `release` returns [`Error::NotReleased`].
    ///
    /// Succeeds without writing if the lock was already lost. Returns the
    /// heartbeat's error if one had failed fatally, since then nothing was
    /// released.
    ///
    /// Release is best-effort (spec 3.3). `Ok` means the session has ended
    /// and a release write was attempted, unless the lock was already lost.
    /// If that write timed out, was never sent, or met a version that had
    /// moved on (a late heartbeat landing first), the store may still name
    /// this client; the lock then expires on its own after one lease. Stop
    /// acting on the lock before calling `release`: another client may take
    /// it as soon as the release write lands, before `release` returns.
    pub async fn release(mut self) -> Result<(), Error> {
        let (tx, rx) = oneshot::channel();
        // await-audit: task: the receiver is the holder task, spawned and always polled; it drops the receiver when it ends, which makes this return Err.
        if self.release_tx.send(tx).await.is_ok() {
            // A send can succeed after the holder task has ended: tokio's
            // `send` takes a permit, and the push that follows succeeds
            // even if the receiver closed and drained the channel in
            // between. The request then sits in the channel, its reply
            // sender is never dropped, and `rx` would wait for ever (issue
            // #5). So wait for the reply or for the task to end, whichever
            // comes first; a reply the task sent before ending wins.
            let reply = tokio::select! {
                biased;
                // await-audit: task: the holder task answers within its own timeouts (rpc_timeout per request, lease end overall) or drops the sender.
                r = rx => r.ok(),
                // await-audit: task: the holder task's handle; it ends when the task does, which the branch above bounds.
                _ = &mut self.task => None,
            };
            if let Some(result) = reply {
                return result;
            }
        }
        // The holder task had already stopped, or is stopping: report why.
        self.task_ended().await;
        match self.status() {
            LeaseStatus::Lost | LeaseStatus::Released => Ok(()),
            LeaseStatus::Expired => Err(Error::NotReleased(
                "the lease had run out with a heartbeat unresolved".into(),
            )),
            LeaseStatus::Failed(m) => Err(self
                .shared
                .terminal
                .lock()
                .unwrap()
                .take()
                .unwrap_or(Error::Store(m))),
            LeaseStatus::Held => Err(Error::Internal(
                "the lease's holder task stopped unexpectedly".into(),
            )),
        }
    }
}

impl std::fmt::Debug for Lease {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Lease")
            .field("key", &self.key)
            .field("owner", &self.owner)
            .field("fence", &self.fence)
            .field("status", &self.status())
            .finish()
    }
}

impl Drop for Lease {
    fn drop(&mut self) {
        self.shared.dropped.store(true, Ordering::SeqCst);
        self.task.abort();
    }
}

type ReleaseReply = oneshot::Sender<Result<(), Error>>;

/// True while a heartbeat is outstanding, when the core accepts a `Release`
/// without sending anything (`step_release_spec`).
fn heartbeat_out(s: State) -> bool {
    matches!(s, State::Renewing { .. } | State::RenewResolving { .. })
}

/// The holder's event loop. Every decision is the core's: the loop delivers
/// the heartbeat timer, store responses, and release requests as events, and
/// performs the commands it gets back.
/// Ends the session in `Shared` when the holder task ends, normally or not.
struct SessionOver(Arc<Shared>);

impl Drop for SessionOver {
    fn drop(&mut self) {
        // A drop must not panic: it may run while a panic unwinds.
        *self.0.state.lock().unwrap_or_else(|p| p.into_inner()) = State::Idle;
    }
}

/// `over` ends the session however this task ends (its session over, a
/// panic in the store, an abort, its runtime shut down, before or after its
/// first poll): no guard or validity once it has stopped (issues #15, #39).
/// It is an argument, so the future owns it from the start.
async fn holder_task<S: Store>(
    driver: Driver<S>,
    key: String,
    over: SessionOver,
    mut release_rx: mpsc::Receiver<ReleaseReply>,
    status: watch::Sender<LeaseStatus>,
) {
    let shared = over.0.clone();
    let _over = over;
    let mut s = *shared.state.lock().unwrap();
    // The schedule starts at the lease start, the acquire write's send time,
    // not now: the acquire's answer (up to rpc_timeout later, or later still
    // if it was resolved by reads) must not push the first heartbeat past
    // the point the config rule allows for. A lease that is already old
    // heartbeats at once. Times are on the client's clock, in
    // milliseconds; `lock_core::first_heartbeat` and `next_heartbeat` decide
    // them (proved in Lean).
    let now = driver.now();
    let mut next_beat = match lock_core::lease_start(s) {
        Some(start) => lock_core::first_heartbeat(driver.core, start, now),
        None => now.saturating_add(driver.core.poll),
    };
    let mut reply: Option<ReleaseReply> = None;
    let mut closed = false;
    let result: Result<Command, Error> = 'session: loop {
        // In Holding: wait for the heartbeat timer or a release request.
        // `biased`: tokio's select! otherwise picks among ready branches at
        // random, from a per-process seed, so a simulation would not replay.
        // With both ready, the heartbeat goes first; the core then handles
        // the release while it is out.
        // Overdue: the slot passed while an earlier heartbeat was being
        // resolved.
        let overdue = driver.now() > next_beat;
        let mut ev = tokio::select! {
            biased;
            _ = rt::sleep_until(driver.clock.real_instant(next_beat)) => {
                // Heartbeats missed while an earlier one was being
                // resolved are not made up in a burst: an overdue one goes
                // out now, and the next a period from now (issue #21).
                // Otherwise the schedule keeps its slots.
                next_beat = lock_core::next_heartbeat(driver.core, next_beat, driver.now(), overdue);
                Event::Renew
            }
            req = release_rx.recv() => match req {
                Some(r) => {
                    reply = Some(r);
                    Event::Release
                }
                None => return, // the Lease is gone
            },
        };
        // The Lease is gone but this poll is still running (see
        // `Shared::dropped`): start no new heartbeat.
        if matches!(ev, Event::Renew) && shared.dropped.load(Ordering::SeqCst) {
            return;
        }
        // Step the core until it stops asking for I/O. A release request
        // that arrives while a heartbeat is out is handed to the core between
        // steps; the core then decides when to give up.
        loop {
            let (s2, cmd) = driver.step(s, ev);
            s = s2;
            shared.set(s);
            let perform = driver.perform(&key, cmd, lock_core::give_up_at(driver.core, s));
            tokio::pin!(perform);
            let next = loop {
                // `biased` as above: a finished request is handled first.
                tokio::select! {
                    biased;
                    r = &mut perform => break r,
                    req = release_rx.recv(), if reply.is_none() && !closed && heartbeat_out(s) => {
                        match req {
                            Some(r) => {
                                reply = Some(r);
                                let (s2, c2) = driver.step(s, Event::Release);
                                debug_assert_eq!(c2, Command::Nothing);
                                s = s2;
                                shared.set(s);
                            }
                            None => closed = true,
                        }
                    }
                }
            };
            match next {
                Err(e) => break 'session Err(e),
                Ok(Some(next)) => ev = next,
                Ok(None) => match cmd {
                    // Back in Holding with nothing to do.
                    Command::Nothing if reply.is_none() => break,
                    _ => break 'session Ok(cmd),
                },
            }
        }
    };
    let fail = |e: Error, reply: Option<ReleaseReply>| {
        // The session is over: no fence or validity once status says Failed.
        shared.set(State::Idle);
        let _ = status.send(LeaseStatus::Failed(e.to_string()));
        *shared.terminal.lock().unwrap() = Some(e.clone());
        if let Some(reply) = reply {
            let _ = reply.send(Err(e));
        }
    };
    match result {
        Ok(Command::Lost) => {
            let _ = status.send(LeaseStatus::Lost);
            if let Some(reply) = reply {
                let _ = reply.send(Ok(()));
            }
        }
        Ok(Command::Released) => {
            let _ = status.send(LeaseStatus::Released);
            if let Some(reply) = reply {
                let _ = reply.send(Ok(()));
            }
        }
        Ok(Command::Expired) => {
            shared.set(State::Idle);
            let _ = status.send(LeaseStatus::Expired);
        }
        Ok(Command::NotReleased) => fail(
            Error::NotReleased("a heartbeat was still unresolved when the lease ran out".into()),
            reply,
        ),
        // A release was asked for and the core wrote nothing: the record is
        // at the last version, so no release can be written (the core stays
        // in `Holding`, `release_held`). The session ends here, and the lock
        // expires on its own (issue #35).
        Ok(Command::Nothing) if reply.is_some() => fail(
            Error::NotReleased(
                "the record is at the last version, so no release can be written".into(),
            ),
            reply,
        ),
        Ok(other) => fail(
            Error::Internal(format!("the holder stopped on {other:?}")),
            reply,
        ),
        Err(e) => fail(e, reply),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dropping_a_claim_does_not_panic_on_a_poisoned_set() {
        let active: Active = Arc::default();
        active.lock().unwrap().insert("k".to_string());
        let a = active.clone();
        let _ = std::thread::spawn(move || {
            let _guard = a.lock().unwrap();
            panic!("poison the set");
        })
        .join();
        assert!(active.is_poisoned());
        let claim = Claim {
            active: active.clone(),
            key: "k".into(),
        };
        drop(claim);
        let set = active.lock().unwrap_or_else(|p| p.into_inner());
        assert!(!set.contains("k"), "the key was not freed");
    }

    #[test]
    fn the_raw_clock_follows_real_time() {
        let c = Clock::raw();
        std::thread::sleep(Duration::from_millis(20));
        let n = c.now();
        assert!((20..2_000).contains(&n), "{n}");
    }

    #[tokio::test(start_paused = true)]
    async fn only_the_tokio_clock_follows_paused_time() {
        let raw = Clock::raw();
        let tokio_clock = Clock {
            source: Source::Tokio(Instant::now()),
            rate_ppm: 0,
        };
        tokio::time::advance(Duration::from_secs(10)).await;
        assert_eq!(tokio_clock.now(), 10_000);
        assert!(raw.now() < 1_000, "{}", raw.now());
    }

    #[test]
    fn retry_delays_double_to_the_cap_then_wait_the_cap_when_the_bucket_is_empty() {
        let mut r = RetryBudget::default();
        let mut delays = vec![];
        for _ in 0..12 {
            r.note(false);
            delays.push(r.delay(50, 2_000));
        }
        // Ten tokens: doubling from 50 ms to the 2 s cap; then the cap.
        assert_eq!(
            delays,
            [50, 100, 200, 400, 800, 1_600, 2_000, 2_000, 2_000, 2_000, 2_000, 2_000]
        );
        // An answer resets the doubling, but one answer is a tenth of a
        // token: still the cap. Nine more make ten answers, one token (issue
        // #40: this test used to make eleven).
        r.note(true);
        r.note(false);
        assert_eq!(r.delay(50, 2_000), 2_000);
        for _ in 0..9 {
            r.note(true);
        }
        r.note(false);
        assert_eq!(r.delay(50, 2_000), 50);
        assert_eq!(r.delay(50, 2_000), 2_000);
    }

    /// Issue #40 (reproducer from the issue): ten answers after the bucket
    /// drains buy exactly one token.
    #[test]
    fn ten_answers_buy_one_token_after_the_bucket_drains() {
        let mut r = RetryBudget::default();
        for _ in 0..10 {
            r.note(false);
            r.delay(50, 2_000);
        }
        for _ in 0..10 {
            r.note(true);
        }
        r.note(false);
        assert_eq!(r.delay(50, 2_000), 50);
    }

    /// Issue #40: over many cycles of answers and failed reads, a retry
    /// is fast exactly when the bucket, counted exactly in tenths of a
    /// token, holds a whole token. No rounding is lost or gained.
    #[test]
    fn the_retry_bucket_counts_exactly_over_many_cycles() {
        let mut r = RetryBudget::default();
        let mut tenths: u64 = 100;
        for cycle in 0..5_000u64 {
            for _ in 0..(cycle * 7_919) % 23 {
                r.note(true);
                tenths = (tenths + 1).min(100);
            }
            for _ in 0..(cycle * 104_729) % 5 {
                r.note(false);
                let fast = r.delay(1, 1 << 40) < 1 << 40;
                assert_eq!(fast, tenths >= 10, "cycle {cycle}: {tenths} tenths");
                if fast {
                    tenths -= 10;
                }
            }
        }
    }

    #[test]
    fn the_retry_bucket_is_capped() {
        let mut r = RetryBudget::default();
        for _ in 0..1_000 {
            r.note(true);
        }
        let mut fast = 0;
        for _ in 0..20 {
            r.note(false);
            if r.delay(1, 1_000_000) < 1_000_000 {
                fast += 1;
            }
        }
        assert_eq!(fast, RetryBudget::CAPACITY);
    }

    #[tokio::test(start_paused = true)]
    async fn clients_default_to_the_raw_clock() {
        let a = LockClient::new(crate::MemStore::new(), Config::default()).unwrap();
        assert!(matches!(a.driver.clock.source, Source::Raw(_)));
        let b = a.with_tokio_clock().with_clock_rate_error(1_000);
        assert!(matches!(b.driver.clock.source, Source::Tokio(_)));
        assert_eq!(b.driver.clock.rate_ppm, 1_000);
    }
}
