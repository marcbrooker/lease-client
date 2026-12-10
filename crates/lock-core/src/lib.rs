//! Sans-IO decision core of the `distributed-lock-client` crate.
//!
//! **An implementation detail.** This crate is published only because
//! `distributed-lock-client` depends on it; it makes no stability promise of
//! its own, and is released in lockstep with that crate, which pins it
//! exactly. Depend on `distributed-lock-client` instead.
//!
//! See the [spec](https://github.com/marcbrooker/lease-client/blob/main/docs/spec.md)
//! (section 3) for the protocol, and
//! [`docs/refinement.md`](https://github.com/marcbrooker/lease-client/blob/main/docs/refinement.md)
//! for the proof that this code refines the Veil protocol model. Charon and
//! Aeneas translate this crate, unchanged, into the Lean the proofs are
//! about.
//!
//! It covers the whole client life cycle for one lock: acquisition (reading
//! the record, waiting out a live holder, the conditional write, resolving
//! `Conflict` and `Unknown` outcomes), heartbeats that renew the lease, and
//! release.
//!
//! The core does no I/O and reads no clock. The caller passes the current
//! monotonic time and a fresh random nonce with every event, executes the
//! returned command, and feeds the result back as the next event.
//!
//! Every time comparison is written in subtraction form (`now - t >= d` after
//! checking `now >= t`) so that no addition can overflow and the Lean model's
//! arithmetic is exact.

#![no_std]
#![forbid(unsafe_code)]

/// Milliseconds on the caller's monotonic clock.
pub type Millis = u64;
/// A random per-request nonce, stored in the record's `writer` field.
pub type Nonce = u64;

/// Timing configuration shared by every client of a lock (assumption A2).
#[derive(Clone, Copy)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct Config {
    /// The lease written into the record; a waiter waits this long.
    pub lease: Millis,
    /// How long after its lease start a holder treats the lease as valid:
    /// [`hold_window`]'s value, as [`config`] sets it.
    pub hold: Millis,
    /// How often a waiter re-reads the record while it waits (spec 3.1 step
    /// 3), so each heartbeat's new version restarts its timer promptly.
    pub poll: Millis,
}

/// The lock record as stored.
#[derive(Clone, Copy)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct Record {
    pub owner: u64,
    pub fence: u64,
    pub version: u64,
    pub released: bool,
    pub writer: Nonce,
}

/// A conditional write this client has sent and not yet resolved.
#[derive(Clone, Copy)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct Sent {
    pub nonce: Nonce,
    /// Local time at which the request was sent (spec P7).
    pub at: Millis,
}

/// What the client last saw of the record while waiting.
#[derive(Clone, Copy)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct Observation {
    /// `None` when the record was absent.
    pub version: Option<u64>,
    pub released: bool,
    /// Local time at which the read response arrived (spec P7).
    pub at: Millis,
}

#[derive(Clone, Copy)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum State {
    Idle,
    /// A read is outstanding. `prev` is the last observation, if any, so the
    /// wait timer survives a re-read that shows the same version.
    Reading {
        deadline: Millis,
        prev: Option<Observation>,
        pending: Option<Sent>,
    },
    /// The record is held by someone else; waiting for it to go stale.
    Waiting {
        deadline: Millis,
        obs: Observation,
        pending: Option<Sent>,
    },
    /// A conditional write is outstanding. `pending` is an earlier write of
    /// this attempt whose outcome was `Unknown`; it may still land.
    Writing {
        deadline: Millis,
        /// Fence (and version) the outstanding write would create.
        fence: u64,
        cur: Sent,
        pending: Option<Sent>,
    },
    /// After `Unknown`: a read is outstanding to learn the outcome.
    Resolving {
        deadline: Millis,
        fence: u64,
        cur: Sent,
        pending: Option<Sent>,
    },
    /// The lock is held at `version`. `pending` is an earlier heartbeat whose
    /// outcome was `Unknown` and that has not been seen to land.
    Holding {
        fence: u64,
        version: u64,
        lease_start: Millis,
        pending: Option<Sent>,
    },
    /// A heartbeat (`cur`) is outstanding. The lease start stays at the last
    /// confirmed write until the heartbeat is confirmed (spec 3.2).
    /// `release`: the caller asked to release meanwhile (spec 3.3).
    Renewing {
        fence: u64,
        version: u64,
        lease_start: Millis,
        cur: Sent,
        pending: Option<Sent>,
        release: bool,
    },
    /// A heartbeat's outcome was `Unknown`: a read is outstanding. Reads
    /// stop once the lease is no longer valid.
    RenewResolving {
        fence: u64,
        version: u64,
        lease_start: Millis,
        cur: Sent,
        pending: Option<Sent>,
        release: bool,
    },
    /// A release write is outstanding. The client already treats the lock as
    /// not held (spec 3.3).
    Releasing,
}

#[derive(Clone, Copy)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum Event {
    /// The caller asks to acquire the lock, giving up at `deadline`.
    Acquire {
        deadline: Millis,
    },
    /// A read returned the record (`None`: absent).
    ReadDone(Option<Record>),
    /// A read failed definitely or timed out.
    ReadFailed,
    CasOk,
    /// The condition failed; carries the record as it was (`None`: absent).
    CasConflict(Option<Record>),
    /// The write may or may not have been applied.
    CasUnknown,
    /// A timer the core asked for has fired.
    Wake,
    /// The holder's heartbeat timer fired: renew the lease.
    Renew,
    /// The caller releases the lock. While a heartbeat is outstanding the
    /// release waits for it, but only while the lease is valid.
    Release,
}

#[derive(Clone, Copy)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum Command {
    Nothing,
    Read,
    /// Write `new` if the record's version is `expect` (`None`: absent).
    Cas {
        expect: Option<u64>,
        new: Record,
    },
    SleepUntil(Millis),
    Acquired {
        fence: u64,
    },
    NotAcquired,
    /// The lock is no longer held: a heartbeat found another owner.
    Lost,
    /// The release was sent (its outcome does not matter).
    Released,
    /// A release was asked for while a heartbeat was unresolved, and the
    /// lease ran out before it resolved. Nothing was released; the lock
    /// expires on its own.
    NotReleased,
    /// A heartbeat was still unresolved when the lease ran out (the store
    /// was unreachable, say). The session is over.
    Expired,
}

/// True when the record names this client and was written by `s`.
fn written_by(me: u64, r: Record, s: Sent) -> bool {
    r.owner == me && !r.released && r.writer == s.nonce
}

/// If one of this attempt's writes produced `r`, the lease starts at that
/// write's send time (spec 3.4).
fn own_write(me: u64, r: Record, cur: Sent, pending: Option<Sent>) -> Option<Millis> {
    if written_by(me, r, cur) {
        return Some(cur.at);
    }
    match pending {
        Some(p) => {
            if written_by(me, r, p) {
                Some(p.at)
            } else {
                None
            }
        }
        None => None,
    }
}

/// If the pending write of this attempt produced `r`, its send time. While
/// reading or waiting there is no current write, so this is the only one
/// to check.
fn landed(me: u64, r: Record, pending: Option<Sent>) -> Option<Millis> {
    match pending {
        Some(p) => {
            if written_by(me, r, p) {
                Some(p.at)
            } else {
                None
            }
        }
        None => None,
    }
}

/// Version equality written out, so the Lean model needs no axiom for
/// `Option`'s `PartialEq`.
fn same_version(a: Option<u64>, b: Option<u64>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(x), Some(y)) => x == y,
        _ => false,
    }
}

fn observe(r: Option<Record>, prev: Option<Observation>, now: Millis) -> Observation {
    let (version, released) = match r {
        Some(record) => (Some(record.version), record.released),
        None => (None, true),
    };
    // Keep the old timer only if the version is unchanged (spec 3.1 step 3).
    let at = match prev {
        Some(p) => {
            if same_version(p.version, version) {
                p.at
            } else {
                now
            }
        }
        None => now,
    };
    Observation {
        version,
        released,
        at,
    }
}

/// The next version after `v`, or `None` at the end of the range.
fn next_version(v: Option<u64>) -> Option<u64> {
    match v {
        None => Some(1),
        Some(x) => {
            if x < u64::MAX {
                Some(x + 1)
            } else {
                None
            }
        }
    }
}

/// True once a waiter may write: the lock is free, or the version it saw has
/// been unchanged for at least `lease` (spec 3.1 step 3).
fn may_write(cfg: Config, obs: Observation, now: Millis) -> bool {
    obs.released || (now >= obs.at && now - obs.at >= cfg.lease)
}

/// When a waiter that may not write yet wakes up: after one poll interval to
/// re-read the record (spec 3.1 step 3), when the lease it is waiting out
/// ends, or at the deadline, whichever comes first. Without the poll, a
/// holder that heartbeats and then crashes would cost the waiter a second
/// lease: its write at the lease's end would expect the version it read
/// before the heartbeat, conflict, and restart the timer (spec P9).
fn wake_at(cfg: Config, obs: Observation, deadline: Millis, now: Millis) -> Millis {
    // obs.at <= now here unless the clock went backwards; either way the
    // wake-up time is clamped to the deadline.
    let lease_end = if obs.at <= deadline && deadline - obs.at >= cfg.lease {
        obs.at + cfg.lease
    } else {
        deadline
    };
    if now <= lease_end && lease_end - now > cfg.poll {
        now + cfg.poll
    } else {
        lease_end
    }
}

/// Waiting, at time `now`: write if allowed, otherwise sleep or give up.
fn decide(
    cfg: Config,
    me: u64,
    deadline: Millis,
    obs: Observation,
    pending: Option<Sent>,
    now: Millis,
    nonce: Nonce,
) -> (State, Command) {
    if now > deadline {
        return (State::Idle, Command::NotAcquired);
    }
    if may_write(cfg, obs, now) {
        match next_version(obs.version) {
            Some(v) => {
                let new = Record {
                    owner: me,
                    fence: v,
                    version: v,
                    released: false,
                    writer: nonce,
                };
                let cur = Sent { nonce, at: now };
                (
                    State::Writing {
                        deadline,
                        fence: v,
                        cur,
                        pending,
                    },
                    Command::Cas {
                        expect: obs.version,
                        new,
                    },
                )
            }
            None => (State::Idle, Command::NotAcquired),
        }
    } else {
        let wake = wake_at(cfg, obs, deadline, now);
        (
            State::Waiting {
                deadline,
                obs,
                pending,
            },
            Command::SleepUntil(wake),
        )
    }
}

fn hold(r: Record, at: Millis) -> (State, Command) {
    (
        State::Holding {
            fence: r.fence,
            version: r.version,
            lease_start: at,
            pending: None,
        },
        Command::Acquired { fence: r.fence },
    )
}

/// `v + 1`. `Renewing` is only entered below `u64::MAX`, so the saturating
/// case never happens; writing it out makes every step total.
fn bump(v: u64) -> u64 {
    if v < u64::MAX {
        v + 1
    } else {
        v
    }
}

/// A write by this session that keeps the lock: same owner and fence, next
/// version.
fn session_write(me: u64, fence: u64, version: u64, released: bool, nonce: Nonce) -> Record {
    Record {
        owner: me,
        fence,
        version,
        released,
        writer: nonce,
    }
}

/// Release from `Holding`: stop treating the lock as held, then write the
/// release (spec 3.3).
fn release_held(
    me: u64,
    fence: u64,
    version: u64,
    lease_start: Millis,
    pending: Option<Sent>,
    nonce: Nonce,
) -> (State, Command) {
    if version < u64::MAX {
        (
            State::Releasing,
            Command::Cas {
                expect: Some(version),
                new: session_write(me, fence, version + 1, true, nonce),
            },
        )
    } else {
        (
            State::Holding {
                fence,
                version,
                lease_start,
                pending,
            },
            Command::Nothing,
        )
    }
}

/// A heartbeat resolved and the lock is still held. If a release was asked
/// for meanwhile, send it now.
fn held(
    me: u64,
    fence: u64,
    version: u64,
    lease_start: Millis,
    pending: Option<Sent>,
    release: bool,
    nonce: Nonce,
) -> (State, Command) {
    if release {
        release_held(me, fence, version, lease_start, pending, nonce)
    } else {
        (
            State::Holding {
                fence,
                version,
                lease_start,
                pending,
            },
            Command::Nothing,
        )
    }
}

/// The lease ran out while a heartbeat was unresolved: end the session
/// without writing. With a release pending, that release is not sent.
fn abandon(release: bool) -> (State, Command) {
    if release {
        (State::Idle, Command::NotReleased)
    } else {
        (State::Idle, Command::Expired)
    }
}

/// The holder's transitions: heartbeats and release (spec 3.2, 3.3, 3.4).
fn step_holder(
    cfg: Config,
    me: u64,
    s: State,
    ev: Event,
    now: Millis,
    nonce: Nonce,
) -> (State, Command) {
    match s {
        State::Holding {
            fence,
            version,
            lease_start,
            pending,
        } => match ev {
            Event::Renew => {
                if version < u64::MAX {
                    let cur = Sent { nonce, at: now };
                    (
                        State::Renewing {
                            fence,
                            version,
                            lease_start,
                            cur,
                            pending,
                            release: false,
                        },
                        Command::Cas {
                            expect: Some(version),
                            new: session_write(me, fence, version + 1, false, nonce),
                        },
                    )
                } else {
                    (s, Command::Nothing)
                }
            }
            Event::Release => release_held(me, fence, version, lease_start, pending, nonce),
            _ => (s, Command::Nothing),
        },
        State::Renewing {
            fence,
            version,
            lease_start,
            cur,
            pending,
            release,
        } => match ev {
            Event::CasOk => held(me, fence, bump(version), cur.at, pending, release, nonce),
            Event::CasConflict(r) => match r {
                Some(record) => {
                    if record.fence == fence {
                        match own_write(me, record, cur, pending) {
                            // Our own heartbeat (or a pending one) landed.
                            Some(at) => held(me, fence, record.version, at, None, release, nonce),
                            None => {
                                if record.owner == me && !record.released {
                                    // A write of this session we no longer
                                    // track landed (an earlier heartbeat
                                    // whose pending slot a later one took).
                                    // It was sent after the write that
                                    // produced `version`, so the old lease
                                    // start is still conservative, as in
                                    // RenewResolving below.
                                    held(
                                        me,
                                        fence,
                                        record.version,
                                        lease_start,
                                        pending,
                                        release,
                                        nonce,
                                    )
                                } else {
                                    (State::Idle, Command::Lost)
                                }
                            }
                        }
                    } else {
                        (State::Idle, Command::Lost)
                    }
                }
                None => (State::Idle, Command::Lost),
            },
            Event::CasUnknown => {
                if !is_valid(cfg, s, now) {
                    // Resolving the heartbeat could take forever, and the
                    // lease has run out: end the session.
                    abandon(release)
                } else {
                    (
                        State::RenewResolving {
                            fence,
                            version,
                            lease_start,
                            cur,
                            pending,
                            release,
                        },
                        Command::Read,
                    )
                }
            }
            // Remember the release; the heartbeat is still outstanding.
            Event::Release => (
                State::Renewing {
                    fence,
                    version,
                    lease_start,
                    cur,
                    pending,
                    release: true,
                },
                Command::Nothing,
            ),
            _ => (s, Command::Nothing),
        },
        State::RenewResolving {
            fence,
            version,
            lease_start,
            cur,
            pending,
            release,
        } => match ev {
            Event::ReadDone(r) => match r {
                Some(record) => {
                    if record.owner == me && record.fence == fence && !record.released {
                        if record.version == version {
                            // Not landed yet; it may land later.
                            held(me, fence, version, lease_start, Some(cur), release, nonce)
                        } else {
                            match own_write(me, record, cur, pending) {
                                Some(at) => {
                                    held(me, fence, record.version, at, None, release, nonce)
                                }
                                // A write of this session that we no longer
                                // track landed. It was sent after the write
                                // that produced `version`, so the old lease
                                // start is still conservative.
                                None => held(
                                    me,
                                    fence,
                                    record.version,
                                    lease_start,
                                    pending,
                                    release,
                                    nonce,
                                ),
                            }
                        }
                    } else {
                        (State::Idle, Command::Lost)
                    }
                }
                None => (State::Idle, Command::Lost),
            },
            Event::ReadFailed => {
                if !is_valid(cfg, s, now) {
                    // As for `CasUnknown` above: give up once the lease has
                    // run out rather than read forever.
                    abandon(release)
                } else {
                    (s, Command::Read)
                }
            }
            Event::Release => (
                State::RenewResolving {
                    fence,
                    version,
                    lease_start,
                    cur,
                    pending,
                    release: true,
                },
                Command::Nothing,
            ),
            _ => (s, Command::Nothing),
        },
        State::Releasing => match ev {
            Event::CasOk => (State::Idle, Command::Released),
            Event::CasConflict(_) => (State::Idle, Command::Released),
            Event::CasUnknown => (State::Idle, Command::Released),
            _ => (s, Command::Nothing),
        },
        _ => (s, Command::Nothing),
    }
}

/// Issue a read if the deadline allows, otherwise give up.
fn read(
    deadline: Millis,
    prev: Option<Observation>,
    pending: Option<Sent>,
    now: Millis,
) -> (State, Command) {
    if now > deadline {
        (State::Idle, Command::NotAcquired)
    } else {
        (
            State::Reading {
                deadline,
                prev,
                pending,
            },
            Command::Read,
        )
    }
}

/// One transition. `now` is the current local time and `nonce` a fresh
/// random value, used only if this step sends a write.
pub fn step(
    cfg: Config,
    me: u64,
    s: State,
    ev: Event,
    now: Millis,
    nonce: Nonce,
) -> (State, Command) {
    match s {
        State::Idle => match ev {
            Event::Acquire { deadline } => read(deadline, None, None, now),
            _ => (s, Command::Nothing),
        },
        State::Reading {
            deadline,
            prev,
            pending,
        } => match ev {
            Event::ReadDone(r) => match r {
                Some(record) => match landed(me, record, pending) {
                    // A poll shows this attempt's pending write, landed late
                    // (spec 3.4): the lock is ours from its send time.
                    Some(at) => hold(record, at),
                    None => {
                        let obs = observe(r, prev, now);
                        decide(cfg, me, deadline, obs, pending, now, nonce)
                    }
                },
                None => {
                    let obs = observe(r, prev, now);
                    decide(cfg, me, deadline, obs, pending, now, nonce)
                }
            },
            Event::ReadFailed => read(deadline, prev, pending, now),
            _ => (s, Command::Nothing),
        },
        State::Waiting {
            deadline,
            obs,
            pending,
        } => match ev {
            Event::Wake => {
                if may_write(cfg, obs, now) || now > deadline {
                    decide(cfg, me, deadline, obs, pending, now, nonce)
                } else {
                    // Poll: a changed version restarts the timer.
                    read(deadline, Some(obs), pending, now)
                }
            }
            _ => (s, Command::Nothing),
        },
        State::Writing {
            deadline,
            fence,
            cur,
            pending,
        } => match ev {
            Event::CasOk => (
                State::Holding {
                    fence,
                    version: fence,
                    lease_start: cur.at,
                    pending: None,
                },
                Command::Acquired { fence },
            ),
            Event::CasConflict(r) => match r {
                Some(record) => match own_write(me, record, cur, pending) {
                    Some(at) => hold(record, at),
                    None => {
                        let obs = observe(r, None, now);
                        decide(cfg, me, deadline, obs, pending, now, nonce)
                    }
                },
                None => {
                    let obs = observe(None, None, now);
                    decide(cfg, me, deadline, obs, pending, now, nonce)
                }
            },
            Event::CasUnknown => {
                if now > deadline {
                    (State::Idle, Command::NotAcquired)
                } else {
                    (
                        State::Resolving {
                            deadline,
                            fence,
                            cur,
                            pending,
                        },
                        Command::Read,
                    )
                }
            }
            _ => (s, Command::Nothing),
        },
        State::Resolving {
            deadline,
            cur,
            pending,
            ..
        } => match ev {
            Event::ReadDone(r) => match r {
                Some(record) => match own_write(me, record, cur, pending) {
                    Some(at) => hold(record, at),
                    None => {
                        // Not (yet) ours. `cur` may still land; keep it as
                        // the pending write so a later conflict recognises it.
                        let obs = observe(r, None, now);
                        decide(cfg, me, deadline, obs, Some(cur), now, nonce)
                    }
                },
                None => {
                    let obs = observe(None, None, now);
                    decide(cfg, me, deadline, obs, Some(cur), now, nonce)
                }
            },
            Event::ReadFailed => {
                if now > deadline {
                    (State::Idle, Command::NotAcquired)
                } else {
                    (s, Command::Read)
                }
            }
            _ => (s, Command::Nothing),
        },
        State::Holding { .. } => step_holder(cfg, me, s, ev, now, nonce),
        State::Renewing { .. } => step_holder(cfg, me, s, ev, now, nonce),
        State::RenewResolving { .. } => step_holder(cfg, me, s, ev, now, nonce),
        State::Releasing => step_holder(cfg, me, s, ev, now, nonce),
    }
}

/// The holder's validity window, in milliseconds: the largest `h` with
///
/// ```text
/// (h + 1) / (1 - ρ) + δ  <=  (L - 1) / (1 + ρ)
/// ```
///
/// for lease `L` and pause bound `δ` in whole milliseconds and clock rate
/// error `ρ = ppm / 10^6` (spec 3.2). The left side bounds, in real time, how
/// long after a write is sent its holder may still act: its clock counts
/// whole milliseconds, so `is_valid` holds until `h + 1` local milliseconds
/// after the send, on a clock that may run slow by `ρ`, and an action checked
/// then may take effect up to `δ` later. The right side bounds how soon after
/// that write lands a waiter may take over: it waits `L` on its own clock,
/// which may run fast, from a reading up to 1 ms late. `None` if no `h` fits.
pub fn hold_window(lease: Millis, pause: Millis, ppm: u32) -> Option<Millis> {
    let m: u128 = 1_000_000;
    let r = ppm as u128;
    if r >= m || lease == 0 {
        return None;
    }
    // Both sides multiplied by (1 - ρ)(1 + ρ) 10^12:
    // (h + 1)(M + r)M + δ(M - r)(M + r) <= (L - 1)(M - r)M.
    let budget = (lease as u128 - 1) * (m - r) * m;
    let pause_cost = pause as u128 * (m - r) * (m + r);
    if budget < pause_cost {
        return None;
    }
    let n = (budget - pause_cost) / ((m + r) * m);
    if n == 0 || n - 1 > u64::MAX as u128 {
        return None;
    }
    Some((n - 1) as u64)
}

/// The core's configuration from the driver's settings, all in whole
/// milliseconds: lease `lease`, pause bound `pause`, clock rate error `ppm`
/// and heartbeat period `heartbeat`. The hold window is [`hold_window`]'s. A
/// waiter re-reads once per heartbeat period, at least 1 ms, the rate at which
/// a live holder changes the version (spec 3.1 step 3, P9). `None` if
/// [`hold_window`] is. Proved in Lean (`config_spec`).
// A match, not `Option::map` with a closure, keeps the Aeneas model plain.
#[allow(clippy::manual_map)]
pub fn config(lease: Millis, pause: Millis, ppm: u32, heartbeat: Millis) -> Option<Config> {
    match hold_window(lease, pause, ppm) {
        None => None,
        Some(hold) => Some(Config {
            lease,
            hold,
            poll: if heartbeat == 0 { 1 } else { heartbeat },
        }),
    }
}

/// The longest `std::time::Duration`, in nanoseconds.
const MAX_DURATION_NS: u128 = u64::MAX as u128 * 1_000_000_000 + 999_999_999;

/// Whether heartbeats keep a lease valid without a gap (spec 3.2). A renewed
/// lease is dated from its heartbeat's send, so the heartbeat's answer must
/// arrive before the hold window it extends runs out. Consecutive sends are up
/// to `max(heartbeat, rpc_timeout)` apart, and the answer takes up to
/// `rpc_timeout` more, both measured by timers that may run slow by the clock
/// rate error `ρ = ppm / 10^6`. So the rule is
/// `(max(heartbeat, rpc_timeout) + rpc_timeout) / (1 - ρ) < hold`.
/// `heartbeat` and `rpc_timeout` are in nanoseconds, at most a `Duration`'s
/// range, and `hold` in milliseconds. Proved in Lean (`heartbeat_fits_spec`).
// The rounded-up division is written out: `u128::div_ceil` has no Aeneas model.
#[allow(clippy::manual_div_ceil)]
pub fn heartbeat_fits(heartbeat: u128, rpc_timeout: u128, ppm: u32, hold: Millis) -> bool {
    let m: u128 = 1_000_000;
    let r = ppm as u128;
    if r >= m || heartbeat > MAX_DURATION_NS || rpc_timeout > MAX_DURATION_NS {
        return false;
    }
    let spacing = if heartbeat > rpc_timeout {
        heartbeat
    } else {
        rpc_timeout
    };
    let timers = spacing + rpc_timeout;
    let raw = (timers * m + (m - r) - 1) / (m - r);
    raw < hold as u128 * m
}

/// Whether a conditional write that expected version `expect` (`None`: no
/// record) would apply to `current`, the record read after it (`None`:
/// absent). A store adapter whose write certainly did not apply may report
/// `Conflict` only when this is false: `Conflict` promises the condition
/// failed, which the core relies on. Proved in Lean
/// (`condition_holds_spec`).
pub fn condition_holds(expect: Option<u64>, current: Option<Record>) -> bool {
    match (expect, current) {
        (None, None) => true,
        (Some(v), Some(r)) => r.version == v,
        _ => false,
    }
}

/// What one attempt of a store call showed about the call's write.
#[derive(Clone, Copy)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum Attempt {
    /// This attempt applied the write.
    Applied,
    /// This attempt certainly did not apply the write.
    NotApplied,
    /// This attempt may or may not have applied the write.
    Unknown,
}

/// What a store call may report about its write, from the number of
/// attempts it made (an SDK's retries included) and what the last one
/// showed (spec 1.4). An attempt is retried only after an error, and an
/// error can come after the write took effect, so "not applied" holds only
/// for a call that made a single attempt; after a retry it is `Unknown`.
/// Proved in Lean (`settle_spec`, `settle_sound`).
pub fn settle(attempts: u32, last: Attempt) -> Attempt {
    match last {
        Attempt::Applied => Attempt::Applied,
        Attempt::NotApplied => {
            if attempts == 1 {
                Attempt::NotApplied
            } else {
                Attempt::Unknown
            }
        }
        Attempt::Unknown => Attempt::Unknown,
    }
}

/// What a store's conditional write answered, as its adapter classifies it.
#[derive(Clone, Copy)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum WriteAnswer {
    /// The write was applied.
    Applied,
    /// The store said the write did not apply: its condition failed, or an
    /// error. `certain` is false when the error can come after the write
    /// took effect (a DSQL error on an autocommit statement other than an
    /// OCC abort).
    NotApplied { certain: bool },
    /// No answer, or one that says nothing about the write.
    Unknown,
    /// The write certainly did not apply, and retrying will not help.
    Fatal,
}

/// What reading the record back gave, after a write that did not apply.
#[derive(Clone, Copy)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum ReadBack {
    /// The record (`None`: absent).
    Record(Option<Record>),
    /// The read failed; a retry may succeed.
    Transient,
    /// The read failed; a retry will not help.
    Fatal,
}

/// What a `cas` reports (spec 1.3, 1.4). A `Conflict` carries the record
/// the adapter passed in `ReadBack::Record`.
#[derive(Clone, Copy)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum CasVerdict {
    Ok,
    Conflict,
    Unknown,
    Fatal,
}

/// The outcome of a conditional write that expected version `expect`, from
/// what the write answered and, if it did not apply, what reading the
/// record back gave (`read` is not consulted otherwise). `Conflict` only if
/// the condition fails against the record read; `Fatal` only if the write
/// certainly did not apply; `Ok` only if it applied. Proved in Lean
/// (`cas_outcome_spec`, `cas_outcome_sound`).
pub fn cas_outcome(expect: Option<u64>, write: WriteAnswer, read: ReadBack) -> CasVerdict {
    match write {
        WriteAnswer::Applied => CasVerdict::Ok,
        WriteAnswer::Unknown => CasVerdict::Unknown,
        WriteAnswer::Fatal => CasVerdict::Fatal,
        WriteAnswer::NotApplied { certain } => match read {
            ReadBack::Record(cur) => {
                if condition_holds(expect, cur) {
                    // The store says it did not apply, yet the condition
                    // holds: the answer cannot be trusted.
                    CasVerdict::Unknown
                } else {
                    CasVerdict::Conflict
                }
            }
            ReadBack::Transient => CasVerdict::Unknown,
            ReadBack::Fatal => {
                if certain {
                    CasVerdict::Fatal
                } else {
                    CasVerdict::Unknown
                }
            }
        },
    }
}

/// True while the holder may act on its lease (spec 3.2).
pub fn is_valid(cfg: Config, s: State, now: Millis) -> bool {
    match lease_start(s) {
        Some(start) => now >= start && now - start <= cfg.hold,
        None => false,
    }
}

/// The lease start of a holder, while a heartbeat is outstanding too.
pub fn lease_start(s: State) -> Option<Millis> {
    match s {
        State::Holding { lease_start, .. } => Some(lease_start),
        State::Renewing { lease_start, .. } => Some(lease_start),
        State::RenewResolving { lease_start, .. } => Some(lease_start),
        _ => None,
    }
}

/// The fencing token of the session this client holds, if any. A fenced
/// write must check in the store that the lock record still names this
/// client with this fence and is not released (spec 3.5); that check does
/// not depend on the lease being valid.
pub fn fence(s: State) -> Option<u64> {
    match s {
        State::Holding { fence, .. } => Some(fence),
        State::Renewing { fence, .. } => Some(fence),
        State::RenewResolving { fence, .. } => Some(fence),
        _ => None,
    }
}

// ---------------------------------------------------------------- timing
//
// When the driver acts: how long a failed read waits before it is retried,
// when the driver stops waiting for a step that has a deadline, and when the
// next heartbeat goes out. The driver keeps the clocks; these decide the
// times, and are proved in Lean (`Proofs.lean`, "Timing").

/// `a + b`, or `u64::MAX` if that overflows.
fn add_sat(a: Millis, b: Millis) -> Millis {
    if a <= u64::MAX - b {
        a + b
    } else {
        u64::MAX
    }
}

/// `a - b`, or 0 if `b > a`. Written out, not `saturating_sub`, so the
/// Lean model needs no axiom for it.
#[allow(clippy::implicit_saturating_sub)]
fn sub_sat(a: Millis, b: Millis) -> Millis {
    if a >= b {
        a - b
    } else {
        0
    }
}

/// The last local time at which the core in state `s` will still issue a
/// request: an acquisition's deadline, or the end of the lease while a
/// heartbeat is unresolved. `None` for a state with no such limit. The core
/// enforces the limit itself; the driver uses it so that no wait runs past
/// it. Proved in Lean (`give_up_at_spec`): for a holder, the lease is valid
/// at no time after it.
pub fn give_up_at(cfg: Config, s: State) -> Option<Millis> {
    match s {
        State::Reading { deadline, .. }
        | State::Waiting { deadline, .. }
        | State::Writing { deadline, .. }
        | State::Resolving { deadline, .. } => Some(deadline),
        State::Renewing { lease_start, .. } | State::RenewResolving { lease_start, .. } => {
            Some(add_sat(lease_start, cfg.hold))
        }
        _ => None,
    }
}

// ---------------------------------------------------------------- retry budget
//
// How the driver paces the reads it retries (README, "Load on the store").
// The driver keeps one `Budget` per `LockClient` and passes it in; these
// decide how it changes, and are proved in Lean (`Proofs.lean`, "Retry
// budget"). It was the driver's, in an `f64`, where ten answers after the
// bucket drained came to 0.9999999999999999 of a token (issue #40).

/// The retry budget: a token bucket of 10 tokens, counted exactly, in
/// tenths of a token, and the number of consecutive failed requests.
#[derive(Clone, Copy)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct Budget {
    /// Tenths of a token: at most 100, a full bucket of 10 tokens. A retry
    /// costs 10, a whole token; each answered request refills 1.
    pub tenths: u32,
    /// Consecutive failed requests (reads that failed, writes whose outcome
    /// was `Unknown`), reset by any answer.
    pub streak: u32,
}

/// A full bucket and no failures. Proved in Lean (`budget_full_spec`).
pub fn budget_full() -> Budget {
    Budget {
        tenths: 100,
        streak: 0,
    }
}

/// Records one store request: an answer (`ok`) refills a tenth of a token,
/// up to a full bucket, and ends the streak; a failure lengthens the
/// streak. Proved in Lean (`budget_note_spec`).
pub fn budget_note(b: Budget, ok: bool) -> Budget {
    if ok {
        let tenths = if b.tenths < 100 { b.tenths + 1 } else { 100 };
        Budget { tenths, streak: 0 }
    } else {
        let streak = if b.streak < u32::MAX {
            b.streak + 1
        } else {
            u32::MAX
        };
        Budget {
            tenths: b.tenths,
            streak,
        }
    }
}

/// Whether a whole token is left for a retry. Proved in Lean
/// (`has_token_spec`).
pub fn has_token(b: Budget) -> bool {
    b.tenths >= 10
}

/// Spends a token for a retry, if there is one. Proved in Lean
/// (`budget_spend_spec`).
pub fn budget_spend(b: Budget) -> Budget {
    if b.tenths >= 10 {
        Budget {
            tenths: b.tenths - 10,
            streak: b.streak,
        }
    } else {
        b
    }
}

/// `base` doubled for each earlier failure in the streak (at most 32
/// doublings), or `u64::MAX` if that overflows. `retry_delay` caps it.
/// Proved in Lean (`doubled_spec`).
pub fn doubled(b: Budget, base: Millis) -> Millis {
    let d = if b.streak == 0 {
        0
    } else if b.streak > 33 {
        32
    } else {
        b.streak - 1
    };
    let f: u64 = 1 << d;
    if base > u64::MAX / f {
        u64::MAX
    } else {
        base * f
    }
}

/// The delay before a failed read is retried, from the doubled backoff the
/// budget gives (`doubled`): never more than the heartbeat period
/// (`cfg.poll`), and the full period when the budget has no token left.
/// Proved in Lean (`retry_delay_spec`).
pub fn retry_delay(cfg: Config, doubled: Millis, has_token: bool) -> Millis {
    if !has_token || doubled > cfg.poll {
        cfg.poll
    } else {
        doubled
    }
}

/// When the driver acts on a failed read, which it would retry `delay` after
/// `now`.
#[derive(Clone, Copy)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum Retry {
    /// Retry the read at this time.
    At(Millis),
    /// Retry nothing: wake at this time, past the deadline, so the core gives
    /// up then.
    GiveUp(Millis),
}

/// When a failed read is retried, given the step's deadline (`give_up_at`)
/// and the time a read may take to be answered (`rpc`). Never past the
/// deadline, and never later than `delay` asks. If the delay would end after
/// the last moment a read can still be answered before the deadline
/// (`deadline - rpc`), the retry goes out at that moment instead, so a store
/// that came back in time is still seen. If that moment has passed too, the
/// retry goes out as due if that is by the deadline; otherwise nothing is
/// retried. Proved in Lean (`retry_at_spec`).
pub fn retry_at(now: Millis, delay: Millis, deadline: Option<Millis>, rpc: Millis) -> Retry {
    let at = add_sat(now, delay);
    match deadline {
        None => Retry::At(at),
        Some(d) => {
            if now > d {
                Retry::GiveUp(now)
            } else {
                let last = sub_sat(d, rpc);
                if at <= last {
                    Retry::At(at)
                } else if now < last {
                    Retry::At(last)
                } else if at <= d {
                    Retry::At(at)
                } else {
                    Retry::GiveUp(add_sat(d, 1))
                }
            }
        }
    }
}

/// When the first heartbeat of a lease that started at `lease_start` goes
/// out: a period after the lease start, or now if that has passed. Proved in
/// Lean (`first_heartbeat_spec`).
pub fn first_heartbeat(cfg: Config, lease_start: Millis, now: Millis) -> Millis {
    let due = add_sat(lease_start, cfg.poll);
    if due > now {
        due
    } else {
        now
    }
}

/// When the heartbeat after one sent at `now` goes out, the one sent having
/// been due at `slot`. If it was overdue (its slot passed while an earlier
/// heartbeat was being resolved), the next goes a period after it was sent:
/// missed heartbeats are not made up in a burst. Otherwise the schedule keeps
/// its slots, unless the next slot has passed too. Proved in Lean
/// (`next_heartbeat_spec`).
pub fn next_heartbeat(cfg: Config, slot: Millis, now: Millis, overdue: bool) -> Millis {
    let next = add_sat(slot, cfg.poll);
    if overdue || next <= now {
        add_sat(now, cfg.poll)
    } else {
        next
    }
}
