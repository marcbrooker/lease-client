//! Deterministic network simulation of lock-client with turmoil.
//!
//! One `store` host serves a linearizable in-memory store over simulated TCP.
//! Several client hosts run real [`lock_client::LockClient`]s against it,
//! through the real driver and the verified core, while the harness injects
//! message latency, link failures, partitions and client crashes (host
//! bounces). A timed-out request whose reply was lost is an `Unknown` write
//! that may have landed, exactly the ambiguity the protocol is built for.
//! The store also holds some writes back past the client's timeout and
//! applies them later, after the client has moved on.
//!
//! An oracle checks, over every run:
//!
//! - **P2** at the store: the fence of the stored record never decreases,
//!   and every acquisition gets a fence above all earlier ones.
//! - **P3** at the store: fenced writes to the protected resource are applied
//!   in non-decreasing fence order, and only for the session the lock record
//!   names.
//! - **P1** at the clients, by validity interval: every lease reports, on
//!   each state change, the real (simulated) time until which its
//!   `is_valid` is true. Each session's validity intervals, extended by the
//!   pause bound δ (an action checked at the last valid instant may take
//!   effect up to δ later, A3) unless the client released first, must not
//!   overlap any other session's.
//! - **P1** by sampled acts, as a behavioural check: a client "acts" only
//!   right after its own `is_valid` check, every 20 ms while it holds the
//!   lock. Acts of an older session must never happen after acts of a newer
//!   one. This is the oracle that sees a pause longer than δ (A3), which
//!   does not change validity intervals.
//!
//! P1 depends on assumptions A1 (bounded clock rate error) and A3 (bounded
//! pause between check and act). Two scenarios break them on purpose and must
//! produce P1 violations while P2 and P3 still hold: that shows the oracle
//! can see a violation, and that fencing does not depend on timing.

use std::cell::RefCell;
use std::rc::Rc;
use std::sync::{Arc, Mutex};
use std::time::Duration;

use lock_client::{
    CasOutcome, Config, LockClient, MemStore, Record, Store, StoreError, StoredRecord, Validity,
};

pub mod monitor;
pub mod trace;

use rand::rngs::SmallRng;
use rand::{Rng, SeedableRng};
use tokio::io::{AsyncBufReadExt, AsyncWriteExt, BufReader};
pub use trace::TraceEvent;
use turmoil::net::{TcpListener, TcpStream};

pub const KEY: &str = "the-lock";
const PORT: u16 = 7000;

/// What a run is allowed to do to the clients.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scenario {
    /// Faults only: latency, link failures, partitions, crashes. Clock rates
    /// within the configured bound (often at it), pauses only up to the
    /// bound. P1, P2, P3 must hold.
    Nominal,
    /// As `Nominal`, plus clients that sometimes stall between their
    /// validity check and their act for longer than a lease (breaks A3).
    LongPauses,
    /// As `Nominal`, but one client's clock runs 90% fast, far beyond the
    /// configured bound (breaks A1).
    FastClock,
    /// Holders crash or abandon the lock, and nothing else goes wrong: no
    /// partitions, link failures or late writes, and waiters keep trying
    /// with a long deadline. Spec P9 must hold: someone acquires within
    /// `lease * (1+ρ)/(1-ρ) + poll_interval + 2 * rpc_timeout` of each holder
    /// crash.
    Crashes,
}

/// The timing a run uses: every client's `Config` (they share the lease,
/// A2, and differ in heartbeat period), and the network's latency bound.
#[derive(Clone, Debug)]
pub struct Timing {
    pub clients: Vec<Config>,
    pub max_latency: Duration,
}

impl Timing {
    fn base(&self) -> Config {
        self.clients[0]
    }

    /// The bound δ every client's hold window allows for.
    fn delta(&self) -> Duration {
        self.base().max_pause
    }
}

/// The timing of seed `seed` in `scenario`. The long-pause and fast-clock
/// scenarios, whose faults are sized for it, use `config()`; so does every
/// fourth seed of the others. The rest draw a random configuration within
/// the limits `Config` accepts: lease 0.3-3 s, clock bound 0-5%, pause bound
/// up to a fifth of the lease, request timeout 20-200 ms. One client then
/// heartbeats (and so polls, as a waiter) up to fifty times as often as the
/// others, and half of these runs have at most 2 ms of network latency, so a
/// waiter's first sight of a holder's last heartbeat can come almost at once.
pub fn timing(seed: u64, scenario: Scenario, clients: u64) -> Timing {
    let fixed =
        matches!(scenario, Scenario::LongPauses | Scenario::FastClock) || seed.is_multiple_of(4);
    if fixed {
        return Timing {
            clients: vec![config(); clients as usize],
            max_latency: Duration::from_millis(30),
        };
    }
    let mut rng = SmallRng::seed_from_u64(seed ^ 0x7131_96C0_4F16);
    let ms = Duration::from_millis;
    loop {
        let max_latency = if rng.random_bool(0.5) { 2 } else { 30 };
        // P9 assumes the store answers within rpc_timeout, so the crash
        // scenario keeps the timeout above a round trip. Elsewhere a shorter
        // timeout is one more source of Unknown writes.
        let min_rpc = if scenario == Scenario::Crashes {
            2 * max_latency + 10
        } else {
            20
        };
        let lease = rng.random_range(300..=3_000u64);
        let c = Config {
            lease: ms(lease),
            max_clock_rate_error_ppm: [0, 1_000, 10_000, 50_000][rng.random_range(0..4)],
            max_pause: ms(rng.random_range(0..=lease / 5)),
            heartbeat_period: ms(1),
            rpc_timeout: ms(rng.random_range(min_rpc..=200)),
            retry_backoff: ms(rng.random_range(5..=50)),
        };
        let Ok(hold) = c.hold() else { continue };
        let hold = hold.as_millis() as u64;
        if hold < 40 {
            continue;
        }
        let beat = ms(rng.random_range(hold / 8..=hold / 2));
        let fast = ms((hold / 50).max(5));
        let mut cs = vec![
            Config {
                heartbeat_period: beat,
                ..c
            };
            clients as usize
        ];
        let quick = rng.random_range(0..clients as usize);
        cs[quick].heartbeat_period = fast;
        if cs
            .iter()
            .any(|c| LockClient::new(MemStore::new(), *c).is_err())
        {
            continue;
        }
        return Timing {
            clients: cs,
            max_latency: ms(max_latency),
        };
    }
}

pub fn config() -> Config {
    Config {
        lease: Duration::from_millis(1_000),
        max_clock_rate_error_ppm: 10_000,
        max_pause: Duration::from_millis(100),
        heartbeat_period: Duration::from_millis(200),
        rpc_timeout: Duration::from_millis(100),
        retry_backoff: Duration::from_millis(20),
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Act {
    pub owner: u64,
    pub fence: u64,
    pub at: Duration,
}

/// A span of real (simulated) time during which a session's lease was
/// valid: `from` inclusive, `until` exclusive.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Interval {
    pub owner: u64,
    pub fence: u64,
    pub from: Duration,
    pub until: Duration,
    /// Until when an action checked during the interval can still take
    /// effect: `until + δ` (A3), cut short when the client releases, since
    /// it releases only once it has stopped acting.
    pub effects_until: Duration,
}

#[derive(Default, Debug)]
pub struct Report {
    pub acquisitions: u64,
    /// Acquisitions of a record that was not released (takeovers), by owner.
    pub takeovers: std::collections::BTreeMap<u64, u64>,
    pub acts: Vec<Act>,
    /// Every interval during which some session's lease was valid.
    pub validity: Vec<Interval>,
    /// How often each core transition ran, by `transition_name`.
    pub transitions: std::collections::BTreeMap<String, u64>,
    pub fenced_applied: u64,
    pub fenced_rejected: u64,
    pub writes_applied: u64,
    /// Conditional writes the store held back past the client's timeout and
    /// then applied, or rejected because the record had moved on.
    pub late_writes_applied: u64,
    pub late_writes_rejected: u64,
    /// The same for fenced writes.
    pub late_fenced_applied: u64,
    pub late_fenced_rejected: u64,
    /// Conditional writes the client reported as `Unknown`. This includes
    /// requests that never reached the store, so it does not show that an
    /// ambiguous write was exercised; see `applied_unacknowledged`.
    pub unknown_writes: u64,
    /// Writes the store applied whose `OK` the client never received, keyed
    /// by writer nonce: the ambiguity the protocol is built for (P5-P7).
    pub applied_unacknowledged: u64,
    /// Acquisitions whose winning write was applied but never acknowledged,
    /// that the client still completed: it recognised its own write by the
    /// writer nonce in a later read or conflict response (spec 3.4).
    pub acquired_by_writer_nonce: u64,
    /// P9: holder crashes (or abandonments) not followed by an acquisition
    /// within the bound, as (crash time, time to the next acquisition).
    pub p9_violations: Vec<(Duration, Option<Duration>)>,
    /// Holder crashes P9 was checked on.
    pub p9_checked: u64,
    pub p2_violations: Vec<String>,
    /// Liveness, from each client's steps on its own clock (spec P9, "With
    /// faults"; `Liveness::check`): a failed read retried later than its
    /// answer plus the heartbeat period allows (issue #14), or a session
    /// ended `Expired` or `NotReleased` whose last read went out too early to
    /// be the last chance before the hold window ended (issue #20).
    pub liveness_violations: Vec<String>,
    /// Reads retried after a failure, and sessions ended by a failed read
    /// after the hold window, that the liveness checks looked at.
    pub liveness_checked: (u64, u64),
    pub p3_violations: Vec<String>,
    pub client_errors: Vec<String>,
    /// `acquire` and `release` futures the application dropped
    /// (`RunOptions::cancels`).
    pub cancelled_acquires: u64,
    pub cancelled_releases: u64,
    /// Every step, store operation and crash, in order, when the run was
    /// traced (`RunOptions::trace`); empty otherwise.
    pub trace: Vec<TraceEvent>,
}

impl Report {
    /// Pairs of validity intervals of different sessions that overlap, each
    /// counted until its actions can no longer take effect: P1 by interval.
    pub fn p1_interval_violations(&self) -> Vec<(Interval, Interval)> {
        let mut v = self.validity.clone();
        v.sort_by_key(|i| (i.from, i.fence));
        let mut out = vec![];
        for (j, b) in v.iter().enumerate() {
            for a in &v[..j] {
                if a.fence != b.fence && b.from < a.effects_until && a.from < b.effects_until {
                    out.push((*a, *b));
                }
            }
        }
        out
    }

    /// Pairs of acts that break P1: an older session acting after a newer
    /// one has acted.
    pub fn p1_violations(&self) -> Vec<(Act, Act)> {
        let mut acts = self.acts.clone();
        acts.sort_by_key(|a| (a.at, a.fence));
        let mut out = vec![];
        let mut newest: Option<Act> = None;
        for a in acts {
            match newest {
                Some(n) if a.fence < n.fence && a.at > n.at => out.push((n, a)),
                Some(n) if a.fence > n.fence => newest = Some(a),
                None => newest = Some(a),
                _ => {}
            }
        }
        out
    }
}

/// The store host's state and the oracle's view of it.
#[derive(Default)]
struct Oracle {
    store: MemStore,
    max_fence: u64,
    resource_fence: u64,
    /// Writer nonce of every applied write.
    applied: std::collections::HashSet<u64>,
    /// Writer nonces whose `OK` reached the client.
    acknowledged: std::collections::HashSet<u64>,
    /// For each acquisition, its fence and the writer nonce and owner of the
    /// write that made it.
    acquisition_writes: std::collections::HashMap<u64, (u64, u64)>,
    /// (owner, fence) of every acquisition a client completed.
    acquired: Vec<(u64, u64)>,
    /// The validity interval still open for each session (owner, fence).
    open: std::collections::BTreeMap<(u64, u64), (Duration, Duration)>,
    /// When a holder crashed or abandoned its lease.
    holder_stops: Vec<Duration>,
    /// When any client was crashed.
    bounces: Vec<Duration>,
    /// When a client completed an acquisition.
    acquired_at: Vec<Duration>,
    /// The run's pause bound δ.
    delta: Duration,
    /// Record a trace (`RunOptions::trace`).
    tracing: bool,
    /// The last tag given to a read.
    read_tags: u64,
    report: Report,
}

impl Oracle {
    fn log(&mut self, e: TraceEvent) {
        if self.tracing {
            self.report.trace.push(e);
        }
    }

    /// A lease reported, at `now`, that it is valid until `until` (`None`:
    /// not valid). A session can stop being valid (a heartbeat outstanding
    /// past its lease) and become valid again (the heartbeat turns out to
    /// have landed), so it can have several intervals.
    fn validity(
        &mut self,
        owner: u64,
        fence: u64,
        now: Duration,
        until: Option<Duration>,
        releasing: bool,
    ) {
        let delta = self.delta;
        let key = (owner, fence);
        let open = self.open.remove(&key);
        let mut close = |from: Duration, until: Duration, effects_until: Duration| {
            if until > from {
                self.report.validity.push(Interval {
                    owner,
                    fence,
                    from,
                    until,
                    effects_until,
                });
            }
        };
        match (open, until) {
            // Still valid: the end moves.
            (Some((from, end)), Some(u)) if end >= now => {
                self.open.insert(key, (from, u));
            }
            // It had lapsed before this report; a new interval may start.
            (Some((from, end)), Some(u)) => {
                close(from, end, end + delta);
                if u > now {
                    self.open.insert(key, (now, u));
                }
            }
            (Some((from, end)), None) => {
                let until = end.min(now);
                close(from, until, until + delta);
            }
            (None, Some(u)) => {
                if u > now {
                    self.open.insert(key, (now, u));
                }
            }
            (None, None) => {}
        }
        // A release means the session has stopped acting: no interval of it,
        // including earlier ones that lapsed, has effects after this.
        if releasing {
            for i in self.report.validity.iter_mut() {
                if (i.owner, i.fence) == key && i.effects_until > now {
                    i.effects_until = now.max(i.until);
                }
            }
        }
    }

    /// True if `owner` holds a lease that is still valid at `now`.
    fn holds(&self, owner: u64, now: Duration) -> bool {
        self.open
            .iter()
            .any(|((o, _), (_, until))| *o == owner && *until > now)
    }

    /// P9 against `bound`, for every holder stop with the run long enough to
    /// see the bound out and no other crash in the window (a crashed waiter
    /// restarts its wait, which P9 does not cover).
    fn check_p9(&mut self, bound: Duration, end: Duration) {
        for &t in &self.holder_stops {
            if t + bound > end || self.bounces.iter().any(|&b| b > t && b <= t + bound) {
                continue;
            }
            self.report.p9_checked += 1;
            let next = self.acquired_at.iter().find(|&&a| a > t).map(|&a| a - t);
            if next.is_none_or(|d| d > bound) {
                self.report.p9_violations.push((t, next));
            }
        }
    }

    fn finish(&mut self) -> Report {
        // A lease still open at the end (or dropped by a crash) stays valid
        // until its own expiry.
        for ((owner, fence), (from, until)) in std::mem::take(&mut self.open) {
            self.report.validity.push(Interval {
                owner,
                fence,
                from,
                until,
                effects_until: until + self.delta,
            });
        }
        let mut r = std::mem::take(&mut self.report);
        r.applied_unacknowledged = self.applied.difference(&self.acknowledged).count() as u64;
        r.acquired_by_writer_nonce = self
            .acquired
            .iter()
            .filter(|(owner, fence)| match self.acquisition_writes.get(fence) {
                Some((writer, w_owner)) => w_owner == owner && !self.acknowledged.contains(writer),
                None => false,
            })
            .count() as u64;
        r
    }
}

type Shared = Arc<Mutex<Oracle>>;

fn now() -> Duration {
    turmoil::sim_elapsed().unwrap_or_default()
}

/// The variant name of a core state, event or command, from its `Debug`
/// form.
fn variant(x: impl std::fmt::Debug) -> String {
    let s = format!("{x:?}");
    s.split([' ', '{', '(']).next().unwrap_or("").to_string()
}

/// A core transition by variant names: `State + Event -> State / Command`.
pub fn transition_name(
    s: lock_core::State,
    ev: lock_core::Event,
    s2: lock_core::State,
    cmd: lock_core::Command,
) -> String {
    format!(
        "{} + {} -> {} / {}",
        variant(s),
        variant(ev),
        variant(s2),
        variant(cmd)
    )
}

// ------------------------------------------------------------------ the store host

/// The share of conditional and fenced writes the store holds back before
/// applying them, for longer than the client's `rpc_timeout`.
pub const LATE_WRITE_RATE: f64 = 0.03;

async fn serve(
    oracle: Shared,
    seed: u64,
    late_rate: f64,
    rpc_timeout: Duration,
) -> turmoil::Result {
    let listener = TcpListener::bind(("0.0.0.0", PORT)).await?;
    let rng = Arc::new(Mutex::new(SmallRng::seed_from_u64(seed ^ 0x05EE_D0F5_70BE)));
    loop {
        let (sock, _) = listener.accept().await?;
        let oracle = oracle.clone();
        let rng = rng.clone();
        tokio::spawn(async move {
            let _ = handle(sock, oracle, rng, late_rate, rpc_timeout).await;
        });
    }
}

fn parse(parts: &[&str], i: usize) -> u64 {
    parts.get(i).and_then(|s| s.parse().ok()).unwrap_or(0)
}

fn fmt_record(r: Option<StoredRecord>) -> String {
    match r {
        None => "NONE".into(),
        Some(r) => format!(
            "REC {} {} {} {} {} {}",
            r.record.owner,
            r.record.fence,
            r.record.version,
            r.record.released as u8,
            r.record.writer,
            r.lease_ms
        ),
    }
}

/// Applies one request. `late`: the store held it back past the client's
/// timeout, so the client has already reported it `Unknown` and moved on.
fn apply(oracle: &Shared, line: &str, late: bool) -> String {
    let parts: Vec<&str> = line.split_whitespace().collect();
    let mut o = oracle.lock().unwrap();
    match parts.first().copied() {
        Some("READ") => {
            let r = o.store.get(parts[1]);
            let e = TraceEvent::StoreRead {
                at: now(),
                owner: parse(&parts, 2),
                tag: parse(&parts, 3),
                record: r.map(|r| r.record),
            };
            o.log(e);
            fmt_record(r)
        }
        Some("CAS") => {
            let expect = if parts[2] == "-" {
                None
            } else {
                Some(parse(&parts, 2))
            };
            let new = StoredRecord {
                record: Record {
                    owner: parse(&parts, 3),
                    fence: parse(&parts, 4),
                    version: parse(&parts, 5),
                    released: parts[6] == "1",
                    writer: parse(&parts, 7),
                },
                lease_ms: parse(&parts, 8),
            };
            let old = o.store.get(parts[1]);
            let outcome = o.store.cas_now(parts[1], expect, new);
            let e = TraceEvent::StoreCas {
                at: now(),
                owner: new.record.owner,
                expect,
                new: new.record,
                before: old.map(|r| r.record),
                applied: matches!(outcome, CasOutcome::Ok),
            };
            o.log(e);
            match outcome {
                CasOutcome::Ok => {
                    o.report.writes_applied += 1;
                    if late {
                        o.report.late_writes_applied += 1;
                    }
                    o.applied.insert(new.record.writer);
                    // P2: fences never decrease; an acquisition's is new.
                    if new.record.fence < o.max_fence {
                        let msg = format!(
                            "fence went from {} to {} at {:?}",
                            o.max_fence,
                            new.record.fence,
                            now()
                        );
                        o.report.p2_violations.push(msg);
                    }
                    let acquisition = old.is_none_or(|r| r.record.fence != new.record.fence);
                    if acquisition {
                        o.acquisition_writes
                            .insert(new.record.fence, (new.record.writer, new.record.owner));
                        if old.is_some_and(|r| !r.record.released) {
                            *o.report.takeovers.entry(new.record.owner).or_default() += 1;
                        }
                        if new.record.fence <= o.max_fence && o.max_fence > 0 {
                            let msg = format!(
                                "acquisition reused fence {} at {:?}",
                                new.record.fence,
                                now()
                            );
                            o.report.p2_violations.push(msg);
                        }
                        o.report.acquisitions += 1;
                    }
                    o.max_fence = o.max_fence.max(new.record.fence);
                    "OK".into()
                }
                CasOutcome::Conflict(r) => {
                    if late {
                        o.report.late_writes_rejected += 1;
                    }
                    format!("CONFLICT {}", fmt_record(r))
                }
                other => format!("ERR {other:?}"),
            }
        }
        Some("FENCED") => {
            let (owner, fence) = (parse(&parts, 2), parse(&parts, 3));
            let ok = o.store.fenced(parts[1], owner, fence, || ()).is_some();
            let e = TraceEvent::StoreFenced {
                at: now(),
                owner,
                fence,
                applied: ok,
            };
            o.log(e);
            if ok {
                // P3: the protected resource sees non-decreasing fences.
                if fence < o.resource_fence {
                    let msg = format!(
                        "resource write with fence {fence} after {} at {:?}",
                        o.resource_fence,
                        now()
                    );
                    o.report.p3_violations.push(msg);
                }
                o.resource_fence = fence;
                o.report.fenced_applied += 1;
                if late {
                    o.report.late_fenced_applied += 1;
                }
                "APPLIED".into()
            } else {
                o.report.fenced_rejected += 1;
                if late {
                    o.report.late_fenced_rejected += 1;
                }
                "REJECTED".into()
            }
        }
        _ => "ERR bad request".into(),
    }
}

async fn handle(
    sock: TcpStream,
    oracle: Shared,
    rng: Arc<Mutex<SmallRng>>,
    late_rate: f64,
    rpc_timeout: Duration,
) -> std::io::Result<()> {
    let (r, mut w) = sock.into_split();
    let mut line = String::new();
    BufReader::new(r).read_line(&mut line).await?;
    // Some writes are held back past the client's timeout and applied
    // later: a request slow inside the service, or stuck in the network.
    // The client has reported it Unknown and may have sent others since;
    // this is the late-landing write the protocol is built around (spec
    // 3.4, P5-P7). The reply, if it is still sent, goes nowhere.
    let is_write = line.starts_with("CAS ") || line.starts_with("FENCED ");
    let delay = {
        let mut rng = rng.lock().unwrap();
        (is_write && rng.random_bool(late_rate))
            .then(|| rpc_timeout + Duration::from_millis(rng.random_range(50..3_000)))
    };
    if let Some(d) = delay {
        tokio::time::sleep(d).await;
    }
    let reply = apply(&oracle, line.trim(), delay.is_some());
    w.write_all(reply.as_bytes()).await?;
    w.write_all(b"\n").await?;
    w.flush().await
}

// ------------------------------------------------------------------ the client side

/// A `Store` that talks to the store host over simulated TCP, one connection
/// per request.
pub struct NetStore {
    oracle: Shared,
    /// The client this store belongs to. Its reads carry the owner and a
    /// run-wide tag, so a trace can match a read's execution at the store
    /// with its reply.
    owner: u64,
}

async fn rpc(req: String) -> std::io::Result<String> {
    let sock = TcpStream::connect(("store", PORT)).await?;
    let (r, mut w) = sock.into_split();
    w.write_all(req.as_bytes()).await?;
    w.write_all(b"\n").await?;
    w.flush().await?;
    let mut line = String::new();
    let n = BufReader::new(r).read_line(&mut line).await?;
    if n == 0 {
        return Err(std::io::Error::other("connection closed"));
    }
    Ok(line.trim().to_string())
}

fn parse_record(parts: &[&str]) -> Option<StoredRecord> {
    if parts.first() != Some(&"REC") {
        return None;
    }
    Some(StoredRecord {
        record: Record {
            owner: parse(parts, 1),
            fence: parse(parts, 2),
            version: parse(parts, 3),
            released: parts.get(4) == Some(&"1"),
            writer: parse(parts, 5),
        },
        lease_ms: parse(parts, 6),
    })
}

impl Store for NetStore {
    async fn read(&self, key: &str) -> Result<Option<StoredRecord>, StoreError> {
        let tag = {
            let mut o = self.oracle.lock().unwrap();
            o.read_tags += 1;
            o.read_tags
        };
        let owner = self.owner;
        match rpc(format!("READ {key} {owner} {tag}")).await {
            Ok(reply) => {
                let parts: Vec<&str> = reply.split_whitespace().collect();
                // Recorded only when the reply really arrived, as for
                // `acknowledged` below. The driver steps the core on it
                // without awaiting anything in between.
                let e = TraceEvent::ReadReply {
                    at: now(),
                    owner,
                    tag,
                };
                self.oracle.lock().unwrap().log(e);
                Ok(parse_record(&parts))
            }
            Err(e) => Err(StoreError::Transient(e.to_string())),
        }
    }

    async fn cas(&self, key: &str, expect: Option<u64>, new: StoredRecord) -> CasOutcome {
        let e = expect.map_or("-".to_string(), |v| v.to_string());
        let r = new.record;
        let req = format!(
            "CAS {key} {e} {} {} {} {} {} {}",
            r.owner, r.fence, r.version, r.released as u8, r.writer, new.lease_ms
        );
        match rpc(req).await {
            Ok(reply) if reply == "OK" => {
                // Recorded only when the reply really arrived: if the driver's
                // timeout fires first, this future is dropped before here.
                self.oracle.lock().unwrap().acknowledged.insert(r.writer);
                CasOutcome::Ok
            }
            Ok(reply) if reply.starts_with("CONFLICT") => {
                let parts: Vec<&str> = reply.split_whitespace().skip(1).collect();
                CasOutcome::Conflict(parse_record(&parts))
            }
            Ok(reply) => CasOutcome::Fatal(reply),
            // The request may have reached the store before the link failed.
            Err(e) => {
                self.oracle.lock().unwrap().report.unknown_writes += 1;
                CasOutcome::Unknown(e.to_string())
            }
        }
    }
}

async fn fenced_write(owner: u64, fence: u64) -> Option<bool> {
    match rpc(format!("FENCED {KEY} {owner} {fence}")).await {
        Ok(r) => Some(r == "APPLIED"),
        Err(_) => None,
    }
}

struct ClientSpec {
    name: String,
    owner: u64,
    seed: u64,
    rate_ppm: i64,
    pauses: bool,
    /// The client cuts itself off from the store now and then.
    cut_offs: bool,
    /// How long an acquire waits before giving up.
    acquire_wait: Duration,
    /// The application drops `acquire` and `release` futures part-way now
    /// and then (a timeout around the call). To the protocol that is a
    /// crash with the same owner id and writes still in flight.
    cancels: bool,
    cfg: Config,
}

/// The liveness checks on one client's steps, in its local milliseconds.
///
/// The driver performs a `Read` at once, and after a failed read waits its
/// backoff before it delivers `ReadFailed`, whose step issues the retry. So
/// from a `Read` to the next `ReadFailed` is one answer (at most
/// `rpc_timeout`) plus one backoff (at most the heartbeat period,
/// `retry_delay_spec`), on the client's clock (`rate_ppm` off real time). And
/// a session the core ends on a failed read after its hold window must have
/// sent that read no earlier than two answers before the window's end: a
/// failure seen more than one answer before the end is retried in time to
/// be answered before it (`retry_at_spec`, `store_back_seen`).
struct Liveness {
    rpc: u64,
    poll: u64,
    hold: u64,
    rate_ppm: i64,
    last_read: Option<u64>,
}

impl Liveness {
    fn new(cfg: &Config, rate_ppm: i64) -> Self {
        let ms = |d: Duration| d.as_millis() as u64;
        Liveness {
            rpc: ms(cfg.rpc_timeout) + 1,
            poll: ms(cfg.heartbeat_period),
            hold: ms(cfg.hold().expect("a valid config")),
            rate_ppm,
            last_read: None,
        }
    }

    /// `d` on this client's clock, with 2 ms for rounding.
    fn local(&self, d: u64) -> u64 {
        (d as i128 * (1_000_000 + self.rate_ppm.max(0) as i128) / 1_000_000) as u64 + 2
    }

    fn check(
        &mut self,
        s: lock_core::State,
        ev: lock_core::Event,
        now: u64,
        cmd: lock_core::Command,
        report: &mut Report,
    ) {
        use lock_core::{Command, Event};
        if ev == Event::ReadFailed {
            if let Some(sent) = self.last_read {
                report.liveness_checked.0 += 1;
                let bound = self.local(self.rpc + self.poll);
                if now.saturating_sub(sent) > bound {
                    report.liveness_violations.push(format!(
                        "a failed read sent at {sent} ms was retried at {now} ms, \
                         more than rpc_timeout plus the heartbeat period ({bound} ms) later"
                    ));
                }
            }
            if matches!(cmd, Command::Expired | Command::NotReleased) {
                if let (Some(start), Some(sent)) = (lock_core::lease_start(s), self.last_read) {
                    report.liveness_checked.1 += 1;
                    let end = start + self.hold;
                    let earliest = end.saturating_sub(self.local(2 * self.rpc));
                    if sent < earliest {
                        report.liveness_violations.push(format!(
                            "a session ended {cmd:?} at {now} ms on a read sent at {sent} ms, \
                             before {earliest} ms: the hold window ended at {end} ms, and a \
                             retry could still have been answered before it"
                        ));
                    }
                }
            }
        }
        if cmd == Command::Read {
            self.last_read = Some(now);
        }
    }
}

async fn client_loop(spec: ClientSpec, oracle: Shared) -> turmoil::Result {
    // Everything random comes from the run's seed, so a seed replays exactly
    // in any process. A restarted client (host bounce) seeds from its
    // restart time too: reusing its earlier nonces would let it mistake a
    // write from before the crash for one of its own.
    let incarnation = spec.seed ^ turmoil::sim_elapsed().unwrap_or_default().as_nanos() as u64;
    let mut rng = SmallRng::seed_from_u64(incarnation);
    let store = NetStore {
        oracle: oracle.clone(),
        owner: spec.owner,
    };
    let observed = oracle.clone();
    let owner = spec.owner;
    let client = LockClient::with_owner(store, spec.cfg, spec.owner)?
        .with_tokio_clock()
        .with_clock_rate_error(spec.rate_ppm)
        .with_nonce_seed(rng.random())
        .with_step_observer({
            let oracle = oracle.clone();
            let live = std::sync::Mutex::new(Liveness::new(&spec.cfg, spec.rate_ppm));
            move |s, ev, local, s2, cmd| {
                let mut o = oracle.lock().unwrap();
                live.lock().unwrap().check(s, ev, local, cmd, &mut o.report);
                *o.report
                    .transitions
                    .entry(transition_name(s, ev, s2, cmd))
                    .or_default() += 1;
                o.log(TraceEvent::Step {
                    at: now(),
                    owner,
                    incarnation,
                    now: local,
                    s,
                    ev,
                    s2,
                    cmd,
                });
            }
        })
        .with_validity_observer(move |v: Validity| {
            let (now_i, now_d) = (tokio::time::Instant::now(), now());
            let until = v.until.map(|u| now_d + u.saturating_duration_since(now_i));
            observed
                .lock()
                .unwrap()
                .validity(v.owner, v.fence, now_d, until, v.releasing);
        });
    // Its own stream, so turning cancels on changes nothing else a seed draws.
    let mut crng = SmallRng::seed_from_u64(incarnation ^ 0xca9c_e11e_d0d0_0001);
    loop {
        let acquiring = client.acquire(KEY, spec.acquire_wait);
        let acquired = if spec.cancels && crng.random_bool(0.3) {
            // Dropped after a random time: before the first write, with a
            // write in flight, after the claim lands, or while waiting.
            let after = Duration::from_millis(crng.random_range(1..4_000));
            match tokio::time::timeout(after, acquiring).await {
                Ok(r) => r,
                Err(_) => {
                    let mut o = oracle.lock().unwrap();
                    o.report.cancelled_acquires += 1;
                    o.log(TraceEvent::Crash {
                        at: now(),
                        owner,
                        restart: false,
                    });
                    continue;
                }
            }
        } else {
            acquiring.await
        };
        let lease = match acquired {
            Ok(Some(l)) => {
                let mut o = oracle.lock().unwrap();
                o.acquired.push((spec.owner, l.fence()));
                o.acquired_at.push(now());
                drop(o);
                l
            }
            Ok(None) => continue,
            Err(e) => {
                {
                    let mut o = oracle.lock().unwrap();
                    o.report.client_errors.push(e.to_string());
                    // The session stopped where the error was raised.
                    o.log(TraceEvent::Crash {
                        at: now(),
                        owner,
                        restart: false,
                    });
                }
                tokio::time::sleep(Duration::from_millis(50)).await;
                continue;
            }
        };
        let fence = lease.fence();
        let hold_for = Duration::from_millis(rng.random_range(0..3_000));
        let started = tokio::time::Instant::now();
        let mut cut_off_until: Option<tokio::time::Instant> = None;
        while started.elapsed() < hold_for {
            tokio::time::sleep(Duration::from_millis(20)).await;
            // The holder loses its link to the store but keeps running and
            // acting while its own lease looks valid. Legal under A1-A3: the
            // case P1's timing argument is about.
            match cut_off_until {
                None if spec.cut_offs && rng.random_bool(0.01) => {
                    turmoil::partition(spec.name.as_str(), "store");
                    let d = Duration::from_millis(rng.random_range(300..2_000));
                    cut_off_until = Some(tokio::time::Instant::now() + d);
                }
                Some(t) if tokio::time::Instant::now() >= t => {
                    turmoil::repair(spec.name.as_str(), "store");
                    cut_off_until = None;
                }
                _ => {}
            }
            if !lease.is_valid() {
                if lease.guard().is_none() {
                    break; // lost
                }
                continue;
            }
            // A pause between the check and the act within the bound δ (A3),
            // often exactly δ: the margin the hold window leaves for it.
            if rng.random_bool(0.3) {
                let delta = spec.cfg.max_pause;
                let pause = if rng.random_bool(0.5) {
                    delta
                } else {
                    Duration::from_millis(rng.random_range(0..=delta.as_millis() as u64))
                };
                tokio::time::sleep(pause).await;
            }
            if spec.pauses && rng.random_bool(0.02) {
                // Breaks A3: the whole process stalls between the check and
                // the act. A real pause (GC, preemption) stops heartbeats
                // too, which the partition reproduces.
                turmoil::partition(spec.name.as_str(), "store");
                tokio::time::sleep(Duration::from_millis(rng.random_range(1_000..3_000))).await;
                turmoil::repair(spec.name.as_str(), "store");
            }
            // The act. Nothing else awaits between the check above and this.
            oracle.lock().unwrap().report.acts.push(Act {
                owner: spec.owner,
                fence,
                at: now(),
            });
            if rng.random_bool(0.2) {
                let _ = fenced_write(spec.owner, fence).await;
            }
        }
        if cut_off_until.is_some() {
            turmoil::repair(spec.name.as_str(), "store");
        }
        if rng.random_bool(0.7) {
            if spec.cancels && crng.random_bool(0.3) {
                let after = Duration::from_millis(crng.random_range(1..200));
                if tokio::time::timeout(after, lease.release()).await.is_err() {
                    // The `Lease` went with the future: abandoned part-way
                    // through its release.
                    let mut o = oracle.lock().unwrap();
                    o.report.cancelled_releases += 1;
                    o.log(TraceEvent::Crash {
                        at: now(),
                        owner,
                        restart: false,
                    });
                }
            } else {
                let _ = lease.release().await;
            }
        } else {
            // Abandon: the lock expires after one lease. For P9 this is a
            // holder crash.
            let mut o = oracle.lock().unwrap();
            if lease.is_valid() {
                o.holder_stops.push(now());
            }
            // Dropping the lease aborts its holder task wherever it is.
            o.log(TraceEvent::Crash {
                at: now(),
                owner,
                restart: false,
            });
            drop(o);
            drop(lease);
        }
    }
}

/// Spec P9's bound: `lease * (1+ρ)/(1-ρ) + poll_interval + 2 * rpc_timeout`,
/// with the heartbeat period as the poll interval.
pub fn p9_bound(c: &Config) -> Duration {
    let rho = c.max_clock_rate_error_ppm as f64 / 1e6;
    Duration::from_secs_f64(c.lease.as_secs_f64() * (1.0 + rho) / (1.0 - rho))
        + c.heartbeat_period
        + 2 * c.rpc_timeout
}

// ------------------------------------------------------------------ the run

/// How to run a simulation, beyond its seed and scenario.
#[derive(Clone, Copy, Debug, Default)]
pub struct RunOptions {
    /// Record every step, store operation and crash in `Report::trace`.
    pub trace: bool,
    /// Run every client's clock at the true rate. The clients still assume
    /// the configured bound ρ (A1 holds with room to spare), but all their
    /// clocks agree with real time up to a fixed offset, which is what the
    /// model's single clock describes (`monitor`).
    pub true_clocks: bool,
    /// Clients also cancel: now and then an `acquire` or a `release` is
    /// dropped at a random point (a caller's timeout), and the client goes
    /// on to acquire again with the same owner id. Each is logged as a
    /// `Crash` with `restart: false`, so the model monitor checks it as a
    /// crash. Off by default, so seeds recorded without it replay as before.
    /// Ignored in `Scenario::Crashes`, which has no faults besides crashes.
    pub cancels: bool,
}

pub fn run(seed: u64, scenario: Scenario, clients: u64, duration: Duration) -> Report {
    run_with(seed, scenario, clients, duration, RunOptions::default())
}

pub fn run_with(
    seed: u64,
    scenario: Scenario,
    clients: u64,
    duration: Duration,
    opts: RunOptions,
) -> Report {
    let t = timing(seed, scenario, clients);
    let oracle: Shared = Arc::new(Mutex::new(Oracle {
        delta: t.delta(),
        tracing: opts.trace,
        ..Oracle::default()
    }));
    let faults = scenario != Scenario::Crashes;
    let mut sim = turmoil::Builder::new()
        .simulation_duration(duration + Duration::from_secs(10))
        .tick_duration(Duration::from_millis(1))
        .min_message_latency(Duration::from_millis(1))
        .max_message_latency(t.max_latency)
        .fail_rate(if faults { 0.002 } else { 0.0 })
        .repair_rate(0.05)
        .rng_seed(seed)
        .build();

    let o = oracle.clone();
    let late_rate = if faults { LATE_WRITE_RATE } else { 0.0 };
    let rpc_timeout = t.base().rpc_timeout;
    sim.host("store", move || {
        serve(o.clone(), seed, late_rate, rpc_timeout)
    });

    let mut rng = SmallRng::seed_from_u64(seed);
    for i in 0..clients {
        let o = oracle.clone();
        // Clock rates at the configured bound ±ρ as well as inside it: a slow
        // holder and a fast waiter is the worst case the hold window is
        // derived for (A1).
        let cfg = t.clients[i as usize];
        let rho = cfg.max_clock_rate_error_ppm as i64;
        let rate_ppm = match scenario {
            Scenario::FastClock if i == 0 => 900_000,
            _ => match rng.random_range(0..3) {
                0 => -rho,
                1 => rho,
                _ => rng.random_range(-rho..=rho),
            },
        };
        // Drawn above either way, so the rest of the run's randomness is the
        // same with and without true clocks.
        let rate_ppm = if opts.true_clocks { 0 } else { rate_ppm };
        let pauses = scenario == Scenario::LongPauses;
        let cseed = rng.random::<u64>();
        sim.host(format!("c{i}"), move || {
            client_loop(
                ClientSpec {
                    name: format!("c{i}"),
                    owner: i + 1,
                    seed: cseed,
                    rate_ppm,
                    pauses,
                    cut_offs: faults,
                    cancels: faults && opts.cancels,
                    cfg,
                    acquire_wait: if faults {
                        // Long enough to wait out a lease more than once.
                        Duration::from_millis(3_000).max(3 * cfg.lease)
                    } else {
                        // P9 is about a waiter that keeps trying: a new
                        // attempt would restart its wait.
                        duration + Duration::from_secs(10)
                    },
                },
                o.clone(),
            )
        });
    }
    let done = Rc::new(RefCell::new(false));
    sim.client("timer", async move {
        tokio::time::sleep(duration).await;
        Ok(())
    });

    // Fault schedule: every 250 ms of simulated time, maybe partition or
    // repair a client, or crash and restart one.
    let mut next_fault = Duration::from_millis(250);
    loop {
        match sim.step() {
            Ok(true) => break,
            Ok(false) => {}
            Err(e) => panic!("simulation error (seed {seed}): {e}"),
        }
        if sim.elapsed() >= next_fault {
            next_fault += Duration::from_millis(250);
            let i = rng.random_range(0..clients);
            let c = format!("c{i}");
            match rng.random_range(0..10) {
                0 if faults => sim.partition(c.as_str(), "store"),
                1 | 2 if faults => sim.repair(c.as_str(), "store"),
                3 => {
                    let at = sim.elapsed();
                    let mut o = oracle.lock().unwrap();
                    if o.holds(i + 1, at) {
                        o.holder_stops.push(at);
                    }
                    o.bounces.push(at);
                    o.log(TraceEvent::Crash {
                        at,
                        owner: i + 1,
                        restart: true,
                    });
                    drop(o);
                    sim.repair(c.as_str(), "store");
                    sim.bounce(c.as_str());
                }
                _ => {}
            }
        }
    }
    drop(done);
    drop(sim);
    let mut o = oracle.lock().unwrap();
    // P9's poll interval is the waiter's heartbeat period; take the
    // longest.
    let slowest = t
        .clients
        .iter()
        .copied()
        .max_by_key(|c| c.heartbeat_period)
        .expect("at least one client");
    o.check_p9(p9_bound(&slowest), duration);
    o.finish()
}
