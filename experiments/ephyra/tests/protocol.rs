//! The protocol, one level below the Veil model: three Rust cores
//! (`lock_core::step`), one store, and a network that may serve, delay,
//! duplicate or lose any request, driven by a generated sequence of
//! operations. Bounds the Veil model has and this does not: more than one
//! delayed write per client (any number, served in any order), up to three
//! clients with their own clock rates, any number of versions, and time
//! without a bound.
//!
//! Checked after every operation (docs/spec.md):
//! - P1: at most one client judges its lease valid, each by its own clock;
//!   and a client that does is the one the store names, at its fence.
//! - P2: the store's fence never goes down, and each acquisition is handed
//!   a fence above every earlier one.
//! - P4: a write that keeps the fence (a heartbeat or a release) applies
//!   only if it was sent by the session the store names.
//! - P5: a client that concludes `Lost` does not do so while the store
//!   still holds its session.
//! - Recovery: after the sequence, a fresh client takes the lock.

use std::collections::BTreeSet;

use ephyra::prelude::*;
use ephyra::{gens, signature};
use lock_core::{Command, Event, Millis, Record, State};
type CoreConfig = lock_core::Config;

const CLIENTS: usize = 3;
const RPC: Millis = 100;

fn cfg() -> CoreConfig {
    // lease 1 s, pause bound 50 ms, clock rate error 1000 ppm, heartbeat
    // (and poll) 200 ms.
    lock_core::config(1_000, 50, 1_000, 200).unwrap()
}

/// One step of the world. A client index `k` picks among the clients the
/// op applies to (mod their number), so nearly every op does something.
#[derive(Clone, Debug, ephyra::Arbitrary)]
enum Op {
    /// Real time moves on.
    Advance(#[ephyra(gen = gens::int(0u64..=1_500))] u64),
    /// The caller asks an idle client to acquire, waiting up to `wait` ms.
    Acquire(
        #[ephyra(gen = gens::int(0usize..=5))] usize,
        #[ephyra(gen = gens::int(0u64..=4_000))] u64,
    ),
    /// A client with a request out gets its answer. `kind`: 0 the store
    /// serves it now and answers; 1 no answer in time (a write stays in the
    /// network); 2 served now, and a write's SDK retry then fails against
    /// it; 3 served now, the answer lost; 4 answered from an earlier
    /// snapshot (reads).
    Reply(
        #[ephyra(gen = gens::int(0usize..=5))] usize,
        #[ephyra(gen = gens::int(0u8..=4))] u8,
    ),
    /// The store takes a snapshot for a client's outstanding read, to be
    /// answered later.
    ServeRead(#[ephyra(gen = gens::int(0usize..=5))] usize),
    /// The store serves the `n`-th write in the network (mod its length):
    /// applied if its condition holds now. It may be a write whose client
    /// has long stopped waiting for it.
    ServeWrite(#[ephyra(gen = gens::int(0usize..=7))] usize),
    /// The network drops the `n`-th write: it will never be served.
    DropWrite(#[ephyra(gen = gens::int(0usize..=7))] usize),
    /// A sleeping client's timer fires (time moves to it if needed).
    Wake(#[ephyra(gen = gens::int(0usize..=5))] usize),
    /// A holder's heartbeat timer fires.
    Renew(#[ephyra(gen = gens::int(0usize..=5))] usize),
    /// The caller releases a holder's lease.
    Release(#[ephyra(gen = gens::int(0usize..=5))] usize),
    /// A client's process restarts, or its session is abandoned.
    Crash(#[ephyra(gen = gens::int(0usize..=5))] usize),
    /// A holder's heartbeat gets no answer, and a read then shows it has not
    /// landed: it stays in the network, tracked as pending until a later
    /// heartbeat's takes its place. (Renew, Reply 1, Reply 0, as one op.)
    LoseHeartbeat(#[ephyra(gen = gens::int(0usize..=5))] usize),
    /// The store serves the oldest write in the network.
    ServeOldest,
}

/// A write in the network: sent, not yet served.
#[derive(Clone, Debug)]
struct NetWrite {
    id: u64,
    client: usize,
    /// The fence of the session that sent it, if it was a heartbeat or a
    /// release (`None`: an acquisition).
    session: Option<u64>,
    expect: Option<u64>,
    new: Record,
}

#[derive(Clone, Debug)]
enum Served {
    Applied,
    Rejected(Option<Record>),
}

#[derive(Clone, Debug)]
enum Req {
    None,
    Read {
        sent: Millis,
        snap: Option<Option<Record>>,
    },
    Cas {
        sent: Millis,
        id: u64,
        expect: Option<u64>,
        served: Option<Served>,
    },
}

#[derive(Clone, Debug)]
struct Client {
    s: State,
    req: Req,
    sleep: Option<Millis>,
    /// Clock rate error, within the configured bound (A1).
    ppm: i64,
    base: Millis,
}

struct World {
    cfg: CoreConfig,
    now: Millis,
    start: Millis,
    clients: Vec<Client>,
    store: Option<Record>,
    net: Vec<NetWrite>,
    next_id: u64,
    nonce: u64,
    max_fence_handed: u64,
    trace: Vec<String>,
    stats: Stats,
}

#[derive(Default)]
struct Stats {
    transitions: BTreeSet<String>,
    late_applies: u64,
    two_zombies: bool,
    /// `Acquired` for a fence below one already handed out (always dead).
    stale_acquired: u64,
    /// A heartbeat met a write of its session it no longer tracks.
    untracked_own_write: u64,
}

fn variant(s: &State) -> &'static str {
    match s {
        State::Idle => "Idle",
        State::Reading { .. } => "Reading",
        State::Waiting { .. } => "Waiting",
        State::Writing { .. } => "Writing",
        State::Resolving { .. } => "Resolving",
        State::Holding { .. } => "Holding",
        State::Renewing { .. } => "Renewing",
        State::RenewResolving { .. } => "RenewResolving",
        State::Releasing => "Releasing",
    }
}

fn ev_name(e: &Event) -> &'static str {
    match e {
        Event::Acquire { .. } => "Acquire",
        Event::ReadDone(_) => "ReadDone",
        Event::ReadFailed => "ReadFailed",
        Event::CasOk => "CasOk",
        Event::CasConflict(_) => "CasConflict",
        Event::CasUnknown => "CasUnknown",
        Event::Wake => "Wake",
        Event::Renew => "Renew",
        Event::Release => "Release",
    }
}

fn cmd_name(c: &Command) -> &'static str {
    match c {
        Command::Nothing => "Nothing",
        Command::Read => "Read",
        Command::Cas { .. } => "Cas",
        Command::SleepUntil(_) => "SleepUntil",
        Command::Acquired { .. } => "Acquired",
        Command::NotAcquired => "NotAcquired",
        Command::Lost => "Lost",
        Command::Released => "Released",
        Command::NotReleased => "NotReleased",
        Command::Expired => "Expired",
    }
}

impl World {
    fn new(rates: [i64; CLIENTS]) -> Self {
        let start = 1_000_000;
        World {
            cfg: cfg(),
            now: start,
            start,
            clients: (0..CLIENTS)
                .map(|i| Client {
                    s: State::Idle,
                    req: Req::None,
                    sleep: None,
                    ppm: rates[i],
                    base: 50_000 * (i as u64 + 1),
                })
                .collect(),
            store: None,
            net: vec![],
            next_id: 0,
            nonce: 0,
            max_fence_handed: 0,
            trace: vec![],
            stats: Stats::default(),
        }
    }

    /// Client `c`'s local clock: its own epoch, at its own rate.
    fn local(&self, c: usize) -> Millis {
        let cl = &self.clients[c];
        let real = (self.now - self.start) as i128;
        cl.base + (real * (1_000_000 + cl.ppm as i128) / 1_000_000) as u64
    }

    fn owner(c: usize) -> u64 {
        c as u64 + 1
    }

    /// Steps client `c`'s core on `ev` and carries out the command.
    fn step(&mut self, c: usize, ev: Event) {
        let now = self.local(c);
        self.nonce += 1;
        let nonce = 0x5eed_0000 + self.nonce;
        let before = self.clients[c].s;
        // The rare path: a heartbeat meets a write of its own session it no
        // longer tracks (lock-core, "a write of this session we no longer
        // track landed").
        if let (
            State::Renewing {
                fence,
                version,
                cur,
                pending,
                ..
            }
            | State::RenewResolving {
                fence,
                version,
                cur,
                pending,
                ..
            },
            Event::CasConflict(Some(r)) | Event::ReadDone(Some(r)),
        ) = (before, ev)
        {
            if r.fence == fence
                && r.owner == Self::owner(c)
                && !r.released
                && r.version != version
                && r.writer != cur.nonce
                && pending.is_none_or(|p| p.nonce != r.writer)
            {
                self.stats.untracked_own_write += 1;
            }
        }
        let (s2, cmd) = lock_core::step(self.cfg, Self::owner(c), before, ev, now, nonce);
        self.clients[c].s = s2;
        self.stats.transitions.insert(format!(
            "{} + {} -> {} / {}",
            variant(&before),
            ev_name(&ev),
            variant(&s2),
            cmd_name(&cmd)
        ));
        self.trace.push(format!(
            "t={} c{c} {before:?} + {ev:?} -> {s2:?} / {cmd:?}",
            self.now
        ));
        match cmd {
            Command::Nothing => {}
            Command::Read => {
                self.clients[c].req = Req::Read {
                    sent: now,
                    snap: None,
                };
            }
            Command::Cas { expect, new } => {
                self.next_id += 1;
                let id = self.next_id;
                // A write by a holder (heartbeat, release) keeps its fence.
                let session = lock_core::fence(before);
                assert_eq!(new.owner, Self::owner(c), "a write names another client");
                self.net.push(NetWrite {
                    id,
                    client: c,
                    session,
                    expect,
                    new,
                });
                if self.net.iter().filter(|w| w.client == c).count() >= 2 {
                    self.stats.two_zombies = true;
                }
                self.clients[c].req = Req::Cas {
                    sent: now,
                    id,
                    expect,
                    served: None,
                };
            }
            Command::SleepUntil(t) => self.clients[c].sleep = Some(t),
            Command::Acquired { fence } => {
                // The core can report `Acquired` for a fence below one
                // already handed out: its resolving read was answered from
                // a snapshot taken before another client's steal landed.
                // That lease is already dead, and the driver turns it into
                // `None` (`acquire`, "dead on arrival"). So the order the
                // API sees is checked on valid leases only, and an
                // out-of-order one must not be valid.
                let valid = lock_core::is_valid(self.cfg, s2, now);
                if fence <= self.max_fence_handed {
                    self.stats.stale_acquired += 1;
                    signature("P2: an out-of-order Acquired is never valid");
                    assert!(
                        !valid,
                        "P2: client {c} handed a valid lease at fence {fence} after {}\n{}",
                        self.max_fence_handed,
                        self.trace.join("\n")
                    );
                }
                if valid {
                    self.max_fence_handed = self.max_fence_handed.max(fence);
                }
            }
            Command::Lost => {
                let session = lock_core::fence(before);
                if let (Some(f), Some(r)) = (session, self.store) {
                    signature("P5: no spurious loss");
                    assert!(
                        !(r.owner == Self::owner(c) && r.fence == f && !r.released),
                        "P5: client {c} concluded Lost while the store holds its session: {r:?}\n{}",
                        self.trace.join("\n")
                    );
                }
            }
            Command::NotAcquired | Command::Released | Command::NotReleased | Command::Expired => {}
        }
    }

    fn serve_write(&mut self, i: usize) {
        if self.net.is_empty() {
            return;
        }
        let w = self.net.remove(i % self.net.len());
        let old = self.store;
        let applies = lock_core::condition_holds(w.expect, old);
        if applies {
            signature("P2: store fence");
            if let Some(o) = old {
                assert!(
                    w.new.fence >= o.fence,
                    "P2: the store's fence went down: {o:?} -> {:?}",
                    w.new
                );
                assert!(w.new.version > o.version, "versions go up");
                if w.new.fence == o.fence {
                    signature("P4: only the owner renews or releases");
                    assert!(
                        !o.released && o.owner == w.new.owner && w.session == Some(o.fence),
                        "P4: write {w:?} applied over {o:?}\n{}",
                        self.trace.join("\n")
                    );
                }
            }
            self.store = Some(w.new);
        }
        // The client still waiting for this write learns what happened.
        let waiting = match &self.clients[w.client].req {
            Req::Cas { id, .. } => *id == w.id,
            _ => false,
        };
        if waiting {
            if let Req::Cas { served, .. } = &mut self.clients[w.client].req {
                *served = Some(if applies {
                    Served::Applied
                } else {
                    Served::Rejected(old)
                });
            }
        } else if applies {
            self.stats.late_applies += 1;
        }
        self.trace.push(format!(
            "t={} serve write {} of c{}: {}",
            self.now,
            w.id,
            w.client,
            if applies { "applied" } else { "rejected" }
        ));
    }

    fn reply(&mut self, c: usize, kind: u8) {
        // Serve first, as asked.
        match &self.clients[c].req {
            Req::Read { snap: None, .. } if kind != 1 && kind != 4 => {
                let store = self.store;
                if let Req::Read { snap, .. } = &mut self.clients[c].req {
                    *snap = Some(store);
                }
            }
            Req::Cas {
                id, served: None, ..
            } if kind != 1 => {
                let id = *id;
                if let Some(i) = self.net.iter().position(|w| w.id == id) {
                    self.serve_write(i);
                }
            }
            _ => {}
        }
        let now = self.local(c);
        let req = std::mem::replace(&mut self.clients[c].req, Req::None);
        let ev = match req {
            Req::None => return,
            Req::Read { sent, snap } => match (snap, kind, now.saturating_sub(sent) <= RPC) {
                (Some(r), 0 | 2 | 4, true) => Event::ReadDone(r),
                _ => Event::ReadFailed,
            },
            Req::Cas {
                sent,
                expect,
                served,
                ..
            } => {
                let in_time = now.saturating_sub(sent) <= RPC;
                match (served, kind, in_time) {
                    (Some(Served::Applied), 0, true) => Event::CasOk,
                    // An SDK retry of a write that already applied fails its
                    // condition against the write itself (spec 3.4).
                    (Some(Served::Applied), 2, true)
                        if !lock_core::condition_holds(expect, self.store) =>
                    {
                        Event::CasConflict(self.store)
                    }
                    (Some(Served::Rejected(r)), 0 | 2 | 4, true) => Event::CasConflict(r),
                    // Timed out, a lost reply, or never sent: the write may
                    // still be in the network.
                    _ => Event::CasUnknown,
                }
            }
        };
        self.step(c, ev);
    }

    /// The `k`-th (mod their number) client that `ok` accepts.
    fn pick(&self, k: usize, ok: impl Fn(&Client) -> bool) -> Option<usize> {
        let eligible: Vec<usize> = (0..CLIENTS).filter(|&c| ok(&self.clients[c])).collect();
        (!eligible.is_empty()).then(|| eligible[k % eligible.len()])
    }

    fn apply(&mut self, op: &Op) {
        let free = |cl: &Client| matches!(cl.req, Req::None) && cl.sleep.is_none();
        match *op {
            Op::Advance(ms) => self.now += ms,
            Op::Acquire(k, wait) => {
                if let Some(c) = self.pick(k, |cl| matches!(cl.s, State::Idle) && free(cl)) {
                    let deadline = self.local(c) + wait;
                    self.step(c, Event::Acquire { deadline });
                }
            }
            Op::Reply(k, kind) => {
                if let Some(c) = self.pick(k, |cl| !matches!(cl.req, Req::None)) {
                    self.reply(c, kind);
                }
            }
            Op::ServeRead(k) => {
                let store = self.store;
                if let Some(c) = self.pick(k, |cl| matches!(cl.req, Req::Read { snap: None, .. })) {
                    if let Req::Read { snap, .. } = &mut self.clients[c].req {
                        *snap = Some(store);
                    }
                }
            }
            Op::ServeWrite(n) => {
                if !self.net.is_empty() {
                    let i = n % self.net.len();
                    self.serve_write(i);
                }
            }
            Op::DropWrite(n) => {
                if !self.net.is_empty() {
                    let i = n % self.net.len();
                    self.net.remove(i);
                }
            }
            Op::Wake(k) => {
                if let Some(c) = self.pick(k, |cl| cl.sleep.is_some()) {
                    let t = self.clients[c].sleep.take().unwrap();
                    while self.local(c) < t {
                        self.now += 1;
                    }
                    self.step(c, Event::Wake);
                }
            }
            Op::Renew(k) => {
                if let Some(c) =
                    self.pick(k, |cl| matches!(cl.s, State::Holding { .. }) && free(cl))
                {
                    self.step(c, Event::Renew);
                }
            }
            Op::Release(k) => {
                // The driver hands the core a Release in Holding, or while a
                // heartbeat is out.
                let ok = |cl: &Client| match cl.s {
                    State::Holding { .. } => free(cl),
                    State::Renewing { release, .. } | State::RenewResolving { release, .. } => {
                        !release
                    }
                    _ => false,
                };
                if let Some(c) = self.pick(k, ok) {
                    self.step(c, Event::Release);
                }
            }
            Op::LoseHeartbeat(k) => {
                if let Some(c) =
                    self.pick(k, |cl| matches!(cl.s, State::Holding { .. }) && free(cl))
                {
                    self.step(c, Event::Renew);
                    if matches!(self.clients[c].req, Req::Cas { .. }) {
                        self.reply(c, 1);
                        if matches!(self.clients[c].req, Req::Read { .. }) {
                            self.reply(c, 0);
                        }
                    }
                }
            }
            Op::ServeOldest => {
                if !self.net.is_empty() {
                    self.serve_write(0);
                }
            }
            Op::Crash(k) => {
                if let Some(c) = self.pick(k, |cl| !matches!(cl.s, State::Idle)) {
                    // Anything in flight stays in the network.
                    let cl = &mut self.clients[c];
                    cl.s = State::Idle;
                    cl.req = Req::None;
                    cl.sleep = None;
                    self.trace.push(format!("t={} c{c} crashes", self.now));
                }
            }
        }
    }

    fn check(&self, op: &Op) {
        let valid: Vec<usize> = (0..CLIENTS)
            .filter(|&c| lock_core::is_valid(self.cfg, self.clients[c].s, self.local(c)))
            .collect();
        signature("P1: mutual exclusion");
        assert!(
            valid.len() <= 1,
            "P1: clients {valid:?} all judge their leases valid after {op:?}\n{}",
            self.trace.join("\n")
        );
        for &c in &valid {
            let f = lock_core::fence(self.clients[c].s).unwrap();
            signature("P1: a valid lease is the store's");
            let r = self.store;
            assert!(
                r.is_some_and(|r| r.owner == Self::owner(c) && r.fence == f && !r.released),
                "P1: client {c} judges fence {f} valid, but the store has {r:?}\n{}",
                self.trace.join("\n")
            );
        }
    }

    /// Everything stops; the network delivers or drops what is left; a fresh
    /// client with a perfect store takes the lock within the takeover bound.
    fn recover(&mut self) {
        signature("recovery");
        for cl in &mut self.clients {
            cl.s = State::Idle;
            cl.req = Req::None;
            cl.sleep = None;
        }
        self.net.clear();
        let fresh = State::Idle;
        let me = 99;
        let t0 = self.now;
        let deadline_local = t0 + 10 * self.cfg.lease;
        let (mut s, mut cmd) = lock_core::step(
            self.cfg,
            me,
            fresh,
            Event::Acquire {
                deadline: deadline_local,
            },
            self.now,
            1,
        );
        for i in 0..10_000u64 {
            let ev = match cmd {
                Command::Read => Event::ReadDone(self.store),
                Command::Cas { expect, new } => {
                    if lock_core::condition_holds(expect, self.store) {
                        self.store = Some(new);
                        Event::CasOk
                    } else {
                        Event::CasConflict(self.store)
                    }
                }
                Command::SleepUntil(t) => {
                    self.now = self.now.max(t);
                    Event::Wake
                }
                Command::Acquired { fence } => {
                    assert!(
                        fence > self.max_fence_handed,
                        "recovery: fence {fence} not above {}",
                        self.max_fence_handed
                    );
                    let took = self.now - t0;
                    let bound = self.cfg.lease + 2 * self.cfg.poll + 2 * RPC;
                    assert!(took <= bound, "recovery took {took} ms, bound {bound}");
                    return;
                }
                other => panic!("recovery: the fresh client ended with {other:?} after {i} steps"),
            };
            (s, cmd) = lock_core::step(self.cfg, me, s, ev, self.now, 2 + i);
        }
        panic!("recovery did not finish");
    }
}

fn run(rates: [i64; CLIENTS], ops: &[Op]) -> Stats {
    let mut w = World::new(rates);
    for op in ops {
        w.apply(op);
        w.check(op);
    }
    w.recover();
    w.stats
}

/// Ops, weighted toward what reaches the protocol's rare paths: answers
/// that never come (a write left in the network), and time passing. Built
/// from the derived generators of each variant, so a mutation keeps an op's
/// kind; a sequence shrinks by dropping ops.
fn ops() -> impl Gen<Value = Vec<Op>> {
    let k = || gens::int(0usize..=5);
    let op = gens::frequency(vec![
        (3, gens::int(0u64..=1_500).map(Op::Advance).boxed()),
        (
            2,
            (k(), gens::int(0u64..=4_000))
                .map(|(k, w)| Op::Acquire(k, w))
                .boxed(),
        ),
        // Reply: no answer (1) as often as all the others together.
        (
            6,
            (
                k(),
                gens::frequency(vec![
                    (4, gens::constant(1u8).boxed()),
                    (2, gens::constant(0u8).boxed()),
                    (1, gens::constant(2u8).boxed()),
                    (1, gens::constant(3u8).boxed()),
                    (1, gens::constant(4u8).boxed()),
                ]),
            )
                .map(|(k, kind)| Op::Reply(k, kind))
                .boxed(),
        ),
        (1, k().map(Op::ServeRead).boxed()),
        (2, gens::int(0usize..=7).map(Op::ServeWrite).boxed()),
        (1, gens::int(0usize..=7).map(Op::DropWrite).boxed()),
        (3, k().map(Op::Wake).boxed()),
        (2, k().map(Op::Renew).boxed()),
        (1, k().map(Op::Release).boxed()),
        (1, k().map(Op::Crash).boxed()),
        (2, k().map(Op::LoseHeartbeat).boxed()),
        (1, gens::constant(Op::ServeOldest).boxed()),
    ]);
    gens::vec(op).len(0..=120)
}

fn rate() -> impl Gen<Value = i64> {
    gens::pick_from(vec![-1_000i64, 0, 1_000])
}

#[test]
fn protocol_properties_hold_for_every_sequence() {
    let config = ephyra::Config::default()
        .tests(20_000)
        .failures(10)
        .name("protocol");
    let ops = if std::env::var("PROTOCOL_UNIFORM").is_ok() {
        gens::vec(ephyra::any::<Op>()).len(0..=120).boxed()
    } else {
        ops().boxed()
    };
    let all = std::sync::Mutex::new(BTreeSet::new());
    let zombies = std::sync::atomic::AtomicU64::new(0);
    let inputs = ((rate(), rate(), rate()), ops);
    let report = check(
        &config,
        inputs,
        |((a, b, c), ops): ((i64, i64, i64), Vec<Op>)| {
            let st = run([a, b, c], &ops);
            ephyra::target(
                st.transitions.len() as f64
                    + if st.two_zombies { 5.0 } else { 0.0 }
                    + (st.stale_acquired as f64).min(3.0)
                    + if st.untracked_own_write > 0 {
                        10.0
                    } else {
                        0.0
                    },
            );
            ephyra::classify(st.two_zombies, "two writes of one client in the network");
            ephyra::classify(
                st.late_applies > 0,
                "a write applied after its client stopped waiting",
            );
            ephyra::classify(st.stale_acquired > 0, "a dead out-of-order Acquired");
            ephyra::classify(
                st.untracked_own_write > 0,
                "a heartbeat met its session's untracked write",
            );
            zombies.fetch_add(st.late_applies, std::sync::atomic::Ordering::Relaxed);
            all.lock().unwrap().extend(st.transitions);
        },
    );
    let all = all.into_inner().unwrap();
    println!("{report}");
    println!("{} distinct core transitions reached:", all.len());
    for t in &all {
        println!("  {t}");
    }
    println!("late applies: {}", zombies.into_inner());
    report.assert_passed();
}

/// The finding, as a plain test. Client 1's acquisition write lands but
/// its answer is lost; it reads the record to learn the outcome, and that
/// read is served before client 0 (which waited out the lease) steals the
/// lock. Client 0 gets fence 2. Then client 1's read is answered, from the
/// earlier snapshot, and its core reports `Acquired` with fence 1: after
/// fence 2, but for a lease that is already dead. `acquire` returns `None`
/// for it (the dead-on-arrival check), so the API never hands it out.
#[test]
fn a_stale_resolving_read_reports_a_dead_out_of_order_acquired() {
    let ops = [
        Op::Acquire(0, 1000),
        Op::Acquire(0, 999),
        Op::Reply(3, 0),
        Op::ServeWrite(0),
        Op::Reply(0, 0),
        Op::Advance(1000),
        Op::Reply(0, 0),
        Op::ServeRead(0),
        Op::Wake(0),
        Op::Reply(0, 0),
        Op::Reply(0, 0),
    ];
    let mut w = World::new([0, -1_000, -1_000]);
    for op in &ops {
        w.apply(op);
        w.check(op);
    }
    assert_eq!(w.stats.stale_acquired, 1, "{}", w.trace.join("\n"));
    assert!(matches!(w.clients[1].s, State::Holding { fence: 1, .. }));
    assert!(matches!(w.clients[0].s, State::Holding { fence: 2, .. }));
    assert!(!lock_core::is_valid(w.cfg, w.clients[1].s, w.local(1)));
    w.recover();
}

/// Coverage-guided: keep inputs that reach new code in `lock_core`, and
/// mutate them. Needs the instrumented build (`run.sh coverage`).
#[cfg(feature = "coverage")]
#[test]
fn protocol_coverage_fuzz() {
    use ephyra::config::CoverageTarget;
    use ephyra::loops::{self, Fifo};
    let ms = std::env::var("FUZZ_MS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(120_000);
    let mut config = ephyra::Config::default()
        .failures(10)
        .name("protocol_fuzz")
        .budget(std::time::Duration::from_millis(ms));
    config.coverage.filter = "lock_core".into();
    // The holder's loss paths, and the waiter's view of a missing record.
    let lib = "crates/lock-core/src/lib.rs";
    for lines in [515..=549, 590..=622, 745..=756] {
        config
            .coverage
            .targets
            .push(CoverageTarget::new(lib, lines));
    }
    let inputs = ((rate(), rate(), rate()), ops());
    let mut run = ephyra::Run::new(
        &config,
        inputs,
        |((a, b, c), ops): ((i64, i64, i64), Vec<Op>)| {
            run([a, b, c], &ops);
        },
    );
    let mut pool = Fifo::with_energy(2_000);
    let fuel = std::env::var("FUZZ_FUEL")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(200_000);
    loops::fuzz(&mut run, &mut pool, fuel);
    let report = run.finish();
    println!("{report}");
    report.assert_passed();
}
