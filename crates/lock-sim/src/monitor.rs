//! Replays a traced simulation run through the Veil model, checking that
//! every step the run took is one the model allows.
//!
//! The model's transitions come from the Veil oracle
//! (verification/monitor/Oracle.lean, built by
//! scripts/build-veil-oracle.sh): Veil's executable extraction of
//! verification/veil/LockClient/Protocol.lean, the code `#model_check
//! compiled` runs. The monitor keeps one model state for the whole run,
//! with one model client per simulated client, and drives it through the
//! trace:
//!
//! - a core step of client `c` must be matched by zero, one or two of `c`'s
//!   model actions, as in `LockRefinement.step_sim`
//!   (verification/refinement/LockRefinement/Simulation.lean). Before the
//!   step, the core state and `c`'s model fields must be related by `R` and
//!   the event must be what the model's response slots hold (`E`); after
//!   it, `R` must relate the new states and the model must have sent what
//!   the core's command asks for (`CmdR`);
//! - the store executing a request is the model's `storeApply`,
//!   `applyZombie` or `storeRead`, and the model's lock record must equal
//!   the store's before and after;
//! - a crash or an abandoned session is the model's `crash`;
//! - simulated time is the model's `tick`.
//!
//! `R`, `E` and `CmdR` here are transcriptions of the definitions in
//! verification/refinement/LockRefinement/Relation.lean, not the proved
//! definitions themselves: the oracle cannot link the Aeneas library. Two
//! translations connect the run to the model. Model time is simulated time in
//! milliseconds, and a client's local time differs from it by a fixed offset
//! (checked at every step; it needs `RunOptions::true_clocks`). Nonces are
//! renamed: the model numbers writes 1, 2, 3, ... in the order they are
//! sent, and each random nonce gets the model's number when its write is sent.
//!
//! A replay stops at the first event it cannot match. A *divergence* is a
//! step the model does not allow under the refinement's hypotheses: a bug
//! in the core, the driver or the simulated store, or a broken hypothesis.
//! An *outside-model* stop is an environment behaviour the model's
//! environment cannot produce, such as a write landing after the model has
//! forgotten it. A fenced write the store applied is the model's
//! `fencedBegin`, which a write may reach after its session ended; one the
//! store rejected changed nothing and is skipped.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt;
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Stdio};
use std::time::Duration;

use lock_core::{Command, Event, Observation, Record, Sent, State};

use crate::TraceEvent;

/// The number of clients the oracle is built for (`LockMonitor.N`).
pub const CLIENTS: usize = 3;

/// The oracle binary: `LOCK_SIM_VEIL_ORACLE`, or where
/// scripts/build-veil-oracle.sh puts it.
pub fn oracle_path() -> PathBuf {
    match std::env::var_os("LOCK_SIM_VEIL_ORACLE") {
        Some(p) => PathBuf::from(p),
        None => {
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../target/veil-oracle/ModelCheckerMain")
        }
    }
}

// ------------------------------------------------------------------ model states

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Phase {
    Idle,
    Reading,
    Waiting,
    Acquiring,
    Holding,
    Releasing,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Slot {
    Empty,
    Inflight,
    Answered,
}

/// One client's fields in a model state, as the oracle prints them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModelClient {
    pub phase: Phase,
    pub holds: bool,
    pub stamp: u64,
    pub my_fence: u64,
    pub my_ver: u64,
    pub obs_valid: bool,
    pub obs_ver: u64,
    pub obs_rel: bool,
    pub obs_time: u64,
    pub pend_valid: bool,
    pub pend_nonce: u64,
    pub pend_send: u64,
    pub rq: Slot,
    pub rq_kind: String,
    pub rq_expect: u64,
    pub rq_fence: u64,
    pub rq_send: u64,
    pub rq_nonce: u64,
    pub rs_ok: bool,
    pub rs_mine: bool,
    pub rs_fence: u64,
    pub rs_ver: u64,
    pub rs_rel: bool,
    pub rs_writer: u64,
    pub zb: bool,
    pub zb_kind: String,
    pub zb_expect: u64,
    pub zb_fence: u64,
    pub zb_nonce: u64,
    pub rd: Slot,
    pub rd_send: u64,
    pub rd_mine: bool,
    pub rd_fence: u64,
    pub rd_ver: u64,
    pub rd_rel: bool,
    pub rd_writer: u64,
    pub fb: bool,
    pub fb_fence: u64,
}

/// A whole model state.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Model {
    pub now: u64,
    pub s_owner: usize,
    pub s_fence: u64,
    pub s_ver: u64,
    pub s_rel: bool,
    pub s_writer: u64,
    pub nonce_ctr: u64,
    pub res_fence: u64,
    pub res_bad: bool,
    pub fence_decreased: bool,
    pub lost_wrongly: bool,
    pub clients: Vec<ModelClient>,
}

const GLOBALS: usize = 11;
const PER_CLIENT: usize = 38;

fn parse_model(fields: &[&str]) -> Result<Model, String> {
    if fields.len() != GLOBALS + CLIENTS * PER_CLIENT {
        return Err(format!(
            "expected {} fields, got {}",
            GLOBALS + CLIENTS * PER_CLIENT,
            fields.len()
        ));
    }
    let mut it = fields.iter().copied();
    let mut next = || it.next().unwrap();
    fn n(s: &str) -> Result<u64, String> {
        s.parse().map_err(|_| format!("bad number {s}"))
    }
    fn b(s: &str) -> Result<bool, String> {
        match s {
            "0" => Ok(false),
            "1" => Ok(true),
            _ => Err(format!("bad bool {s}")),
        }
    }
    fn ph(s: &str) -> Result<Phase, String> {
        Ok(match s {
            "idle" => Phase::Idle,
            "reading" => Phase::Reading,
            "waiting" => Phase::Waiting,
            "acquiring" => Phase::Acquiring,
            "holding" => Phase::Holding,
            "releasing" => Phase::Releasing,
            _ => return Err(format!("bad phase {s}")),
        })
    }
    fn sl(s: &str) -> Result<Slot, String> {
        Ok(match s {
            "empty" => Slot::Empty,
            "inflight" => Slot::Inflight,
            "answered" => Slot::Answered,
            _ => return Err(format!("bad slot {s}")),
        })
    }
    let mut m = Model {
        now: n(next())?,
        s_owner: n(next())? as usize,
        s_fence: n(next())?,
        s_ver: n(next())?,
        s_rel: b(next())?,
        s_writer: n(next())?,
        nonce_ctr: n(next())?,
        res_fence: n(next())?,
        res_bad: b(next())?,
        fence_decreased: b(next())?,
        lost_wrongly: b(next())?,
        clients: vec![],
    };
    for _ in 0..CLIENTS {
        m.clients.push(ModelClient {
            phase: ph(next())?,
            holds: b(next())?,
            stamp: n(next())?,
            my_fence: n(next())?,
            my_ver: n(next())?,
            obs_valid: b(next())?,
            obs_ver: n(next())?,
            obs_rel: b(next())?,
            obs_time: n(next())?,
            pend_valid: b(next())?,
            pend_nonce: n(next())?,
            pend_send: n(next())?,
            rq: sl(next())?,
            rq_kind: next().to_string(),
            rq_expect: n(next())?,
            rq_fence: n(next())?,
            rq_send: n(next())?,
            rq_nonce: n(next())?,
            rs_ok: b(next())?,
            rs_mine: b(next())?,
            rs_fence: n(next())?,
            rs_ver: n(next())?,
            rs_rel: b(next())?,
            rs_writer: n(next())?,
            zb: b(next())?,
            zb_kind: next().to_string(),
            zb_expect: n(next())?,
            zb_fence: n(next())?,
            zb_nonce: n(next())?,
            rd: sl(next())?,
            rd_send: n(next())?,
            rd_mine: b(next())?,
            rd_fence: n(next())?,
            rd_ver: n(next())?,
            rd_rel: b(next())?,
            rd_writer: n(next())?,
            fb: b(next())?,
            fb_fence: n(next())?,
        });
    }
    Ok(m)
}

// ------------------------------------------------------------------ the oracle process

/// The oracle's answer to a list of labels.
pub enum Reply {
    State(Model),
    /// Label `index` did not execute: `why` is `disabled`, `assert` or
    /// `nondet`.
    Failed {
        index: usize,
        why: String,
    },
}

/// A running oracle.
pub struct VeilOracle {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
}

impl VeilOracle {
    pub fn spawn(path: &Path) -> std::io::Result<VeilOracle> {
        let mut child = std::process::Command::new(path)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()?;
        let stdin = child.stdin.take().unwrap();
        let stdout = BufReader::new(child.stdout.take().unwrap());
        Ok(VeilOracle {
            child,
            stdin,
            stdout,
        })
    }

    fn ask(&mut self, line: &str) -> Reply {
        writeln!(self.stdin, "{line}").expect("write to the Veil oracle");
        self.stdin.flush().expect("flush the Veil oracle");
        let mut out = String::new();
        self.stdout
            .read_line(&mut out)
            .expect("read from the Veil oracle");
        let fields: Vec<&str> = out.split_whitespace().collect();
        match fields.first() {
            Some(&"S") => match parse_model(&fields[1..]) {
                Ok(m) => Reply::State(m),
                Err(e) => {
                    panic!("the Veil oracle printed a state this monitor cannot read ({e}): {out}")
                }
            },
            Some(&"F") => Reply::Failed {
                index: fields.get(1).and_then(|s| s.parse().ok()).unwrap_or(0),
                why: fields.get(2).unwrap_or(&"?").to_string(),
            },
            _ => panic!("the Veil oracle did not understand `{line}`: {out}"),
        }
    }

    pub fn init(&mut self, hold_max: u64, wait_min: u64) -> Model {
        match self.ask(&format!("init {hold_max} {wait_min}")) {
            Reply::State(m) => m,
            Reply::Failed { .. } => panic!("the model has no initial state with sOwner = 0"),
        }
    }

    pub fn tick(&mut self, k: u64) -> Reply {
        self.ask(&format!("tick {k}"))
    }

    /// Runs `labels` and commits the result if all of them execute.
    pub fn run(&mut self, labels: &[String]) -> Reply {
        self.ask(&format!("run {}", labels.join(";")))
    }

    /// Runs `labels` without committing.
    pub fn peek(&mut self, labels: &[String]) -> Reply {
        self.ask(&format!("peek {}", labels.join(";")))
    }
}

impl Drop for VeilOracle {
    fn drop(&mut self) {
        let _ = writeln!(self.stdin, "quit");
        let _ = self.stdin.flush();
        let _ = self.child.wait();
    }
}

// ------------------------------------------------------------------ translation

/// How the run's values map onto the model's.
#[derive(Default)]
struct Tx {
    /// Each random nonce's model number.
    nonces: HashMap<u64, u64>,
    /// Owner id to model client.
    clients: HashMap<u64, usize>,
}

impl Tx {
    fn nonce(&self, n: u64) -> Result<u64, String> {
        self.nonces
            .get(&n)
            .copied()
            .ok_or_else(|| format!("nonce {n} was never sent by a core step"))
    }

    fn client(&self, owner: u64) -> Result<usize, String> {
        self.clients
            .get(&owner)
            .copied()
            .ok_or_else(|| format!("owner {owner} is not a model client"))
    }
}

/// A local time as model time.
fn mt(t: u64, offset: u64) -> u64 {
    t + offset
}

macro_rules! req {
    ($cond:expr, $($msg:tt)*) => {
        if !$cond {
            return Err(format!($($msg)*));
        }
    };
}

fn ver_n(v: Option<u64>) -> u64 {
    v.unwrap_or(0)
}

/// `ObsR`.
fn obs_r(o: Option<Observation>, v: &ModelClient, off: u64) -> Result<(), String> {
    match o {
        None => {
            req!(!v.obs_valid, "core has no observation, model has one");
        }
        Some(p) => {
            req!(v.obs_valid, "core has an observation, model has none");
            req!(
                v.obs_ver == ver_n(p.version),
                "observed version: core {:?}, model {}",
                p.version,
                v.obs_ver
            );
            req!(
                v.obs_rel == p.released,
                "observed released: core {}, model {}",
                p.released,
                v.obs_rel
            );
            req!(
                v.obs_time == mt(p.at, off),
                "observation time: core {} (model time {}), model {}",
                p.at,
                mt(p.at, off),
                v.obs_time
            );
            req!(
                p.version.is_none_or(|x| x >= 1),
                "observed version {:?} below 1",
                p.version
            );
        }
    }
    Ok(())
}

/// `PendR`.
fn pend_r(p: Option<Sent>, v: &ModelClient, off: u64, tx: &Tx) -> Result<(), String> {
    match p {
        None => {
            req!(!v.pend_valid, "core has no pending write, model has one");
        }
        Some(q) => {
            req!(v.pend_valid, "core has a pending write, model has none");
            req!(
                v.pend_nonce == tx.nonce(q.nonce)?,
                "pending nonce: core {} (model {}), model {}",
                q.nonce,
                tx.nonce(q.nonce)?,
                v.pend_nonce
            );
            req!(
                v.pend_send == mt(q.at, off),
                "pending send time: core {} (model time {}), model {}",
                q.at,
                mt(q.at, off),
                v.pend_send
            );
            req!(q.nonce >= 1, "pending nonce 0");
        }
    }
    Ok(())
}

/// The current write's fields, shared by `Writing`, `Resolving`, `Renewing`
/// and `RenewResolving`.
fn cur_r(cur: Sent, v: &ModelClient, off: u64, tx: &Tx) -> Result<(), String> {
    req!(
        v.rq_send == mt(cur.at, off),
        "request send time: core {} (model time {}), model {}",
        cur.at,
        mt(cur.at, off),
        v.rq_send
    );
    req!(
        v.rq_nonce == tx.nonce(cur.nonce)?,
        "request nonce: core {} (model {}), model {}",
        cur.nonce,
        tx.nonce(cur.nonce)?,
        v.rq_nonce
    );
    req!(cur.nonce >= 1, "request nonce 0");
    Ok(())
}

/// The holder's fields, shared by `Holding`, `Renewing` and
/// `RenewResolving`.
fn held_r(f: u64, ver: u64, l: u64, v: &ModelClient, off: u64) -> Result<(), String> {
    req!(
        v.phase == Phase::Holding,
        "phase: core holds, model {:?}",
        v.phase
    );
    req!(v.holds, "model does not hold");
    req!(v.my_fence == f, "fence: core {f}, model {}", v.my_fence);
    req!(v.my_ver == ver, "version: core {ver}, model {}", v.my_ver);
    req!(
        v.stamp == mt(l, off),
        "lease start: core {l} (model time {}), model {}",
        mt(l, off),
        v.stamp
    );
    Ok(())
}

/// `R`: the core state and one model client describe the same client.
fn r_check(rs: &State, v: &ModelClient, off: u64, tx: &Tx) -> Result<(), String> {
    match *rs {
        State::Idle => {
            req!(
                v.phase == Phase::Idle,
                "phase: core Idle, model {:?}",
                v.phase
            );
            req!(
                v.rq == Slot::Empty,
                "request slot: core Idle, model {:?}",
                v.rq
            );
            req!(
                v.rd == Slot::Empty,
                "read slot: core Idle, model {:?}",
                v.rd
            );
            req!(!v.obs_valid, "core Idle, model has an observation");
            req!(!v.pend_valid, "core Idle, model has a pending write");
            req!(!v.holds, "core Idle, model holds");
        }
        State::Reading { prev, pending, .. } => {
            req!(
                v.phase == Phase::Reading,
                "phase: core Reading, model {:?}",
                v.phase
            );
            req!(
                v.rq == Slot::Empty,
                "request slot: core Reading, model {:?}",
                v.rq
            );
            req!(v.rd != Slot::Empty, "read slot: core Reading, model empty");
            obs_r(prev, v, off)?;
            pend_r(pending, v, off, tx)?;
            req!(!v.holds, "core Reading, model holds");
        }
        State::Waiting { obs, pending, .. } => {
            req!(
                v.phase == Phase::Waiting,
                "phase: core Waiting, model {:?}",
                v.phase
            );
            req!(
                v.rq == Slot::Empty,
                "request slot: core Waiting, model {:?}",
                v.rq
            );
            req!(
                v.rd == Slot::Empty,
                "read slot: core Waiting, model {:?}",
                v.rd
            );
            obs_r(Some(obs), v, off)?;
            pend_r(pending, v, off, tx)?;
            req!(!v.holds, "core Waiting, model holds");
        }
        State::Writing {
            fence,
            cur,
            pending,
            ..
        } => {
            req!(
                v.phase == Phase::Acquiring,
                "phase: core Writing, model {:?}",
                v.phase
            );
            req!(
                v.rq != Slot::Empty,
                "request slot: core Writing, model empty"
            );
            req!(
                v.rd == Slot::Empty,
                "read slot: core Writing, model {:?}",
                v.rd
            );
            req!(
                v.rq_expect + 1 == fence,
                "expected version: core fence {fence}, model expects {}",
                v.rq_expect
            );
            req!(
                v.rq_fence == fence,
                "request fence: core {fence}, model {}",
                v.rq_fence
            );
            cur_r(cur, v, off, tx)?;
            req!(!v.obs_valid, "core Writing, model has an observation");
            pend_r(pending, v, off, tx)?;
            req!(!v.holds, "core Writing, model holds");
        }
        State::Resolving {
            fence,
            cur,
            pending,
            ..
        } => {
            req!(
                v.phase == Phase::Acquiring,
                "phase: core Resolving, model {:?}",
                v.phase
            );
            req!(
                v.rq == Slot::Empty,
                "request slot: core Resolving, model {:?}",
                v.rq
            );
            req!(
                v.rd != Slot::Empty,
                "read slot: core Resolving, model empty"
            );
            req!(
                v.rq_fence == fence,
                "request fence: core {fence}, model {}",
                v.rq_fence
            );
            cur_r(cur, v, off, tx)?;
            req!(!v.obs_valid, "core Resolving, model has an observation");
            pend_r(pending, v, off, tx)?;
            req!(!v.holds, "core Resolving, model holds");
        }
        State::Holding {
            fence,
            version,
            lease_start,
            pending,
        } => {
            held_r(fence, version, lease_start, v, off)?;
            req!(
                v.rq == Slot::Empty,
                "request slot: core Holding, model {:?}",
                v.rq
            );
            req!(
                v.rd == Slot::Empty,
                "read slot: core Holding, model {:?}",
                v.rd
            );
            req!(!v.obs_valid, "core Holding, model has an observation");
            pend_r(pending, v, off, tx)?;
        }
        State::Renewing {
            fence,
            version,
            lease_start,
            cur,
            pending,
            ..
        } => {
            held_r(fence, version, lease_start, v, off)?;
            req!(
                v.rq != Slot::Empty,
                "request slot: core Renewing, model empty"
            );
            req!(
                v.rd == Slot::Empty,
                "read slot: core Renewing, model {:?}",
                v.rd
            );
            req!(
                v.rq_expect == version,
                "expected version: core {version}, model {}",
                v.rq_expect
            );
            cur_r(cur, v, off, tx)?;
            req!(version < u64::MAX, "version at u64::MAX");
            req!(!v.obs_valid, "core Renewing, model has an observation");
            pend_r(pending, v, off, tx)?;
        }
        State::RenewResolving {
            fence,
            version,
            lease_start,
            cur,
            pending,
            ..
        } => {
            held_r(fence, version, lease_start, v, off)?;
            req!(
                v.rq == Slot::Empty,
                "request slot: core RenewResolving, model {:?}",
                v.rq
            );
            req!(
                v.rd != Slot::Empty,
                "read slot: core RenewResolving, model empty"
            );
            cur_r(cur, v, off, tx)?;
            req!(
                !v.obs_valid,
                "core RenewResolving, model has an observation"
            );
            pend_r(pending, v, off, tx)?;
        }
        State::Releasing => {
            req!(
                v.phase == Phase::Releasing,
                "phase: core Releasing, model {:?}",
                v.phase
            );
            req!(
                v.rq != Slot::Empty,
                "request slot: core Releasing, model empty"
            );
            req!(
                v.rd == Slot::Empty,
                "read slot: core Releasing, model {:?}",
                v.rd
            );
            req!(!v.holds, "core Releasing, model holds");
            req!(!v.obs_valid, "core Releasing, model has an observation");
            req!(!v.pend_valid, "core Releasing, model has a pending write");
        }
    }
    Ok(())
}

/// `RecR`: a response slot holds record `r`, as client `me` sees it.
#[allow(clippy::too_many_arguments)]
fn rec_r(
    me: u64,
    r: Option<Record>,
    mine: bool,
    fence: u64,
    ver: u64,
    rel: bool,
    writer: u64,
    tx: &Tx,
) -> Result<(), String> {
    match r {
        None => {
            req!(
                ver == 0 && rel,
                "core saw no record, model saw version {ver}, released {rel}"
            );
        }
        Some(x) => {
            req!(
                mine == (x.owner == me),
                "owner: core saw {}, model mine = {mine}",
                x.owner
            );
            req!(
                fence == x.fence,
                "fence: core saw {}, model {fence}",
                x.fence
            );
            req!(
                ver == x.version,
                "version: core saw {}, model {ver}",
                x.version
            );
            req!(
                rel == x.released,
                "released: core saw {}, model {rel}",
                x.released
            );
            req!(
                writer == tx.nonce(x.writer)?,
                "writer: core saw {} (model {}), model {writer}",
                x.writer,
                tx.nonce(x.writer)?
            );
            req!(x.version >= 1, "record version 0");
        }
    }
    Ok(())
}

/// `E`: the event is what the model's response slots hold.
fn e_check(me: u64, ev: &Event, v: &ModelClient, tx: &Tx) -> Result<(), String> {
    match *ev {
        Event::ReadDone(r) => {
            req!(
                v.rd == Slot::Answered,
                "ReadDone, but the model's read is {:?}",
                v.rd
            );
            rec_r(
                me,
                r,
                v.rd_mine,
                v.rd_fence,
                v.rd_ver,
                v.rd_rel,
                v.rd_writer,
                tx,
            )?;
        }
        Event::ReadFailed => {
            req!(v.rd != Slot::Empty, "ReadFailed, but the model has no read");
        }
        Event::CasOk => {
            req!(
                v.rq == Slot::Answered,
                "CasOk, but the model's write is {:?}",
                v.rq
            );
            req!(v.rs_ok, "CasOk, but the model's write failed its condition");
        }
        Event::CasConflict(r) => {
            req!(
                v.rq == Slot::Answered,
                "CasConflict, but the model's write is {:?}",
                v.rq
            );
            req!(!v.rs_ok, "CasConflict, but the model's write succeeded");
            rec_r(
                me,
                r,
                v.rs_mine,
                v.rs_fence,
                v.rs_ver,
                v.rs_rel,
                v.rs_writer,
                tx,
            )?;
        }
        Event::CasUnknown | Event::Wake | Event::Acquire { .. } | Event::Renew | Event::Release => {
        }
    }
    Ok(())
}

/// `CmdR`: the model client sent what the command asks for, at `now`.
fn cmd_check(cmd: &Command, v: &ModelClient, now: u64, tx: &Tx) -> Result<(), String> {
    match *cmd {
        Command::Read => {
            req!(
                v.rd == Slot::Inflight,
                "Read, but the model's read is {:?}",
                v.rd
            );
            req!(
                v.rd_send == now,
                "Read at {now}, model sent at {}",
                v.rd_send
            );
        }
        Command::Cas { expect, new } => {
            req!(
                v.rq == Slot::Inflight,
                "Cas, but the model's write is {:?}",
                v.rq
            );
            req!(
                v.rq_expect == ver_n(expect),
                "Cas expects {expect:?}, model {}",
                v.rq_expect
            );
            req!(
                v.rq_fence == new.fence,
                "Cas fence {}, model {}",
                new.fence,
                v.rq_fence
            );
            req!(
                v.rq_nonce == tx.nonce(new.writer)?,
                "Cas nonce {} (model {}), model {}",
                new.writer,
                tx.nonce(new.writer)?,
                v.rq_nonce
            );
            req!(
                v.rq_send == now,
                "Cas at {now}, model sent at {}",
                v.rq_send
            );
            req!(
                new.released == (v.rq_kind == "rel"),
                "Cas writes released {}, model's write is {}",
                new.released,
                v.rq_kind
            );
        }
        Command::Acquired { fence } => {
            req!(
                v.holds && v.my_fence == fence,
                "Acquired fence {fence}, model holds {} fence {}",
                v.holds,
                v.my_fence
            );
        }
        Command::NotAcquired
        | Command::Lost
        | Command::Released
        | Command::NotReleased
        | Command::Expired => {
            req!(v.phase == Phase::Idle, "{cmd:?}, model phase {:?}", v.phase);
        }
        Command::Nothing | Command::SleepUntil(_) => {}
    }
    Ok(())
}

/// The model's lock record is the store's.
fn store_check(m: &Model, r: Option<Record>, tx: &Tx) -> Result<(), String> {
    match r {
        None => {
            req!(
                m.s_ver == 0 && m.s_rel,
                "store has no record, model has version {} released {}",
                m.s_ver,
                m.s_rel
            );
        }
        Some(x) => {
            req!(
                m.s_ver == x.version,
                "store version {}, model {}",
                x.version,
                m.s_ver
            );
            req!(
                m.s_fence == x.fence,
                "store fence {}, model {}",
                x.fence,
                m.s_fence
            );
            req!(
                m.s_rel == x.released,
                "store released {}, model {}",
                x.released,
                m.s_rel
            );
            req!(
                m.s_owner == tx.client(x.owner)?,
                "store owner {} (client {}), model client {}",
                x.owner,
                tx.client(x.owner)?,
                m.s_owner
            );
            req!(
                m.s_writer == tx.nonce(x.writer)?,
                "store writer {} (model {}), model {}",
                x.writer,
                tx.nonce(x.writer)?,
                m.s_writer
            );
        }
    }
    Ok(())
}

/// The model action sequences that can match a core step from `s` on
/// `ev`: the cases of `step_sim` (docs/refinement.md, "How the steps
/// correspond"). The step's result picks one.
fn candidates(s: &State, ev: &Event) -> &'static [&'static [&'static str]] {
    use Event as E;
    use State as S;
    match (s, ev) {
        (S::Idle, E::Acquire { .. }) => &[&["startAcquire"], &[]],
        (S::Reading { .. }, E::ReadDone(_)) => &[
            &["recvAcquireRead"],
            &["recvAcquireRead", "sendAcquire"],
            &["recvAcquireRead", "giveUp"],
        ],
        (S::Reading { .. } | S::Resolving { .. }, E::ReadFailed) => &[&["retryRead"], &["giveUp"]],
        (S::Waiting { .. }, E::Wake) => &[&["sendAcquire"], &["giveUp"], &["poll"], &[]],
        (S::Writing { .. }, E::CasOk) => &[&["recvAcquire"]],
        (S::Writing { .. }, E::CasConflict(_)) => &[
            &["recvAcquire"],
            &["recvAcquire", "sendAcquire"],
            &["recvAcquire", "giveUp"],
        ],
        (S::Writing { .. }, E::CasUnknown) => &[&["acquireTimeout"], &["giveUp"]],
        (S::Resolving { .. }, E::ReadDone(_)) => &[
            &["recvAcquireResolve"],
            &["recvAcquireResolve", "sendAcquire"],
            &["recvAcquireResolve", "giveUp"],
        ],
        (S::Holding { .. }, E::Renew) => &[&["sendHeartbeat"], &[]],
        (S::Holding { .. }, E::Release) => &[&["sendRelease"], &[]],
        (S::Renewing { .. }, E::CasOk | E::CasConflict(_)) => {
            &[&["recvHeartbeat"], &["recvHeartbeat", "sendRelease"]]
        }
        (S::Renewing { .. }, E::CasUnknown) => &[&["heartbeatTimeout"], &["crash"]],
        (S::RenewResolving { .. }, E::ReadDone(_)) => &[
            &["recvHeartbeatResolve"],
            &["recvHeartbeatResolve", "sendRelease"],
        ],
        (S::RenewResolving { .. }, E::ReadFailed) => &[&["retryRead"], &["crash"]],
        (S::Releasing, E::CasOk | E::CasConflict(_) | E::CasUnknown) => &[&["finishRelease"]],
        _ => &[&[]],
    }
}

// ------------------------------------------------------------------ relation samples

/// Evaluations of `R`, `E` and `CmdR` with this monitor's verdicts, written
/// in the model's terms (times with the clock offset added, nonces renamed)
/// for verification/monitor/RelationCheck.lean. That file evaluates the
/// definitions in LockRefinement/Relation.lean on each sample and requires
/// the same verdict, which checks the transcription above against the
/// proved definitions.
///
/// Every evaluation the replay makes is a candidate sample. Beside each one,
/// the model view is changed in one field at a time, for every field the
/// relations read, and each variant is a sample too: a clause missing from
/// the transcription, or comparing the wrong field, then shows as a
/// disagreement. To keep the file small, at most `per_shape` evaluations
/// are kept per relation, core state or event or command constructor, and
/// verdict.
pub struct Samples {
    pub lines: Vec<String>,
    per_shape: usize,
    shapes: HashMap<String, usize>,
}

impl Samples {
    pub fn new(per_shape: usize) -> Samples {
        Samples {
            lines: vec![],
            per_shape,
            shapes: HashMap::new(),
        }
    }

    /// True if another sample of `shape` is wanted, and counts it.
    fn want(&mut self, shape: String) -> bool {
        let n = self.shapes.entry(shape).or_default();
        *n += 1;
        *n <= self.per_shape
    }
}

fn ctor(x: impl fmt::Debug) -> String {
    let s = format!("{x:?}");
    s.split([' ', '{', '(']).next().unwrap_or("").to_string()
}

fn b01(x: bool) -> &'static str {
    if x {
        "1"
    } else {
        "0"
    }
}

fn opt_s<T>(o: Option<T>, f: impl Fn(T) -> Option<String>) -> Option<String> {
    match o {
        None => Some("N".into()),
        Some(x) => Some(format!("S {}", f(x)?)),
    }
}

fn ser_sent(s: Sent, off: u64, tx: &Tx) -> Option<String> {
    Some(format!("{} {}", tx.nonce(s.nonce).ok()?, s.at + off))
}

fn ser_obs(o: Observation, off: u64) -> String {
    let v = opt_s(o.version, |v| Some(v.to_string())).unwrap();
    format!("{v} {} {}", b01(o.released), o.at + off)
}

fn ser_rec(r: Record, tx: &Tx) -> Option<String> {
    Some(format!(
        "{} {} {} {} {}",
        r.owner,
        r.fence,
        r.version,
        b01(r.released),
        tx.nonce(r.writer).ok()?
    ))
}

fn ser_state(s: &State, off: u64, tx: &Tx) -> Option<String> {
    let t = |x: u64| x.saturating_add(off);
    let pend = |p: Option<Sent>| opt_s(p, |q| ser_sent(q, off, tx));
    Some(match *s {
        State::Idle => "Idle".into(),
        State::Reading {
            deadline,
            prev,
            pending,
        } => format!(
            "Reading {} {} {}",
            t(deadline),
            opt_s(prev, |o| Some(ser_obs(o, off)))?,
            pend(pending)?
        ),
        State::Waiting {
            deadline,
            obs,
            pending,
        } => {
            format!(
                "Waiting {} {} {}",
                t(deadline),
                ser_obs(obs, off),
                pend(pending)?
            )
        }
        State::Writing {
            deadline,
            fence,
            cur,
            pending,
        } => format!(
            "Writing {} {fence} {} {}",
            t(deadline),
            ser_sent(cur, off, tx)?,
            pend(pending)?
        ),
        State::Resolving {
            deadline,
            fence,
            cur,
            pending,
        } => format!(
            "Resolving {} {fence} {} {}",
            t(deadline),
            ser_sent(cur, off, tx)?,
            pend(pending)?
        ),
        State::Holding {
            fence,
            version,
            lease_start,
            pending,
        } => {
            format!(
                "Holding {fence} {version} {} {}",
                lease_start + off,
                pend(pending)?
            )
        }
        State::Renewing {
            fence,
            version,
            lease_start,
            cur,
            pending,
            release,
        } => format!(
            "Renewing {fence} {version} {} {} {} {}",
            lease_start + off,
            ser_sent(cur, off, tx)?,
            pend(pending)?,
            b01(release)
        ),
        State::RenewResolving {
            fence,
            version,
            lease_start,
            cur,
            pending,
            release,
        } => format!(
            "RenewResolving {fence} {version} {} {} {} {}",
            lease_start + off,
            ser_sent(cur, off, tx)?,
            pend(pending)?,
            b01(release)
        ),
        State::Releasing => "Releasing".into(),
    })
}

fn ser_event(ev: &Event, off: u64, tx: &Tx) -> Option<String> {
    let rec = |r: Option<Record>| opt_s(r, |x| ser_rec(x, tx));
    Some(match *ev {
        Event::Acquire { deadline } => format!("Acquire {}", deadline.saturating_add(off)),
        Event::ReadDone(r) => format!("ReadDone {}", rec(r)?),
        Event::ReadFailed => "ReadFailed".into(),
        Event::CasOk => "CasOk".into(),
        Event::CasConflict(r) => format!("CasConflict {}", rec(r)?),
        Event::CasUnknown => "CasUnknown".into(),
        Event::Wake => "Wake".into(),
        Event::Renew => "Renew".into(),
        Event::Release => "Release".into(),
    })
}

fn ser_cmd(cmd: &Command, off: u64, tx: &Tx) -> Option<String> {
    Some(match *cmd {
        Command::Nothing => "Nothing".into(),
        Command::Read => "Read".into(),
        Command::Cas { expect, new } => format!(
            "Cas {} {}",
            opt_s(expect, |v| Some(v.to_string()))?,
            ser_rec(new, tx)?
        ),
        Command::SleepUntil(t) => format!("SleepUntil {}", t.saturating_add(off)),
        Command::Acquired { fence } => format!("Acquired {fence}"),
        Command::NotAcquired => "NotAcquired".into(),
        Command::Lost => "Lost".into(),
        Command::Released => "Released".into(),
        Command::NotReleased => "NotReleased".into(),
        Command::Expired => "Expired".into(),
    })
}

fn phase_s(p: Phase) -> &'static str {
    match p {
        Phase::Idle => "idle",
        Phase::Reading => "reading",
        Phase::Waiting => "waiting",
        Phase::Acquiring => "acquiring",
        Phase::Holding => "holding",
        Phase::Releasing => "releasing",
    }
}

fn slot_s(s: Slot) -> &'static str {
    match s {
        Slot::Empty => "empty",
        Slot::Inflight => "inflight",
        Slot::Answered => "answered",
    }
}

/// The fields of `LockRefinement.View`, in its order.
fn ser_view(v: &ModelClient) -> String {
    let n = |x: u64| x.to_string();
    [
        phase_s(v.phase).to_string(),
        b01(v.holds).into(),
        n(v.stamp),
        n(v.my_fence),
        n(v.my_ver),
        b01(v.obs_valid).into(),
        n(v.obs_ver),
        b01(v.obs_rel).into(),
        n(v.obs_time),
        b01(v.pend_valid).into(),
        n(v.pend_nonce),
        n(v.pend_send),
        slot_s(v.rq).into(),
        v.rq_kind.clone(),
        n(v.rq_expect),
        n(v.rq_fence),
        n(v.rq_send),
        n(v.rq_nonce),
        b01(v.rs_ok).into(),
        b01(v.rs_mine).into(),
        n(v.rs_fence),
        n(v.rs_ver),
        b01(v.rs_rel).into(),
        n(v.rs_writer),
        slot_s(v.rd).into(),
        n(v.rd_send),
        b01(v.rd_mine).into(),
        n(v.rd_fence),
        n(v.rd_ver),
        b01(v.rd_rel).into(),
        n(v.rd_writer),
    ]
    .join(" ")
}

/// The view with one field changed, for every field of `View`.
fn perturbations(v: &ModelClient) -> Vec<ModelClient> {
    fn next_phase(p: Phase) -> Phase {
        match p {
            Phase::Idle => Phase::Reading,
            Phase::Reading => Phase::Waiting,
            Phase::Waiting => Phase::Acquiring,
            Phase::Acquiring => Phase::Holding,
            Phase::Holding => Phase::Releasing,
            Phase::Releasing => Phase::Idle,
        }
    }
    fn next_slot(s: Slot) -> Slot {
        match s {
            Slot::Empty => Slot::Inflight,
            Slot::Inflight => Slot::Answered,
            Slot::Answered => Slot::Empty,
        }
    }
    type F = fn(&mut ModelClient);
    let fs: &[F] = &[
        |v| v.phase = next_phase(v.phase),
        |v| v.holds = !v.holds,
        |v| v.stamp += 1,
        |v| v.my_fence += 1,
        |v| v.my_ver += 1,
        |v| v.obs_valid = !v.obs_valid,
        |v| v.obs_ver += 1,
        |v| v.obs_rel = !v.obs_rel,
        |v| v.obs_time += 1,
        |v| v.pend_valid = !v.pend_valid,
        |v| v.pend_nonce += 1,
        |v| v.pend_send += 1,
        |v| v.rq = next_slot(v.rq),
        |v| {
            v.rq_kind = if v.rq_kind == "acq" {
                "hb".into()
            } else {
                "acq".into()
            }
        },
        |v| v.rq_expect += 1,
        |v| v.rq_fence += 1,
        |v| v.rq_send += 1,
        |v| v.rq_nonce += 1,
        |v| v.rs_ok = !v.rs_ok,
        |v| v.rs_mine = !v.rs_mine,
        |v| v.rs_fence += 1,
        |v| v.rs_ver += 1,
        |v| v.rs_rel = !v.rs_rel,
        |v| v.rs_writer += 1,
        |v| v.rd = next_slot(v.rd),
        |v| v.rd_send += 1,
        |v| v.rd_mine = !v.rd_mine,
        |v| v.rd_fence += 1,
        |v| v.rd_ver += 1,
        |v| v.rd_rel = !v.rd_rel,
        |v| v.rd_writer += 1,
    ];
    fs.iter()
        .map(|f| {
            let mut w = v.clone();
            f(&mut w);
            w
        })
        .collect()
}

/// What a sample evaluates.
enum Rel<'a> {
    R(&'a State),
    E(u64, &'a Event),
    C(u64, &'a Command),
}

impl Samples {
    /// Records an evaluation of `rel` on view `v`, and its one-field
    /// variants, if its shape is still wanted.
    fn record(&mut self, rel: Rel, v: &ModelClient, off: u64, tx: &Tx) {
        let verdict = |w: &ModelClient| match rel {
            Rel::R(s) => r_check(s, w, off, tx).is_ok(),
            Rel::E(me, ev) => e_check(me, ev, w, tx).is_ok(),
            Rel::C(now, cmd) => cmd_check(cmd, w, now, tx).is_ok(),
        };
        let (shape, head) = match rel {
            Rel::R(s) => (
                format!("R {}", ctor(s)),
                ser_state(s, off, tx).map(|x| format!("R {x}")),
            ),
            Rel::E(me, ev) => (
                format!("E {}", ctor(ev)),
                ser_event(ev, off, tx).map(|x| format!("E {me} {x}")),
            ),
            Rel::C(now, cmd) => (
                format!("C {}", ctor(cmd)),
                ser_cmd(cmd, off, tx).map(|x| format!("C {now} {x}")),
            ),
        };
        let Some(head) = head else { return };
        if !self.want(format!("{shape} {}", verdict(v))) {
            return;
        }
        for w in std::iter::once(v.clone()).chain(perturbations(v)) {
            self.lines
                .push(format!("{} {head} | {}", b01(verdict(&w)), ser_view(&w)));
        }
    }
}

// ------------------------------------------------------------------ the replay

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StopKind {
    /// The run did something the model does not allow.
    Divergence,
    /// The run's environment did something the model's cannot.
    OutsideModel,
}

#[derive(Clone, Debug)]
pub struct Stop {
    pub kind: StopKind,
    /// Index of the event in the trace.
    pub index: usize,
    pub at: Duration,
    pub event: String,
    pub what: String,
}

#[derive(Debug, Default)]
pub struct MonitorReport {
    /// Events in the trace, and how many were replayed before any stop.
    pub events: usize,
    pub replayed: usize,
    pub core_steps: u64,
    /// Steps where more than one candidate matched (the first is taken).
    pub ambiguous_steps: u64,
    pub ticks: u64,
    /// Model actions run, by name (not counting `tick`).
    pub actions: BTreeMap<String, u64>,
    /// Reads the store executed whose reply never arrived: no model action.
    pub undelivered_reads: u64,
    /// Writes the model no longer tracked that landed and failed their
    /// condition, so changed nothing: skipped.
    pub untracked_rejected_writes: u64,
    /// Crashes inferred when a new session started from a core that was not
    /// idle (a holder task that stopped on a store error, say).
    pub late_crashes: u64,
    /// Fenced writes the store applied, each replayed as `fencedBegin`, and
    /// those it rejected (nothing to replay). `fenced_after_session` counts
    /// the applied ones that landed after their session had ended in the
    /// model (released, lost, crashed or abandoned).
    pub fenced_replayed: u64,
    pub fenced_rejected: u64,
    pub fenced_after_session: u64,
    /// Model states, after an event, in which two clients' leases were
    /// valid by the model's own `valid` predicate (P1 in the model).
    pub model_mutex_violations: u64,
    /// The model's other safety properties, by the ghost flag each is
    /// stated over: `fence_monotonic` (P2, `fenceDecreased`),
    /// `fenced_ordered` (P3, `resBad`) and `no_spurious_loss` (P5,
    /// `lostWrongly`). The flags never reset, so each is reported once,
    /// with the index of the event that set it.
    pub model_property_violations: Vec<(String, usize)>,
    pub stop: Option<Stop>,
}

impl MonitorReport {
    pub fn diverged(&self) -> bool {
        matches!(&self.stop, Some(s) if s.kind == StopKind::Divergence)
    }
}

impl fmt::Display for MonitorReport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(
            f,
            "replayed {} of {} events: {} core steps ({} ambiguous), {} ticks",
            self.replayed, self.events, self.core_steps, self.ambiguous_steps, self.ticks
        )?;
        writeln!(
            f,
            "skipped: {} undelivered reads, {} untracked rejected writes; {} late crashes",
            self.undelivered_reads, self.untracked_rejected_writes, self.late_crashes
        )?;
        writeln!(
            f,
            "fenced writes: {} replayed ({} after their session), {} rejected; model P1 violations: {}",
            self.fenced_replayed, self.fenced_after_session, self.fenced_rejected, self.model_mutex_violations
        )?;
        writeln!(
            f,
            "model property violations: {:?}",
            self.model_property_violations
        )?;
        writeln!(f, "actions: {:?}", self.actions)?;
        match &self.stop {
            None => write!(f, "no stop"),
            Some(s) => write!(
                f,
                "{:?} at event {} ({:?}): {}\n  event: {}",
                s.kind, s.index, s.at, s.what, s.event
            ),
        }
    }
}

/// The parameters of a run that the model needs.
#[derive(Clone, Debug)]
pub struct Params {
    /// The hold window and the lease, in milliseconds (`holdMax` and
    /// `waitMin`; `LockRefinement.Good`).
    pub hold: u64,
    pub lease: u64,
    /// The owner id of model client 0, 1, 2.
    pub owners: Vec<u64>,
}

struct Replay<'a> {
    oracle: &'a mut VeilOracle,
    samples: Option<&'a mut Samples>,
    model: Model,
    tx: Tx,
    hold: u64,
    /// Each client's core state after its last step.
    core: Vec<State>,
    /// Each (owner, incarnation)'s clock offset: model time minus local time.
    offsets: HashMap<(u64, u64), u64>,
    /// The offset of each client's current incarnation.
    offset: Vec<u64>,
    delivered: HashSet<u64>,
    /// The index of the event being replayed.
    index: usize,
    report: MonitorReport,
}

enum Outcome {
    Ok,
    Stop(StopKind, String),
}

use Outcome::Stop as S_;

fn labels(names: &[&str], c: usize) -> Vec<String> {
    names.iter().map(|n| format!("{n} {c}")).collect()
}

impl Replay<'_> {
    fn count(&mut self, names: &[&str]) {
        for n in names {
            *self.report.actions.entry(n.to_string()).or_default() += 1;
        }
    }

    /// Runs one model action of client `c` and commits it.
    fn act(&mut self, name: &str, c: usize) -> Result<(), String> {
        match self.oracle.run(&labels(&[name], c)) {
            Reply::State(m) => {
                self.model = m;
                self.count(&[name]);
                Ok(())
            }
            Reply::Failed { why, .. } => Err(format!("model action {name} {c}: {why}")),
        }
    }

    fn advance(&mut self, at: Duration) -> Outcome {
        let t = at.as_millis() as u64;
        if t < self.model.now {
            return S_(
                StopKind::Divergence,
                format!("time went back from {} to {t}", self.model.now),
            );
        }
        if t > self.model.now {
            let k = t - self.model.now;
            match self.oracle.tick(k) {
                Reply::State(m) => self.model = m,
                Reply::Failed { why, .. } => {
                    return S_(StopKind::Divergence, format!("tick: {why}"))
                }
            }
            self.report.ticks += k;
        }
        Outcome::Ok
    }

    fn step(&mut self, ev: &TraceEvent) -> Outcome {
        let TraceEvent::Step {
            at,
            owner,
            incarnation,
            now,
            s,
            ev,
            s2,
            cmd,
        } = *ev
        else {
            unreachable!()
        };
        let c = match self.tx.client(owner) {
            Ok(c) => c,
            Err(e) => return S_(StopKind::Divergence, e),
        };
        let t = at.as_millis() as u64;
        // One clock: local time plus a fixed offset per incarnation.
        let off = *self
            .offsets
            .entry((owner, incarnation))
            .or_insert(t.saturating_sub(now));
        if now + off != t {
            return S_(
                StopKind::OutsideModel,
                format!("client {owner}'s clock moved against real time (local {now}, offset {off}, real {t}); the model has one clock"),
            );
        }
        self.offset[c] = off;
        // The step continues the client's session, or starts a new one.
        if s != self.core[c] {
            if s == State::Idle && matches!(ev, Event::Acquire { .. }) {
                if self.model.clients[c].phase != Phase::Idle {
                    if let Err(e) = self.act("crash", c) {
                        return S_(StopKind::Divergence, e);
                    }
                }
                self.report.late_crashes += 1;
                self.core[c] = State::Idle;
            } else {
                return S_(
                    StopKind::Divergence,
                    format!(
                        "the core stepped from {s:?}, but its last state was {:?}",
                        self.core[c]
                    ),
                );
            }
        }
        if let Some(sm) = self.samples.as_deref_mut() {
            sm.record(Rel::R(&s), &self.model.clients[c], off, &self.tx);
            sm.record(Rel::E(owner, &ev), &self.model.clients[c], off, &self.tx);
        }
        let v = &self.model.clients[c];
        if let Err(e) = r_check(&s, v, off, &self.tx) {
            return S_(StopKind::Divergence, format!("before the step, R: {e}"));
        }
        if let Err(e) = e_check(owner, &ev, v, &self.tx) {
            return S_(StopKind::Divergence, format!("E: {e}"));
        }
        // The write this step sends gets the model's next nonce.
        if let Command::Cas { new, .. } = cmd {
            if self.tx.nonces.contains_key(&new.writer) {
                return S_(
                    StopKind::Divergence,
                    format!("nonce {} sent twice", new.writer),
                );
            }
            self.tx.nonces.insert(new.writer, self.model.nonce_ctr);
        }
        let mut matched: Vec<(&'static [&'static str], Model)> = vec![];
        let mut why = vec![];
        for cand in candidates(&s, &ev) {
            let m2 = if cand.is_empty() {
                self.model.clone()
            } else {
                match self.oracle.peek(&labels(cand, c)) {
                    Reply::State(m) => m,
                    Reply::Failed { index, why: w } => {
                        why.push(format!("{cand:?}: {} {w}", cand[index]));
                        continue;
                    }
                }
            };
            let v2 = &m2.clients[c];
            if let Some(sm) = self.samples.as_deref_mut() {
                sm.record(Rel::R(&s2), v2, off, &self.tx);
                sm.record(Rel::C(t, &cmd), v2, off, &self.tx);
            }
            let ok = r_check(&s2, v2, off, &self.tx)
                .map_err(|e| format!("R after: {e}"))
                .and_then(|_| cmd_check(&cmd, v2, t, &self.tx).map_err(|e| format!("CmdR: {e}")))
                .and_then(|_| {
                    if m2.now == self.model.now {
                        Ok(())
                    } else {
                        Err("time moved".into())
                    }
                });
            match ok {
                Ok(()) => matched.push((cand, m2)),
                Err(e) => why.push(format!("{cand:?}: {e}")),
            }
        }
        if matched.is_empty() {
            return S_(
                StopKind::Divergence,
                format!("no model step matches; tried {}", why.join("; ")),
            );
        }
        if matched.len() > 1 && matched.iter().any(|(_, m)| *m != matched[0].1) {
            self.report.ambiguous_steps += 1;
        }
        let (cand, _) = matched[0];
        if !cand.is_empty() {
            match self.oracle.run(&labels(cand, c)) {
                Reply::State(m) => self.model = m,
                Reply::Failed { why, .. } => {
                    return S_(StopKind::Divergence, format!("committing {cand:?}: {why}"))
                }
            }
            self.count(cand);
        }
        self.core[c] = s2;
        self.report.core_steps += 1;
        Outcome::Ok
    }

    fn store(&mut self, ev: &TraceEvent) -> Result<Outcome, String> {
        match *ev {
            TraceEvent::StoreRead {
                owner, tag, record, ..
            } => {
                let c = self.tx.client(owner)?;
                store_check(&self.model, record, &self.tx)
                    .map_err(|e| format!("before the read: {e}"))?;
                if self.delivered.contains(&tag) {
                    self.act("storeRead", c)?;
                } else {
                    self.report.undelivered_reads += 1;
                }
            }
            TraceEvent::StoreCas {
                owner,
                new,
                before,
                applied,
                ..
            } => {
                let c = self.tx.client(owner)?;
                store_check(&self.model, before, &self.tx)
                    .map_err(|e| format!("before the write: {e}"))?;
                let n = self.tx.nonce(new.writer)?;
                let v = &self.model.clients[c];
                if v.rq == Slot::Inflight && v.rq_nonce == n {
                    self.act("storeApply", c)?;
                    let ok = self.model.clients[c].rs_ok;
                    if ok != applied {
                        return Err(format!(
                            "the store's write {} but the model's {}",
                            if applied { "applied" } else { "failed" },
                            if ok { "applied" } else { "failed" }
                        ));
                    }
                } else if v.zb && v.zb_nonce == n {
                    self.act("applyZombie", c)?;
                } else if applied {
                    return Ok(S_(
                        StopKind::OutsideModel,
                        format!(
                            "write {n} by client {c} landed, but the model no longer has it in flight (request {:?} nonce {}, zombie {} nonce {})",
                            v.rq, v.rq_nonce, v.zb, v.zb_nonce
                        ),
                    ));
                } else {
                    self.report.untracked_rejected_writes += 1;
                }
                let after = if applied { Some(new) } else { before };
                store_check(&self.model, after, &self.tx)
                    .map_err(|e| format!("after the write: {e}"))?;
            }
            TraceEvent::StoreFenced {
                owner,
                fence,
                applied,
                ..
            } => {
                let c = self.tx.client(owner)?;
                let v = &self.model.clients[c];
                // A rejected fenced write changes nothing, and is no model
                // step: `fencedBegin` checks the owner but takes the fence
                // from the store, so it would commit a write the store
                // rejected for its fence.
                if !applied {
                    self.report.fenced_rejected += 1;
                } else {
                    if !(v.holds && v.my_fence == fence) {
                        self.report.fenced_after_session += 1;
                    }
                    self.act("fencedBegin", c)?;
                    if self.model.res_fence != fence {
                        return Err(format!(
                            "fenced write {fence} applied, but the model's resource fence is {}",
                            self.model.res_fence
                        ));
                    }
                    self.report.fenced_replayed += 1;
                }
            }
            TraceEvent::Crash { owner, .. } => {
                let c = self.tx.client(owner)?;
                if self.model.clients[c].phase != Phase::Idle {
                    self.act("crash", c)?;
                }
                self.core[c] = State::Idle;
            }
            TraceEvent::ReadReply { .. } | TraceEvent::Step { .. } => {}
        }
        Ok(Outcome::Ok)
    }

    /// After every event: `R` still relates every client (the environment
    /// changed none of the fields it reads), and P1 in the model.
    fn after(&mut self) -> Outcome {
        for c in 0..CLIENTS {
            if let Err(e) = r_check(
                &self.core[c],
                &self.model.clients[c],
                self.offset[c],
                &self.tx,
            ) {
                return S_(
                    StopKind::Divergence,
                    format!("R for client {c} after the event: {e}"),
                );
            }
        }
        let valid = self
            .model
            .clients
            .iter()
            .filter(|v| v.holds && self.model.now <= v.stamp + self.hold)
            .count();
        if valid > 1 {
            self.report.model_mutex_violations += 1;
        }
        let flags = [
            ("fence_monotonic (P2)", self.model.fence_decreased),
            ("fenced_ordered (P3)", self.model.res_bad),
            ("no_spurious_loss (P5)", self.model.lost_wrongly),
        ];
        for (name, set) in flags {
            let seen = self
                .report
                .model_property_violations
                .iter()
                .any(|(n, _)| n == name);
            if set && !seen {
                self.report
                    .model_property_violations
                    .push((name.to_string(), self.index));
            }
        }
        Outcome::Ok
    }
}

/// Replays `trace` through a fresh oracle at `path`.
pub fn check(path: &Path, trace: &[TraceEvent], p: &Params) -> MonitorReport {
    check_sampling(path, trace, p, None)
}

/// `check`, also recording relation samples (`Samples`).
pub fn check_sampling(
    path: &Path,
    trace: &[TraceEvent],
    p: &Params,
    samples: Option<&mut Samples>,
) -> MonitorReport {
    assert_eq!(
        p.owners.len(),
        CLIENTS,
        "the oracle is built for {CLIENTS} clients"
    );
    let mut oracle = VeilOracle::spawn(path).unwrap_or_else(|e| {
        panic!(
            "cannot start the Veil oracle at {} ({e}); build it with scripts/build-veil-oracle.sh",
            path.display()
        )
    });
    let model = oracle.init(p.hold, p.lease);
    let delivered = trace
        .iter()
        .filter_map(|e| match e {
            TraceEvent::ReadReply { tag, .. } => Some(*tag),
            _ => None,
        })
        .collect();
    let mut r = Replay {
        oracle: &mut oracle,
        samples,
        model,
        tx: Tx {
            nonces: HashMap::new(),
            clients: p.owners.iter().enumerate().map(|(i, o)| (*o, i)).collect(),
        },
        hold: p.hold,
        core: vec![State::Idle; CLIENTS],
        offsets: HashMap::new(),
        offset: vec![0; CLIENTS],
        delivered,
        index: 0,
        report: MonitorReport {
            events: trace.len(),
            ..MonitorReport::default()
        },
    };
    for (i, ev) in trace.iter().enumerate() {
        r.index = i;
        let outcome = match r.advance(ev.at()) {
            Outcome::Ok => match ev {
                TraceEvent::Step { .. } => r.step(ev),
                _ => match r.store(ev) {
                    Ok(o) => o,
                    Err(e) => S_(StopKind::Divergence, e),
                },
            },
            stop => stop,
        };
        let outcome = match outcome {
            Outcome::Ok => r.after(),
            stop => stop,
        };
        if let S_(kind, what) = outcome {
            r.report.stop = Some(Stop {
                kind,
                index: i,
                at: ev.at(),
                event: format!("{ev:?}"),
                what,
            });
            break;
        }
        r.report.replayed = i + 1;
    }
    r.report
}

/// The model parameters of a simulation run: `lock_sim::timing`'s
/// configuration, with clients `c0`..`c2` as owners 1..3.
pub fn params(t: &crate::Timing) -> Params {
    let c = t.clients[0];
    Params {
        hold: c.hold().expect("a valid configuration").as_millis() as u64,
        lease: (c.lease.as_nanos() / 1_000_000) as u64,
        owners: (1..=t.clients.len() as u64).collect(),
    }
}
