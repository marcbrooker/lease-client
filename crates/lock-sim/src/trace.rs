//! What a traced run records for the model monitor (`crate::monitor`).
//!
//! The events are in the order they happened. turmoil runs every host on
//! one thread and each event is recorded under the oracle's lock, at the
//! moment it takes effect, so the order is a total order consistent with
//! causality: a store applies a write before the client can see its reply,
//! and a client sends a request in a core step before the store can apply
//! it.

use std::time::Duration;

use lock_core::{Command, Event, Record, State};

#[derive(Clone, Copy, Debug)]
pub enum TraceEvent {
    /// One step of a client's core, as the driver ran it. `now` is the
    /// client's local time, the value the core was given; `at` is simulated
    /// real time. `incarnation` changes when the client's host restarts.
    Step {
        at: Duration,
        owner: u64,
        incarnation: u64,
        now: u64,
        s: State,
        ev: Event,
        s2: State,
        cmd: Command,
    },
    /// The store executed a read for `owner`, request `tag`, and found
    /// `record`.
    StoreRead {
        at: Duration,
        owner: u64,
        tag: u64,
        record: Option<Record>,
    },
    /// The reply to read `tag` reached `owner`'s driver. A read the store
    /// executed but whose reply never arrived has no `ReadReply`.
    ReadReply { at: Duration, owner: u64, tag: u64 },
    /// The store executed a conditional write: `new` (whose `writer` is the
    /// request's nonce) if the record's version is `expect`. `before` is the
    /// record it found; `applied` says whether the condition held.
    StoreCas {
        at: Duration,
        owner: u64,
        expect: Option<u64>,
        new: Record,
        before: Option<Record>,
        applied: bool,
    },
    /// The store executed a fenced write for `owner` with `fence`.
    StoreFenced {
        at: Duration,
        owner: u64,
        fence: u64,
        applied: bool,
    },
    /// The client's current session ended without its core reaching
    /// `Idle`: the host crashed (`bounce`), or the application dropped a
    /// `Lease` without releasing it. Anything the session had in flight may
    /// still land.
    Crash {
        at: Duration,
        owner: u64,
        restart: bool,
    },
}

impl TraceEvent {
    pub fn at(&self) -> Duration {
        match *self {
            TraceEvent::Step { at, .. }
            | TraceEvent::StoreRead { at, .. }
            | TraceEvent::ReadReply { at, .. }
            | TraceEvent::StoreCas { at, .. }
            | TraceEvent::StoreFenced { at, .. }
            | TraceEvent::Crash { at, .. } => at,
        }
    }
}
