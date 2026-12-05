# Branch `ephyra-experiment`

This branch tries [ephyra](https://github.com/datadog-labs/ephyra) 0.0.1, a
property-based testing library with coverage-guided search, on the lease
client. It stays on this branch; `main` does not depend on it. The code is in
`experiments/ephyra/`, outside the main workspace, so `scripts/check.sh` never
runs it. `experiments/ephyra/README.md` has the details and how to run it.

## What we built

`experiments/ephyra/tests/protocol.rs` drives three Rust cores
(`lock_core::step`) against one store and a network that can serve, delay,
duplicate (an SDK retry) or lose any request. Each step is a generated
operation. It reaches past the Veil model's bounds:

| | Veil model | Ephyra test |
|---|---|---|
| Clients | 2 | 3, each with its own clock rate (within ±ρ) |
| Delayed writes per client | 1 | any number, served in any order |
| Versions and time | small, bounded | unbounded |
| Search | exhaustive | random and coverage-guided |

After every step it checks P1, P2, P4 and P5. At the end it checks that a
fresh client takes the lock within the takeover bound.

## What we found

No property failed in about 4 million random sequences (four seeds, a million
each, about 30 s per seed) and a million coverage-guided inputs.

The test found one behaviour we had not written down. The core can report
`Acquired` with a fence below one already handed out:

1. Client 1's acquisition write lands, but the reply is lost.
2. Client 1 reads the record to find out, and the store serves that read.
3. Client 0, which waited out the lease, steals the lock with fence 2.
4. Client 1's read is answered from the earlier snapshot, so its core
   reports `Acquired` with fence 1.

That lease is already dead. P1 holds, a fenced write with its guard is
rejected, and `acquire` returns `None` for it (the dead-on-arrival check
from `7d867d8` on `main`). Spec P2 orders sessions by when they took the
lock, and this respects that order. Before `7d867d8`, though, the API would
have handed out a dead lease with fence 1 after fence 2. We inferred this
from the code and did not reproduce it against the old driver.
`a_stale_resolving_read_reports_a_dead_out_of_order_acquired` replays the
core-level case.

The first version of the P2 check, which required every `Acquired` in fence
order, failed on this. It now requires an out-of-order `Acquired` never to be
valid.

## What we learned about ephyra

- **Improving the generator mattered most.** Uniformly random operations
  reached 26 core transitions. Choosing each operation's client among those
  it applies to raised that to 39–43. Weighting toward lost replies made two
  delayed writes from one client common (0% to 6% of sequences). A
  composite `LoseHeartbeat` operation reached the untracked-heartbeat path
  in `RenewResolving`. This measure-then-rewrite loop is the workflow
  ephyra is built for, and it was the useful part.
- **Coverage-guided search added little here.** Instrumented builds made
  generation several times slower, and `loops::fuzz` reached 105–114 of
  `lock_core`'s 136 coverage counters, against 115 for plain random tests.
  The input space is small and shallow enough that random sampling covers
  it.
- **Not reached:** a heartbeat's `CasConflict` with a write of its own
  session that it no longer tracks (`Renewing` in `step_holder`), and the
  holder's `None` record arms, which need a deleted record (ruled out by A7).
- **Rough edges in 0.0.1:** `Config::budget` did not stop `loops::fuzz` when
  fuel was unlimited, so the run hung until we set a fuel limit. A custom
  loop also reports its own closures as "never reached".

## Verdict

The protocol test is a cheap, deep check: a million sequences in about 30 s,
with more clients and delayed writes than the model allows. It found a real
edge case, and our earlier dead-lease fix already handles it. Ephyra's
coverage-guided search did not pay off for this crate. Its value was the
discipline of measuring what the generator misses and rewriting it.
