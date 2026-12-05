# Experiment: ephyra

[ephyra](https://github.com/datadog-labs/ephyra) (0.0.1) is a
property-based testing library with coverage-guided search, meant to be
driven by a coding agent that evolves the generator toward code it has
not reached. This directory tries it on the lease client. It is not part
of the main workspace: `scripts/check.sh` does not run it, and its
dependencies stay out of the main `Cargo.lock`.

```sh
./run.sh                     # the properties (release; EPHYRA_TESTS, EPHYRA_SEED)
./run.sh coverage            # instrumented: lock_core coverage, coverage-guided search
                             #   (FUZZ_FUEL inputs, default 200000); target/cov/*.html
```

## What it tests

`tests/protocol.rs` runs three Rust cores (`lock_core::step`) against one
store and a network that can serve, delay, duplicate (an SDK retry) or lose
any request, from a generated sequence of operations. It reaches past the
Veil model's bounds:

| | Veil model | here |
|---|---|---|
| clients | 2 | 3, each with its own clock rate (±ρ) |
| delayed writes per client | 1 (a newer one replaces it) | any number, served in any order |
| versions, time | ≤ 2, ≤ 3 ticks | unbounded |
| search | exhaustive | random and coverage-guided |

After every operation it checks P1 (at most one valid lease, and that one is
the store's), P2 (the store's fence never goes down; leases are handed out
in fence order), P4 (only the owning session renews or releases) and P5 (no
`Lost` while the store holds the session); at the end, that a fresh client
takes the lock within the takeover bound.

## What it found

No property failed in about 4 million sequences (four seeds of a million
each, about 30 s per seed), plus a million coverage-guided inputs.

One behaviour was new to us. The core can report `Acquired` for a fence
below one already handed out: an acquisition write lands but its answer is
lost, the client's resolving read is served, another client steals the lock
(it waited out the lease), and only then is the stale read answered. The
lease it reports is already dead, so P1 holds, a fenced write with its
guard is rejected, and `acquire` returns `None` for it (the dead-on-arrival
check added in `7d867d8`). Spec P2 orders sessions by when they took the
lock, which this respects. But before `7d867d8` the API could hand out a
(dead) lease with fence 1 after another client's fence 2.
`a_stale_resolving_read_reports_a_dead_out_of_order_acquired` replays it.
The first oracle, which required every `Acquired` in fence order, failed on
this; the oracle now requires an out-of-order `Acquired` never to be valid.

## How ephyra did

- **The generator mattered most.** Uniform operations reached 26 core
  transitions. Picking clients among those an operation applies to raised
  that to 39-43. Weighting toward lost answers made two delayed writes of
  one client in the network common (0% to 6% of sequences). A composite
  `LoseHeartbeat` op reached the untracked-heartbeat path in
  `RenewResolving`. That is ephyra's intended workflow: measure, then
  rewrite the generator.
- **Coverage-guided search did not beat weighted random here.** With
  `-C instrument-coverage`, generation is several times slower, and
  `loops::fuzz` reached 105 to 114 of `lock_core`'s 136 counters, against
  115 for plain random tests. The input space is small and shallow enough
  that random sampling covers it.
- **Still not reached:** a heartbeat's `CasConflict` with a write of its own
  session it no longer tracks (`step_holder`, `Renewing`), and the
  `CasConflict(None)` / `ReadDone(None)` arms for a holder, which need a
  deleted record (ruled out by A7).
- **Rough edges in 0.0.1:** `Config::budget` did not stop `loops::fuzz`
  with unlimited fuel (the run hung past its budget; a fuel limit works),
  and a custom loop reports its own closures as "never reached".

## Verdict

Worth keeping as a cheap, deep protocol test: it is fast (a million
sequences in 30 s) and covers more clients and delayed writes than the
model. The coverage-guided search added little for this crate; its value
was the measure-and-evolve loop around the generator.
