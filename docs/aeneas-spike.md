# Aeneas spike: the sans-IO core

The spike covered acquisition only. The core now also does heartbeats and
release, and the proofs below cover every state (`step_spec`); the text keeps
the spike's original findings.

Question: can Charon and Aeneas take a realistic sans-IO lock-client core and
give us Lean theorems about the code that actually runs? Short answer: yes,
with little friction, for the acquire path. The real obstacle to a full
Veil-to-Rust story is elsewhere (see "What blocks the refinement proof").

## What was built

- [`crates/lock-core`](../crates/lock-core/src/lib.rs): `no_std`, no
  dependencies, `forbid(unsafe_code)`. One function
  `step(cfg, me, state, event, now, nonce) -> (state, command)` drives
  acquisition: read, wait out a live holder, conditional write, and resolution
  of `Conflict` and `Unknown` by writer nonce. `is_valid` judges a held lease.
  Heartbeat and release are not in the spike. Six unit tests cover the paths.
- [`scripts/extract-lean.sh`](../scripts/extract-lean.sh): Charon, then
  Aeneas, then a byte-for-byte comparison with the checked-in
  [`Generated.lean`](../verification/aeneas/LockCore/Generated.lean).
  Extraction takes under a second.
- [`verification/aeneas/LockCore/Proofs.lean`](../verification/aeneas/LockCore/Proofs.lean):
  311 lines. It builds in about 22 seconds on top of a prebuilt Mathlib.
- [`scripts/verify-aeneas.sh`](../scripts/verify-aeneas.sh): fmt, clippy, tests,
  `lake build`, and an axiom audit that fails on `sorry`.

Pins: Charon `454586e`, Aeneas `5a392f4`, Lean 4.35.0, Rust 1.95.0. Aeneas
`5a392f4` is the last Aeneas commit on Lean 4.35.0, the version Veil uses, so
both models can be loaded into one Lean environment. (The spike started on
the kiro2dw pins, Aeneas `86158eb` on Lean 4.31.0. Moving to `5a392f4` needed
no proof changes; the only difference in the extracted model is that Aeneas
now emits it as a Lean `module`.)

## What is proved

Every theorem is an Aeneas triple `f x ⦃ r => P r ⦄`. A triple says that
`f x` returns `ok r` and that `P r` holds, so each one also proves the
function never panics, overflows or diverges, on every input.

`step_spec`, for every state, event, time and nonce:

- **Panic freedom.** The core has no failing path.
- **P8, per step.** A read or write is issued only when `now ≤ deadline`. A
  timer is never set past the deadline.
- **Write shape.** Every record written names this client, carries the fresh
  nonce, and has `fence = version = expected + 1`, or 1 for an absent record.
- **P7, holder side.** A lease starts only at the send time of a write the
  client was tracking. It never starts at a response time.
- **Tracking.** The client tracks only writes it already had, plus one sent
  now.

`decide_spec` covers the waiter side of P7: a write is sent only for a free
lock, or once the observed version has been unchanged for the whole lease.
`observe_spec` shows the waiter's timer comes from the response time, or is
kept only when the version is unchanged. `is_valid_spec` shows a lease is
valid only within `hold` of its start. `step_release_spec` covers an
outstanding heartbeat: a read to resolve it goes out only while the lease is
valid, a `Release` that arrives meanwhile is remembered, and while that
release is pending the only write is the release. Three `example`s show the
property rejects the core's earlier behaviour (dropping the `Release`, and
reading after the lease ran out, with and without a release pending).

The axiom audit reports `propext`, `Classical.choice` and `Quot.sound` for
every theorem, and no `sorry`.

**Mutation check.** Changing one line of Rust, so that `CasOk` starts the lease
at `now` instead of `cur.at`, makes `step_spec` fail at exactly the P7
obligation (`now = cur.at ∨ ...`). The proofs see the bug that Veil run 4
shows is unsafe.

## Friction found

1. `Option<u64> == Option<u64>` became an `axiom` (Aeneas has no model of
   `Option`'s `PartialEq`). Fixed by writing a three-line match
   (`same_version`).
2. A Rust binding named `rec` produced an ambiguous Lean pattern (`Error.rec`
   versus `ControlFlow.rec`), so the generated file did not build. Fixed by
   renaming. This is worth reporting upstream.
3. Derived `Debug` and `PartialEq` would pull in `core::fmt`. They are behind
   `cfg(not(charon))`, as in kiro2dw.
4. Proofs over the whole `step` match timed out in one tactic block. One lemma
   per state, plus a bridging lemma for `decide`, fixed it.

None of these needed a change to the design. Copy types, enums with data,
`Option`, and `u64` arithmetic written in subtraction form all extracted
cleanly.

## What is not proved yet

- **Whole-run P8.** The theorems are per step. "Acquire returns by deadline
  plus RPC timeout" needs induction over event sequences, assuming `now` is
  monotone and the adapter enforces its timeout. The per-step facts are the
  induction step.
- **Heartbeat and release.** Added after the spike; covered by
  `step_spec` and `step_release_spec`. The release bound is per step too:
  "release returns by lease end plus RPC timeout" needs the same induction,
  plus the driver delivering the release while the heartbeat is out.
- **Refinement against the Veil model.** See below.

## What blocked the refinement proof

The goal is a Lean theorem that the extracted `step` refines the Veil model's
client transitions. The spike first reported two obstacles.

1. **Toolchains (resolved).** Veil is on Lean 4.35.0. Aeneas was on 4.35.0
   from 15 Oct to 9 Nov 2026, and its last commit there (`5a392f4`) pins the
   same batteries, aesop, ProofWidgets and Qq commits as Veil. The project
   now uses that commit.
2. **Abstraction gap.** The Veil model uses global real time and one zombie
   slot per client; the core uses local monotonic time and tracks `cur` plus
   one `pending` write. See `docs/refinement.md`.

## Verdict

Aeneas is a good fit for the sans-IO core. The friction was small and
mechanical, the proofs are short, and the mutation check shows they constrain
the behaviour that matters. Keep the core in this style: `Copy` data, no
traits, no `Option` equality, explicit subtraction-form time arithmetic.
