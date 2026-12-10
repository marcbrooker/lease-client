# distributed-lock-client

A lease-based distributed lock client in Rust for Amazon DynamoDB and Aurora
DSQL, in the style of
[amazon-dynamodb-lock-client](https://github.com/awslabs/amazon-dynamodb-lock-client),
built around a formal verification story.

```rust
let store = Arc::new(DynamoStore::from_env("locks").await);
let client = LockClient::new(store.clone(), Config::default())?;
if let Some(lease) = client.acquire("job-42", Duration::from_secs(30)).await? {
    // Clock-free exclusion for data in the same store: a fenced write.
    // `guard()` is `None` once the session has ended.
    if let Some(guard) = lease.guard() {
        match store.fenced(&guard, writes).await {
            FencedOutcome::Applied => { /* done */ }
            FencedOutcome::Rejected => { /* lost the lock: stop */ }
            _ => { /* Retry, Unknown, Fatal: see "Relying on the lock" */ }
        }
    }
    // Timing-based exclusion: check before acting, act within max_pause.
    if lease.is_valid() { /* ... */ }
    lease.release().await?;
}
```

## Using it

Normal use needs only a Rust toolchain (1.95 or later). None of the
verification tooling is involved: the proofs are about the code as checked
in, and `cargo build` does not rerun them.

**Dependency.** Add the crate and enable the backend you need:

```toml
distributed-lock-client = { version = "0.1", features = ["dynamodb"] }  # or "dsql"
```

and use it as `distributed_lock_client`. It depends on
`distributed-lock-core`, the verified state machine, pinned to the exact
same version. That crate is an implementation detail with no stability
promise of its own; do not depend on it directly.

The repository's crates live in `crates/`: `lock-core` (package
`distributed-lock-core`), `lock-client` (package `distributed-lock-client`)
and `lock-sim`, the simulation, which is not published. The rest of this
README calls them by their directory names.

**DynamoDB.** Create a single-region table for locks only, with a string
partition key named `key` (or call `DynamoStore::with_key_attribute`). Keep
your data in other tables: fenced writes may not write to the lock table. Do
not enable TTL on it: records must never be deleted (A7). Global tables are
not supported. The client needs `dynamodb:GetItem` and `dynamodb:PutItem`.
Fenced writes need `dynamodb:ConditionCheckItem` on the lock table, plus
`dynamodb:PutItem`, `UpdateItem` or `DeleteItem` on whatever they write.

**DSQL.** Lock clients connect as a dedicated database role, never as
`admin`. Set the cluster up once, from a deployment step that has
`dsql:DbConnectAdmin`:

```rust
let admin = DsqlAdmin::connect(&sdk_config, endpoint, region).await?;
admin.create_lock_table("locks").await?;
admin.create_role("lock_client", "arn:aws:iam::<account>:role/<app-role>").await?;
admin.grant_lock_table("lock_client", "locks").await?;
// and GRANT on the tables your fenced writes touch, via admin.batch_execute
```

Then each client uses `DsqlStore::new(sdk_config, endpoint, region,
"lock_client", "locks")`. Its IAM identity needs only `dsql:DbConnect`, and
the role only `SELECT`, `INSERT` and `UPDATE` on the lock table.
`DsqlStore::new` refuses `admin`.

**Tests.** `MemStore` is an in-memory store for tests in one process. It
gives no exclusion between processes. Under tokio's paused time, build
clients with `.with_tokio_clock()`, a test hook (see "The clock" below).

### How it works

A lock is one record in the store, under a key you choose. The record names
the owner (the client holding it), a fence (a number that grows with every
new holder), a version (which grows with every write), whether it is
released, and the lease the holder promised to renew within. Clients change
it only with conditional writes, which succeed only if the version is the
one they read.

A client takes a free lock (no record, or a released one) at once. A lock
someone holds is taken only after its record has stayed unchanged for one
full lease: the holder has stopped renewing, so it has crashed, been cut
off, or abandoned the lock. A holder renews by rewriting the record every
heartbeat period, which changes the version and restarts every waiter's
clock.

The holder stops trusting its lease before any waiter can take it over:
`Config::hold()`, the hold window, is the lease less allowances for clock
rate error and for the time between checking the lease and acting on it.

### Acquiring

`LockClient::new(store, config)` makes a client with a fresh random owner
id. Create one per process and share it; it can hold many keys at once.
`new` rejects a configuration that breaks the rules under "Configuration".

`client.acquire(key, wait)` returns:

- `Ok(Some(lease))`: you hold the lock.
- `Ok(None)`: it was not acquired before `wait` ran out. Taking a lock from
  a crashed holder needs `wait` of at least one lease.
- `Err(e)`: a configuration or store failure (see "Errors").

`acquire` returns within `wait` plus one `rpc_timeout`. It is safe to drop
or cancel. But if a write was in flight, the record may name this client
with nobody renewing it, and the next acquirer (this client included) then
waits out one lease. If the caller does not poll `acquire` for so long after
the claim is written that the lease has already run out by this client's
clock, `acquire` never returns that dead lease: it acquires again while
`wait` remains, and returns `Ok(None)` once it has run out. A client runs
one session per key: a second `acquire`
for a key while one is in progress, or while a `Lease` for it is alive,
fails with `Error::KeyInUse`.

`client.read(key)` returns the current record without acquiring anything,
within `rpc_timeout`. It is for monitoring; a record that says a lock is
free can be stale by the time you act on it.

### Holding: the `Lease`

A `Lease` runs a background tokio task that renews the lock every
`heartbeat_period`, so keep the tokio runtime running while you hold it.

- `lease.fence()`: the fencing token. It is larger than every earlier
  holder's (P2), and stays the same across this session's renewals.
- `lease.is_valid()`: true while this client may act on the lock by its
  own clock (see below).
- `lease.guard()`: the `FenceGuard` (key, owner, fence) a fenced write
  checks. It is `None` once the session is over (lost, failed or released).
- `lease.status()` and `lease.wait_lost().await`: the renewal task's state.
  It is `Held`, `Lost` (a renewal found another owner), `Failed(msg)` (a
  renewal failed in a way retrying will not fix, such as access denied),
  `Expired` (the lease ran out while the store was unreachable), or
  `Released`. Stop acting on the lock when it leaves `Held`.
- `lease.release().await`: ends the session and marks the record released,
  so the next acquirer need not wait.
- Dropping a `Lease` stops renewal without releasing. The lock expires after
  one lease.

### Relying on the lock

There are two ways to rely on a lock, with different guarantees.

**Timing: `lease.is_valid()`.** If it returns true, no other client holds a
valid lease, provided every client's clock runs within
`max_clock_rate_error_ppm` of real time (A1) and the action you take next
happens within `max_pause` of the check (A3). A garbage-collection pause, a
swapped-out process or a slow network call between the check and its effect
breaks A3. Check immediately before each action, and use this only for
effects nothing can fence, such as calling a service that cannot check a
token.

**Fenced writes.** A fenced write applies writes to data in the same store
in one transaction with a check that the lock record still names this
session: same owner, same fence, not released. If another client has taken
the lock, nothing is applied. This holds whatever the clocks and pauses do
(P3). `guard()` works even when `is_valid()` is false: the store decides, not
the client's clock.

- DynamoDB: `store.fenced(&guard, items)` takes `TransactWriteItem`s and adds
  a `ConditionCheck` on the lock record. The items must not write to the lock
  table; `fenced` refuses ones that do, without sending anything.
- DSQL: `store.fenced(&guard, vec![Statement::new(sql).bind(a).bind(b), ...])`
  runs the statements in a transaction that first updates the lock row,
  conditional on the guard. Statements own their parameters, because the
  transaction runs in a task of its own: a caller that stops polling
  `fenced` does not hold the store's connection.
  Updating the row, not only reading it, is what makes DSQL abort the
  transaction if a takeover commits while it is open (A6). The statements
  must not write to the lock table; that is not checked. Keep the transaction
  short, well under `rpc_timeout`: it shares the store's one connection with
  the heartbeats.
- `MemStore::fenced(key, owner, fence, f)` runs `f` under the same check.

The outcome is a `FencedOutcome`:

| Outcome | Meaning | What to do |
|---|---|---|
| `Applied` | the check passed and the writes were applied | done |
| `Rejected` | the lock record no longer names this session; nothing was applied | stop: you have lost the lock |
| `Retry(msg)` | nothing was applied, for a reason other than a failed lock check (a conflicting transaction, a condition of your own failing, throttling; on DSQL also a takeover that commits while the transaction is open) | retry if that makes sense |
| `Unknown(msg)` | the writes may or may not have been applied, now or later (a timeout, a lost response: the request may still be on its way); on DSQL only when the `COMMIT` itself fails, since nothing before it can apply | retry only writes with a condition of their own (below), which fails if the first one landed; a read that shows nothing does not settle it, and the fence does not help, since both requests carry it |
| `Fatal(msg)` | a configuration or permission error; nothing was applied | fix it |

**There is no fenced read.** Reads of your data are not checked against the
lock. A read taken while holding the lock can be stale by the time you act
on it if you have since lost the lock. If a write depends on what you read,
make that write fenced, and state what you read in its own condition (a
DynamoDB condition expression, or a SQL `WHERE`), so a stale read makes the
write fail rather than apply.

**Resources outside the store** (another database, a file system, an API)
can use the fence themselves. Send `lease.fence()` with each request and have
the resource reject any request with a fence lower than the largest it has
seen. This library does not do that part.

### Releasing

`lease.release()` is best-effort. `Ok` means the session ended and a
release write was attempted, unless the lock was already lost. If that
write was lost, or a late renewal landed
first, the record may still name this client, and the lock expires after
one lease. `Err(Error::NotReleased(_))` means a renewal was still unresolved
when the lease ran out, so nothing was written. Either way, stop acting on
the lock before calling `release`.

### Configuration

| Field | Default | Meaning |
|---|---|---|
| `lease` | 20 s | how long a waiter waits for an unchanged record before taking it |
| `max_clock_rate_error_ppm` | 1,000 | bound on any client's clock rate error, ρ (A1) |
| `max_pause` | 2 s | bound on the time from `is_valid()` to the effect of the action it guards, δ (A3) |
| `heartbeat_period` | 5 s | how often the holder renews; also how often a waiter re-reads the record |
| `rpc_timeout` | 2 s | timeout for one store request; a write that times out may still land later |
| `retry_backoff` | 100 ms | first wait before retrying a failed read; later ones grow (see "Retries and load") |

The hold window is derived from these (`Config::hold()`, 17.96 s for the
defaults): the largest whole number of milliseconds `H` with
`(H + 1)/(1 - ρ) + δ <= (L - 1)/(1 + ρ)`, which is proved in Lean. The holder
treats its lease as valid for `H` after it sent the renewal that started it.

`LockClient::new` and `Config::validate()` reject a configuration unless:

- the lease is long enough to leave a hold window after the clock and pause
  allowances;
- `max_clock_rate_error_ppm` is below 1,000,000;
- `heartbeat_period`, `rpc_timeout` and `retry_backoff` are each at least
  1 ms (zero would renew, poll or retry in a busy loop);
- `max(heartbeat_period, rpc_timeout) + rpc_timeout`, divided by
  `1 - max_clock_rate_error_ppm / 10^6`, is shorter than the hold window
  (`heartbeat_fits_spec`), so a renewal answered within its timeout extends the lease
  before it lapses (a renewal goes out only once the previous one is
  answered, so renewals can be `rpc_timeout` apart);
- the lease, pause bound and heartbeat period each fit in an `i64` of
  milliseconds.

Leave room beyond that last rule: with `heartbeat_period` a third of the
hold window or less, one failed renewal can be retried before the lease
runs out.

Every client of a lock must use the same `lease` (A2). A client refuses a
record that carries a longer lease than its own (`Error::LeaseMismatch`).
Every client must also use clock and pause bounds that its environment
actually meets: a holder's hold window assumes every waiter's clock is
within its `max_clock_rate_error_ppm`. A bound of 0 ppm claims a perfect
clock, which no real clock has.

**The clock.** A client reads the raw hardware clock, which NTP does not
adjust: `CLOCK_MONOTONIC_RAW` on Linux, and `std::time::Instant` elsewhere
(on macOS that is `CLOCK_UPTIME_RAW`, also unadjusted). Its rate error is
the oscillator's own, typically tens of ppm, within the default bound of
1,000 ppm. tokio's clock would not do: on Linux it is `CLOCK_MONOTONIC`,
which NTP slews, and chrony by default slews it by up to 83,333 ppm when
correcting a large offset (`maxslewrate`, per
[chrony.conf(5)](https://chrony-project.org/doc/4.5/chrony.conf.html)).
Neither clock counts time while the machine is suspended: a holder whose
VM is paused for longer than `max_pause` breaks A3 however its clock reads,
and only a fenced write still protects the data.

For tests under tokio's paused time (`start_paused`, `time::advance`) or a
turmoil simulation, call `LockClient::with_tokio_clock()`, since there only
tokio's clock moves. Without it, a client in paused time waits in real
time. It is a test hook, built only with `cfg(distributed_lock_test_hooks)`
(below), so a production build cannot pick the NTP-slewed clock by mistake:
build your tests with `RUSTFLAGS="--cfg distributed_lock_test_hooks"`.

### Errors

| `Error` | Meaning |
|---|---|
| `Config(msg)` | the configuration or an argument breaks a rule above |
| `Store(msg)` | the store failed in a way retrying will not fix (missing table, access denied, a malformed record); from `client.read`, also a transient failure or a timeout |
| `LeaseMismatch { record_ms, configured_ms }` | the record's lease is longer than this client's, so waiting this client's lease would be unsafe |
| `KeyInUse(key)` | this client already has a session on the key |
| `NotReleased(msg)` | `release` could not write the release in time, or at all (a record at the last version); the lock expires on its own |
| `Internal(msg)` | a bug: the core returned something the driver did not expect |

Transient store errors (throttling, timeouts, dropped connections) are not
errors: the client retries reads, and treats a write whose result it does
not know as possibly applied.

### Retries and load

A store that is failing is often overloaded, and retries add load at the
worst moment (see Marc Brooker,
[Fixing retries with token buckets and circuit breakers](https://brooker.co.za/blog/2022/02/28/retries.html)).
The client bounds what it adds:

- **Failed reads** (while acquiring, while resolving a write whose outcome
  is unknown, and while resolving a heartbeat) are retried after
  `retry_backoff`, doubled for each consecutive failed request of the
  client, up to the heartbeat period (whatever `retry_backoff` is). Each
  retry spends a token from a bucket per `LockClient`: 10 tokens, refilled
  by a tenth of a token for each request the store answers, counted exactly,
  so ten answers buy one token (issue #40); a failed read that is not
  retried spends none. With the bucket empty, every retry waits
  the full heartbeat period. A retry is never put off past the last moment
  a read can still be answered before the deadline (the acquisition's, or
  the end of the lease while a heartbeat is unresolved): it goes out
  `rpc_timeout` before the deadline instead, so a store that came back in
  time is seen. Each delay is jittered between half and all of its
  value, so clients that failed together do not retry together. A waiter
  facing a failing store therefore reads about as often as it polls a
  healthy one, once per heartbeat period, instead of every `retry_backoff`.
  The budget is shared by all of the client's keys, and a new `acquire`
  does not reset it.
- **Heartbeats** missed while an earlier one was being resolved are not
  made up: the overdue one goes out at once, and the next a period later.
- **DSQL connections.** After a failed connect (including 53300 too many
  connections and 57P03 cannot connect now), `DsqlStore` fails requests at
  once, without connecting, for 100 ms doubled per consecutive failure, up
  to 5 s, jittered. A connect costs the server far more than a query.
- **DynamoDB** requests use the AWS SDK's retry policy, whatever the
  `Client` you pass is configured with. Its standard mode has its own retry
  token bucket, and the client's read retries above sit on top of it.

Two cases remain. After a write whose outcome is unknown, the core reads
the record and, if the lock is free, writes again at once: when writes are
throttled but reads are not, a waiter on a free lock writes as fast as the
store answers. Pacing that is a change to the verified core, not yet made.
And an application that calls `acquire` again at once after an error turns
a broken store into a busy loop of acquires; back off between attempts.

### What the library cannot check for you

- **Owner ids are unique** (spec A10). `LockClient::new` draws a random
  63-bit id from the operating system's generator, so workers forked
  without `exec` still draw different ids and nonces (spec 4.1, issue #11).
  Build each worker's `LockClient` after `fork`: a client built before
  carries its id into the child.
  `LockClient::with_owner` lets you choose one, and two clients with the
  same id are two sessions the protocol cannot tell apart. Avoid it outside
  tests.
- **Nothing else writes or deletes lock records.** No TTL, no cleanup jobs,
  no fenced writes to the lock table (A7).
- **The clock and pause bounds hold**, if you rely on `is_valid()`.
- **A custom `Store`** must be linearizable: a strongly consistent `read`,
  and a `cas` that applies exactly when the version matches (A5). It must
  report a write whose effect it does not know as `Unknown`, never as a
  failure.

## Re-checking after a change

One command picks the checks from what you changed and runs them:

```sh
scripts/check.sh            # what differs from origin/main, committed or not
```

Or name the levels; they combine (`--core --driver`), and every level that
builds Rust runs `--quick` first:

| Level | Runs | When | Time |
|---|---|---|---|
| `--quick` | fmt, clippy (default and all features), all tests, the await audit, the scripts' self-tests | any change | ~3 min |
| `--driver` | the simulation and the model monitor (`LOCK_SIM_SEEDS`, default 200), Shuttle | `lock-client`'s driver, `lock-sim` | ~10 min |
| `--core` | re-extract the core with Charon and Aeneas, then the Aeneas and refinement proofs | `lock-core` | ~10 min |
| `--model` | the nine Veil model checks (13.5 GiB), the P1 and P5 invariant behind `p1_p5_invariant` (cvc5, 30 GiB), then the proofs | `Protocol.lean` | ~50 min |
| `--proofs` | the Aeneas and refinement proofs | `verification/aeneas` or `refinement` | ~1 min warm |
| `--relation` | the monitor's `R`, `E` and `CmdR` against `Relation.lean` | the monitor, `Relation.lean` | ~1 min |
| `--mutants` | cancellation, simulation and proof mutants: each must be caught | after changing a test or a proof | ~45 min |
| `--dynamodb`, `--dsql` | conformance against the real service (below) | a backend or the codec | |
| `--all` | every level but the real services | before a release | ~2 h |

It stops at the first failure and prints each step's result and time.
`--dry-run` lists the steps; `--base REF` changes what `--auto` compares
against. The individual scripts it calls are in `scripts/`, and each says
what it does at its top.

`extract-lean.sh` fails when the regenerated Lean differs from the checked-in
copy. Review the diff, accept it with `./scripts/extract-lean.sh --write`,
and fix the proofs that break. A change to the core's behaviour usually needs
a matching change to the Veil model, or the refinement proof fails.

Keep `lock-core` in the style Charon and Aeneas extract cleanly: `Copy`
data, enums with data, no traits, `u64` time arithmetic in subtraction
form (`now - t >= d` after checking `now >= t`), and no `==` on `Option`
(Aeneas has no model of its `PartialEq`; `same_version` spells it out).
Derived `Debug` and `PartialEq` sit behind `cfg(not(charon))`, so the
extracted Lean needs no `core::fmt` axioms.

The conformance tests are opt-in. They write items, create tables, and
delete nothing:

```sh
LOCK_CLIENT_DDB_TABLE=<lock-table> LOCK_CLIENT_DDB_RESOURCE_TABLE=<data-table> \
  scripts/check.sh --dynamodb
LOCK_CLIENT_DSQL_ENDPOINT=<id>.dsql.<region>.on.aws LOCK_CLIENT_DSQL_IAM_ARN=<iam-role-arn> \
  AWS_REGION=<region> scripts/check.sh --dsql
```

The DSQL race tests pause a fenced transaction mid-flight, and the
simulation needs seeded nonces, observers, tokio's clock and a skewed clock. These test
hooks are behind `cfg(distributed_lock_test_hooks)`, not a Cargo feature, so
no crate in a dependency graph can turn them on. The repository's
`.cargo/config.toml` sets the cfg for its own builds; a build of the
published crate never has it, and there `DsqlStore::fenced` can only write
the lock row. A `RUSTFLAGS` environment variable replaces that file's flags,
so add `--cfg distributed_lock_test_hooks` to it if you set one.

### Model checking at other sizes

Model checking is limited by memory. Every bound multiplies the number of
states, and the checker keeps every state it has seen. There are two
scripts:

- `./scripts/check-veil.sh` runs the nine standard checks on the instance in
  `Protocol.lean`: 2 clients, time ≤ 3, versions ≤ 2, 3 writes. This is the
  check the results above come from, and the one to rerun after changing the
  model. It fails unless every check gives its expected result. Each
  `#model_check` in `Protocol.lean` carries an `-- expect: no violation` or
  `-- expect: violates <property>` comment, and `scripts/veil_expect.py`
  compares the build log against them. A model-check violation is a result,
  not a Lean error, so the build alone would succeed whatever the checks
  found. The gate fails on:
  - an unexpected violation;
  - a mutation that no longer fails;
  - a violation of the wrong property;
  - a missing, duplicate or extra result.

  Its golden-log tests (`python3 scripts/veil_expect_test.py`) run first.
  `python3 scripts/check_veil_wrapper_test.py` runs the script itself
  against a stub build, with and without `VEIL_MEM_GIB`.
- `scripts/check-veil-deep.py` generates the same model at another size,
  with the runs you choose (`--runs`, default the correct protocol and the
  timing-free fencing run), and leaves `Protocol.lean` alone.

| Size | Instance | Peak memory, time (36 GB Apple M-series laptop) | Use |
|---|---|---|---|
| `small` (default of `check-veil-deep.py`) | 2 clients, time 3, versions 2, 2 writes | 3.1 GiB, 3 min for two runs | any machine |
| `standard` (`check-veil.sh`) | 2 clients, time 3, versions 2, 3 writes | 13.4 GiB, 7 min for all nine runs | 36 GB or more (or set `VEIL_MEM_GIB`) |
| `large` | 2 clients, time 4, versions 3, 4 writes | did not fit: passed 8 GiB in under 3 min, and exhausted the 36 GB machine when run uncapped | big machines only |
| `xlarge` | 3 clients, time 4, versions 3, 4 writes | not attempted | big machines only |

`large` is the size that makes a heartbeat followed by a steal reachable
(it needs version 3), which the standard instance cannot show.

Both scripts run under a memory guard (`scripts/memguard.py`). It adds up
the Lean processes and the compiled model checker working in `target/veil`,
and kills them all past a cap: 40% of physical memory unless you set
`VEIL_MEM_GIB` (for `check-veil.sh`) or `--mem-gib` (for
`check-veil-deep.py`). A run that hits the cap stops with exit status 2 and
a message, instead of exhausting the machine. Veil's own build script caps
each Lean process, but not the compiled checker, which is where a large
search spends its memory.

```sh
scripts/check-veil-deep.py                                   # small: fits anywhere
scripts/check-veil-deep.py --size standard --runs all        # the nine runs, standard size
scripts/check-veil-deep.py --size large --mem-gib 200        # on a bigger machine; its need is unmeasured
scripts/check-veil-deep.py --size large --max-depth 20       # depth-bounded: not exhaustive
scripts/check-veil-deep.py --size xlarge --simulate --traces 20000   # random walks: not exhaustive
```

`--clients`, `--time`, `--versions` and `--writes` override a size's
bounds. `--dry-run` prints the generated checks, and `--help` lists every
option. The script prints the instance and the peak memory, then checks
each run with the same gate as `check-veil.sh`. It exits non-zero unless
every run matches its expectation. Counterexample traces land in
`target/veil/.unveil/logs/Models.LockClient.Deep.traces.json`.

Depth-bounded and random-walk runs are not exhaustive. When they find
nothing, they say nothing about what they did not reach, and random walks are
weak at finding these bugs. On the standard instance, 100,000 walks of 40
steps found the 7-step SDK-retry bug but missed the 14-step
lease-from-response bug and the 19-step latest-request bug. Exhaustive search
finds all three.

### Tools for re-checking

- **Charon and Aeneas.** `./scripts/install-aeneas-tools.sh`, once. It builds
  the pinned Charon (`454586e`) and downloads the pinned Aeneas (`5a392f4`).
  It needs `gh`, `make` and `rustup`. If your git config rewrites GitHub URLs
  to SSH, set `CARGO_NET_GIT_FETCH_WITH_CLI=true` and
  `GIT_CONFIG_GLOBAL=/dev/null`.
- **Lean 4.35.0 via elan, and Mathlib.** Run `lake update` and then
  `lake exe cache get` in `verification/aeneas`, so Mathlib is downloaded
  rather than built.
- **Veil.** The scripts use the Veil workspace installed by the Unveil skill
  (`~/.cache/unveil/skill/7277d7f05700-<arch>-<os>`, for example
  `aarch64-darwin`, `aarch64-linux` or `x86_64-linux`; Lean 4.35.0), and its
  `veil_build.py`. They clone it into `target/veil`, copy-on-write where the
  file system allows. Override the locations with `LOCK_CLIENT_VEIL` and
  `UNVEIL_SKILL`.
- **Shell and platform.** The scripts are bash (4 or later is not needed;
  3.2 on macOS works) and run on Linux (x86_64, aarch64) and macOS (arm64).
  `scripts/lib.sh` holds the platform differences. The Python scripts need
  Python 3.9 or later.
- **Joint workspace.** `./scripts/check-refinement.sh` sets it up itself, by
  adding Aeneas and its dependencies to `target/veil` from
  `verification/aeneas`. Build `verification/aeneas` first.

`check-veil.sh` needs about 13.5 GiB of memory; on a smaller machine, use
`scripts/check-veil-deep.py` at the default `small` size.

## How it is built

| Layer | Where | What it is |
|---|---|---|
| Spec | [`docs/spec.md`](docs/spec.md) | Properties P1–P10, assumptions A1–A10, the protocol |
| Protocol model | [`verification/veil/LockClient/Protocol.lean`](verification/veil/LockClient/Protocol.lean) | Veil model: clients, a linearizable store, real time, faults |
| Decision core | [`crates/lock-core`](crates/lock-core) | Sans-IO Rust: `step(state, event, now, nonce) -> (state, command)` |
| Core in Lean | [`verification/aeneas`](verification/aeneas) | The core, translated by Charon and Aeneas, with proofs |
| Refinement | [`verification/refinement`](verification/refinement) | Proof that the core implements the Veil model's client |
| Client | [`crates/lock-client`](crates/lock-client) | Async driver, `Store` trait, DynamoDB and DSQL backends |
| Simulation | [`crates/lock-sim`](crates/lock-sim) | turmoil network simulation of real clients, with an oracle |
| Model monitor | [`crates/lock-sim/src/monitor.rs`](crates/lock-sim/src/monitor.rs), [`verification/monitor`](verification/monitor) | Replays simulation traces through the Veil model's executable transitions, checking the refinement relation at each step |

Every decision the client makes is in `lock-core`. The `lock-client` driver
only reads the clock, draws nonces, applies timeouts, sends requests and
turns their results into events.

## What is proved

These results are checked by the Lean kernel. No theorem depends on `sorry`.
The only axioms are Lean's standard three (`propext`, `Classical.choice`,
`Quot.sound`). The audits print this on every build. (The six run theorems
for P1 and P5 also use a trusted axiom for the SMT-checked result; they are
under "What is proved with an SMT solver".) Each result is about
the Lean that Aeneas generates from the Rust source, not a hand-written
model of it. A script regenerates that Lean and requires a byte-for-byte
match with the checked-in copy.

**About the core alone** (`verification/aeneas/LockCore/Proofs.lean`). For
every state, event, time and nonce, one `step`:

- **Never fails.** It does not panic, overflow or diverge.
- **Bounds requests by the deadline while acquiring (P8, per step).** A read
  or write goes out only when `now ≤ deadline`, and no timer is set past the
  deadline.
- **Writes well-formed records.** Every write names this client, carries the
  fresh nonce, and has version = expected + 1.
- **Starts leases from send times (P7, holder side).** This covers both
  acquisitions and heartbeats. A lease never starts at a response time. While
  a heartbeat is outstanding, the previous lease start applies.
- **Tracks only known requests.** The client tracks only requests it already
  had, plus the one it sends now.

Separately:

- **An unresolved heartbeat ends with the lease** (`step_release_spec`).
  A read to resolve a heartbeat goes out only while the lease is still
  valid. So once the lease has run out, the resolution ends (with the lock
  held again, the release write, `Lost`, `Expired`, or `NotReleased`)
  instead of reading forever. A `Release` that arrives while a heartbeat is
  outstanding is remembered and sends nothing; while it is pending, the only
  write is the release itself. Three `example`s check that the property
  rejects the core's old behaviour: dropping the `Release`, and reading after
  the lease ran out, with and without a release pending.
- **The core releases only when asked** (`step_release_asked`, issue
  #18). From a state that holds the lock with no release pending, a step
  on any event but `Release` leaves no release pending, does not enter
  `Releasing`, and sends no write that releases the record.
- **When the driver acts** (`retry_delay_spec`, `retry_at_spec`,
  `give_up_at_spec`, `first_heartbeat_spec`, `next_heartbeat_spec`). The
  driver keeps the clocks, but the core decides the
  times: a retry waits at most the heartbeat period, is never sent past its
  step's deadline, and goes out early enough to be answered before it when
  that is possible; the driver stops waiting for a heartbeat when the hold
  window ends; heartbeats go a period apart, and the one after an overdue
  heartbeat a period after it. Issues #14, #20, #21 and #23 were in this
  code while the driver had it.
- **The retry budget** (`LockCore/Budget.lean`: `budget_note_spec`,
  `budget_spend_spec`, `has_token_spec`, `doubled_spec`,
  `ten_answers_buy_a_token`, `nine_answers_do_not`,
  `full_bucket_pays_ten_retries`). The core keeps the bucket's arithmetic,
  in tenths of a token; the driver only holds the value. Each step is exact:
  an answer refills one tenth up to 100 and ends the streak, a retry spends
  ten when it can. Ten answers buy a token from any fill, nine do not from
  empty, and a full bucket pays for exactly ten fast retries. Issue #40 was
  in this code while the driver had it, in an `f64`.
- **The guard names the session** (`fence_spec`). `fence`, which
  `Lease::guard` reads, is the session's fence while the lock is held and
  `None` otherwise.

- **Waiter rule (P7, waiter side).** A waiter writes only when the lock is
  free, or when the version it saw has been unchanged for a full lease,
  measured from when the read response arrived. It never sleeps past its
  deadline, including between polls (`wake_at_spec`).
- **Poll cadence (P9, per step).** A timer the core sets fires no more
  than `poll` after `now`, from every state (`step_sleep_polls`). A waiter
  woken before its deadline, whose lock is neither released nor past its
  lease, reads the record again (`waiting_wake_polls`). Together: while the
  driver delivers wake-ups on time, a waiter reads at least once per poll
  interval. The driver honours the timer; that is tested, not proved.
- **Takeover from a crashed holder (P9, one waiter)** (`LockCore/Takeover.lean`).
  If the record stops changing, reads are answered with it within `rpc`,
  a write expecting its version succeeds within `rpc`, and timers fire on
  time, a waiter that observed the record at `t` acquires the lock by
  `t + lease + 2 * rpc` of its local time, within a bounded number of
  events (`takeover_path`). The first read after the crash that returns
  the record gets it there (`takeover_entry`). Measured from the crash,
  this composes to more than spec P9's stated bound in the worst case; see
  the spec.
- **Progress with faults** (`LockCore/Takeover.lean`,
  `LockCore/Liveness.lean`). A takeover write answered `Unknown` that did not
  land costs the waiter one more lease, no more (`takeover_unknown`). And a
  store that answers again from time `b` is seen before a deadline at least
  two answers after `b`: the driver's retries, as `retry_at` times them,
  send a read in time (`store_back_seen`). Spec P9, "With faults".
- **The core's configuration** (`config_spec`). `lock_core::config`, which
  `Config::core` uses, keeps the lease it is given, takes the hold window
  from `hold_window` (so it is below the lease), and sets the poll interval
  to the heartbeat period, at least 1 ms. The driver only converts its
  `Duration`s to whole milliseconds.
- **Heartbeats fit the hold window** (`heartbeat_fits_spec`).
  `lock_core::heartbeat_fits`, which `Config::core` uses for the rule
  above, accepts a configuration only if, in nanoseconds,
  `(max(heartbeat_period, rpc_timeout) + rpc_timeout) / (1 - ρ)` is below
  the hold window, and never overflows.
- **Lease validity.** `is_valid` is true only within `hold` of the lease
  start.
- **A conflict means the condition failed** (`condition_holds_spec`). After
  a DSQL write that did not apply, or a DynamoDB write rejected for its
  condition, the adapter reports `Conflict` only if
  `lock_core::condition_holds` is false for the record it read back (DSQL)
  or was given (DynamoDB's `ALL_OLD`), which is exactly when that record is
  not at the expected version. Otherwise it reports `Unknown`.
  This is the part of the refinement's event hypothesis `E` that the
  adapter decides; reading the record and classifying the error are
  tested.
- **A retried call never says "not applied"** (`settle_spec`,
  `settle_sound`). `lock_core::settle`, which the DynamoDB adapter uses to
  settle an outcome after the SDK's retries, reports "not applied" only
  for a call that made one attempt and was told so, and "applied" only
  when the last attempt applied. `settle_sound` states it over any list of
  attempts in which only the last answer is trusted: "not applied" means no
  attempt took effect, and "applied" that one did (spec 1.4). Counting the
  attempts, and mapping each SDK error to an answer, are tested
  (`every_cas_outcome_keeps_its_promise`,
  `every_fenced_outcome_keeps_its_promise`).
- **Both adapters' `cas` outcomes** (`cas_outcome_spec`,
  `cas_outcome_sound`). `lock_core::cas_outcome` turns what the write
  answered (applied; not applied, certainly or not; unknown; fatal) and,
  after a write that did not apply, what reading the record back gave,
  into the `cas` outcome. DynamoDB and DSQL both use it. `Ok` only for an
  applied write, `Conflict` only with a record that fails the condition,
  and `Fatal` only for a write that certainly did not apply, whatever the
  read-back says (spec 1.4). What is left to each adapter is classifying
  its errors (which SQLSTATE or DynamoDB error means "certainly not
  applied"), which the answer-sequence tests cover.
- **The hold window** (`hold_window_spec`). `lock_core::hold_window`, which
  `Config::hold` uses, never overflows and returns exactly the largest whole
  number of milliseconds `H` with `(H + 1)/(1 - ρ) + δ <= (L - 1)/(1 + ρ)`:
  the holder's last possible action, in real time, comes no later than a
  waiter's earliest takeover, with millisecond rounding counted on both
  sides. `holdSafe_lt_lease` shows `H` is below the lease. Writing this proof
  showed the previous formula could be 1 to 2 ms too generous; it no longer
  is.
- **The clock argument** (`holder_acts_before_takeover`,
  `LockCore/Clocks.lean`). Over real time, with each client's clock off by
  a rate of up to ρ and read in whole milliseconds, that inequality makes a
  holder's action, checked valid and landing within δ, come before any
  waiter's takeover. A concrete counterexample shows that one more
  millisecond of hold window breaks it.

**Refinement** (`verification/refinement`, details in
[`docs/refinement.md`](docs/refinement.md)):

- `step_sim` covers every core state and event, heartbeat and release
  included. Each core step is matched by zero, one or two actions of the same
  client in the Veil model. Abandoning the session when the lease runs out
  with a heartbeat unresolved (`Expired`, or `NotReleased` with a release
  pending) is the model's `crash`: the client forgets the lock, and its heartbeat may still
  land. It is stated against the transition relations
  Veil itself generates, the ones the model checker runs.
- `is_valid_sim` links the core's lease check to the model's `valid`
  predicate, which P1 is stated over.
- **Whole runs** (`Runs.lean`). Put the core in the model as client `c`,
  with the model playing the store, the network, the clock and the other
  clients. Every run of that joint system, including process restarts
  (the model's `crash`), is matched step by step by a run of the model.
  Every model state on it is reachable in the transition system Veil
  assembles. The frame lemma `env_same` shows that no other model action
  changes what the relation reads of client `c`. `next_split` shows those
  actions and `c`'s together are all 23 of the model's.
- **Several cores in one run** (`MultiRuns.lean`). `MultiRun` puts a Rust
  core at every client in a chosen set, each with its own configuration.
  Each core's steps are environment steps to the others, so every core is
  on a `Run` of its own (`multiRun_run`): each stays related to its client,
  and P2, P3 and P4 hold along the whole run (`multiRun_fencing`,
  `multiRun_owner_only`).
- **From the adapters' `cas` to the event hypothesis** (`Adapter.lean`).
  The run theorems assume every event the core gets satisfies `E`: the
  model's response slots hold what the event says. `cas_outcome_E` shows
  that the event `lock_core::cas_outcome` leads to (`CasOk`, `CasConflict`
  with the record read back, `CasUnknown`, or none for `Fatal`, which ends
  the session) satisfies `E`, given one named assumption, `Honest`: the
  adapter's "applied" and "not applied" answers match the model's response,
  and a record it reads back is the response's record. `Honest` is where
  the formal chain meets the real services (part of A5, and each adapter's
  error mapping, which the answer-sequence tests check).
- **Cancellation** (`Cancel.lean`). Dropping an `acquire` or a `Lease`
  future at any await, or never polling it again, is a restart of the core,
  which the model already allows as `crash`. `DRun` is `Run` with the
  driver's await points explicit, and a cancel possible at each.
  `drun_run` shows every driver run is a `Run`, so everything proved of
  runs holds with cancels at any await, after any number of cancelled
  sessions: `drun_R`, `drun_reachable`, and (trusting cvc5) `drun_mutex`
  and `drun_no_spurious_loss`. `drun_cancel` shows a cancel is possible
  everywhere. A future that is never polled again is a driver left waiting
  while the environment moves on, which a run already allows. The driver is
  not translated to Lean, so three facts are argued, not proved (see "What is
  not covered").

**Evidence the proofs constrain behaviour.** `python3
scripts/proof_mutants.py` (about 30 minutes) applies each of these small
mutations in a separate worktree, rebuilds, and requires the named proof
to fail:

| Mutant | Change | Fails |
|---|---|---|
| `acquired-at-response` | date an acquired lease from the response | `step_writing` |
| `renewed-at-response` | date a renewed lease from the response | `step_renewing` |
| `forget-timed-out-write` | forget a timed-out write instead of keeping it pending | `step_resolving_sim` (refinement) |
| `read-forever` | read for ever while a heartbeat is unresolved | `step_release_spec` |
| `ignore-release` | drop a `Release` while a heartbeat is unresolved | `step_release_spec` |
| `wake-at-lease-end` | sleep to the lease's end instead of polling | `wake_at_spec` |
| `config-poll` | configure the poll interval as the lease | `config_spec` |
| `write-after-lease` | write a millisecond after the lease ends, not at its end | `may_write_spec` |
| `heartbeat-fits-no-rate` | drop the clock rate error from the heartbeat rule | `heartbeat_fits_spec` |
| `condition-never-holds` | report every write that did not apply as `Conflict` | `condition_holds_spec` |
| `settle-ignores-retries` | report "not applied" after a retry (issue #2) | `settle_spec` |
| `cas-fatal-if-uncertain` | report `Fatal` for a write that may have landed when its read-back fails | `cas_outcome_spec` |
| `cas-conflict-if-condition-holds` | report `Conflict` when the record read back satisfies the condition | `cas_outcome_spec` |
| `heartbeat-marks-release` | a heartbeat marks a release as pending, so the core releases unasked (issue #18) | `step_release_asked` |
| `guard-carries-version` | `fence()` of a holder returns the record's version | `fence_spec` |
| `guard-none-while-resolving` | `fence()` is `None` while a heartbeat is resolved | `fence_spec` |
| `heartbeat-wrong-fence` | send a heartbeat with another session's fence (Veil model) | `owner_only`, model check 1 |
| `acquire-reuses-fence` | an acquisition writes the expected version as its fence, so the fence does not grow (Veil model) | `fence_monotonic` |

**Every field of what the core sends is pinned.** Issue #4 showed that a
field the proofs never mention can be changed freely: no theorem
constrained `released` on an acquire or a heartbeat. So `proof_mutants.py`
also has a mutant for each field of each write the core sends (`expect`,
and `owner`, `fence`, `version`, `released` and `writer` of the record, at
the acquire, the heartbeat and the release), and for the fence of each
`Acquired`: 20 `field-*` mutants, each changing only that one field. Each
must fail a named proof: the Aeneas specs (`decide_spec`, `step_holding`,
`release_held_spec`, `step_writing`) for most, `step_release_asked` for a
heartbeat's `released`, and the refinement (`decide_sim`) for an acquire's. The script refuses to
run if `Record` gains a field the matrix does not cover.

**Fencing at every size, along every run** (`verification/refinement`,
`LockRefinement/Invariants.lean`; the invariant is in
`scripts/veil_spec.py`). P2 (the store's fence never goes down) and P3
(fenced writes commit in fence order) hold in every reachable state of the
Veil model, for any number of clients and with no bound on time, versions
or nonces (`reachable_fencing`). With the run theorem, they hold in every
model state along every run of the Rust core (`run_fencing`). So does P4
(`reachable_owner_only`, `run_owner_only`): a heartbeat or release write
that the store would apply, in flight or delayed, is by the client the
store names, at the store's fence.

The module the refinement imports is the model itself, up to `#gen_spec`,
with an inductive invariant added: 22 clauses that, with P2, P3 and P4,
hold initially and are preserved by each of the 23 actions. The central
clauses say that every request, response and view carrying a version and a
fence is consistent with the store: while the store is still at that
version, its fence is that fence, and it names the client that holds the
view. Veil proves each verification condition with cvc5 and
reconstructs the proof as a Lean term (`veil.smt.trust false`), so the
kernel checks it like the rest. `reachable_inv` assembles those theorems by
induction over the transition system Veil generates, the one the run
theorem uses.

The proof assumes one design flag, `fencedLocksRow`: a fenced write's
transaction also writes the lock row (A6). Without that assumption exactly
one verification condition fails: `fencedBegin` breaks the clause that no
fenced snapshot stays open, as the model check of a fenced transaction that
only reads the lock row predicts. The other design flags, `waitMin` and
`holdMax` are left free, so P2, P3 and P4 hold whichever way they are set,
timing assumptions included. The result keeps the model's shape: one
outstanding request per client and one earlier `Unknown` write.
`python3 scripts/check-veil-invariants.py` (about 5 minutes) checks the
invariant alone, for editing it.

## What is proved with an SMT solver

**Mutual exclusion (P1) and no spurious loss (P5) at every size** (`python3
scripts/check-veil-invariants.py --p1`, about 40 minutes and 30 GiB). At
most one client holds a lease it judges valid, in every reachable state of
the Veil model, for any number of clients and with no bound on time,
versions or nonces. The P1 invariant adds 95 clauses to the 25 above, and
P5 five more (`INVARIANTS_P1` in `scripts/veil_spec.py`). Veil shows all
3,024 verification conditions hold.

The argument is one clause: a holder whose record is no longer the store's
is at least `waitMin` past its lease start. With `holdMax < waitMin`, its
lease is then no longer valid, so two valid leases would need the store's
one record to belong to both. The other clauses show that every way of
replacing a record waits that long after the record was written. That
covers a waiter's acquisition, one landing late, and a client recognising
its own write. They also record facts about nonces, phases and what each
request, response and snapshot says about the record.

The P1 clauses are guarded by the assumptions the Rust core meets:
- the hold window is shorter than the wait (`holdSafe_lt_lease`);
- leases are dated from send times;
- waiters time from read responses;
- a resolved write dates the lease from its own send time.

Because the clauses are guarded rather than assumed for the whole model,
P2, P3 and P4 still hold for every setting.

P5 rests on the same clauses about nonces and responses, plus one argument
per way a client concludes it lost: once a response shows the store no
longer holds the client's session (a holder) or a write it tracks (an
acquirer), the store does not come to hold it again before the client acts
on the response. Its clauses are guarded by the one design flag it needs,
`checkWriterOnConflict` (a client checks the record's writer on a
conflict), which the Rust core implements; model-check run 7 shows the flag
is needed.

These results are weaker than P2, P3 and P4's in two ways:
- **cvc5's answers are trusted.** Rebuilding Lean proofs for this module's
  verification conditions (2,736 of them at the time) did not finish within
  two hours (13.6 GiB).
- **They reach the run theorems through an axiom.** They are proved on a
  separate module built from the same source, not the one the refinement
  imports, so Lean cannot import them as theorems about the refinement's
  model. `LockRefinement/Trusted.lean` states the two invariant clauses as
  one axiom, `p1_p5_invariant`, about the reachable states of that model.
  From it, `run_mutex` shows that when the Rust core judges its lease
  valid no other client in the model does, `multiRun_mutex` that no two
  cores of a multi-core run do at once, and `run_no_spurious_loss` and
  `multiRun_no_spurious_loss` give P5. `drun_mutex` and
  `drun_no_spurious_loss` give both with cancellation (below). The axiom
  audit shows the axiom in exactly those six theorems, and `scripts/check-refinement.sh` fails if
  any other theorem comes to depend on it. It trusts cvc5, and that two
  elaborations of the same model text give the same transition system.

## What is model-checked

These results come from explicit-state model checking with Veil's
`#model_check` (`./scripts/check-veil.sh`, details in
[`docs/veil-model.md`](docs/veil-model.md)). They search a bounded instance
exhaustively, so they are tests rather than proofs. Veil's model checker
does not produce Lean-kernel-checked proofs.

The instance has 2 clients, time ≤ 3, version ≤ 2 and at most 3 writes. Its
faults are late-landing writes, SDK retries, crashes, and DSQL-style fenced
transactions with a gap between read and commit.

| Property | Result on the instance |
|---|---|
| P1 mutual exclusion (timing-based) | no violation |
| P2 fence monotonicity | no violation |
| P3 fenced writes ordered | no violation |
| P5 no spurious loss (narrowed, see spec) | no violation |
| P2, P3, P5 with no waiting at all (`waitMin = 0`) | no violation: fencing needs no timing assumption |

The correct protocol explores 10,198,126 states, and the timing-free run
17,895,192. Seven configurations reintroduce a known bad choice, and each
produces a counterexample:

- lease measured from the response time;
- waiter timer started at read send time;
- lease dated from the latest request after an `Unknown`;
- SDK retries treated as conflicts;
- a DSQL fenced transaction that only reads the lock row;
- `holdMax = waitMin`;
- a non-vacuity witness, which should be reachable and is.

## What is tested

- **Cancellation and starvation** (`crates/lock-client/tests/cancellation.rs`).
  `acquire` and `release` are dropped at every await they have, and
  `acquire` is also left unpolled for three leases at each. A test store
  yields before and after every operation, so a drop can come before a
  request, with a write applied and its reply unseen,
  or at a timer. After a dropped `acquire` or `release`, a second client
  takes the lock within the P9 bound with a larger fence, and nothing keeps
  writing the record; a live holder is never disturbed. A dropped `acquire`
  can leave its claim behind, which costs the next client one lease (the
  test requires that case to occur). A starved `acquire` returns `None`,
  never a lease that is dead on arrival. Two tests check futurelock: an
  `acquire` stays bounded behind another that holds a one-connection store,
  and DSQL's `fenced` bounds its wait for the connection
  (`with_fenced_wait`). On DSQL every request runs in a task of its own
  (`ConnSlot::with_conn`), so a store future the caller keeps but does not
  poll does not hold the connection: an `acquire` or a queued `fenced` left
  unpolled no longer costs the client's lease on another key (issues #12,
  #19; `an_unpolled_acquire_does_not_cost_another_keys_lease`,
  `a_queued_fenced_left_unpolled_does_not_cost_another_keys_lease`).
- **More drops** (`tests/cancellation.rs`, `src/dsql.rs`). A `Lease` is
  dropped with its holder task at each store await: the next client takes
  over within the bound, and nothing the holder had in flight lands after the
  drop. The DSQL store's `cas`, `read` and `fenced` are dropped at every await
  against the scripted Postgres server: the connection mutex is free, the
  next requests complete on a fresh connection, and no more transactions
  commit than were started. A runtime shut down with a lease held leaves a
  `Lease` that reports `Failed`, not a stale `Held`. Dropping a `Claim` does
  not panic on a poisoned set.
- **Random operation sequences** (`tests/cancellation_prop.rs`, proptest).
  Three clients share one lock. A sequence of up to 80 operations starts,
  polls, drops and starves `acquire` calls, releases leases (finishing or
  dropping the call part-way), drops leases, lets background tasks run a few
  awaits, lets time pass, and makes the store answer `Unknown` to a write
  (applied or not) or fail a read. After every operation at most one client
  holds a valid lease, the store names that client at its fence (P1), every
  lease is handed out valid with a larger fence than any before (P2), and a
  second session on a key in use gets `KeyInUse`. At the end a fresh client
  must take the lock within the takeover bound. `PROPTEST_CASES=n` sets the
  number of sequences (default 256; 100,000 pass in about 10 s in release
  mode), and the test fails if the sequences never reached dropped
  acquires, starved acquires, dropped releases or dropped leases.
- **Interleavings across tasks, with Shuttle** (`tests/shuttle.rs`,
  `scripts/shuttle.sh`). The other tests run on one thread. These run the
  client on Shuttle's executor (`--cfg shuttle`, which swaps tokio, the
  locks and the channels in `src/rt.rs` for Shuttle's, with a virtual clock
  that moves only when a task sleeps), under Shuttle's random and PCT
  schedulers, 20,000 schedules each per test. The public API does not
  change, and normal builds are as before. Five tests:
  - another task reads a `Lease` while its holder task heartbeats, the store
    faults (including fatal errors) and a second client steals the lock:
    once the status leaves `Held`, the guard is gone for good, a guard
    carries the lease's fence, and two leases read at one instant are
    never both valid (P1);
  - `release` on one task races the heartbeat, a theft or the lease running
    out: it always returns, and with no fault or timeout an `Ok` leaves the
    record released or no longer this session's;
  - a `Lease` dropped while its holder is mid-heartbeat: at most one write it
    had started lands afterwards, and another client takes the lock with a
    larger fence;
  - two tasks acquire one key on one client, either cancelled part-way: at
    most one lease, and the key is free once both end;
  - the DSQL store's connection slot (`src/conn_slot.rs`, the slot logic
    without the database), shared by requests that are cancelled, bounded,
    or meet slow, failing and closing connects: one request on the
    connection at a time, a connection whose request was dropped is never
    used again, at most one connect at a time, hold-off only after a failed
    connect, and the slot free at the end.

  Each test also fails if its schedules never reached the case it is
  about. One of the mutants below (`failed-before-idle`: the status says
  `Failed` before the guard is withdrawn) is caught only by these tests.
- **Mutants of the client** (`python3 scripts/cancel_mutants.py`, about 5
  minutes). Each of thirteen one-line breaks of a cancellation rule (a key never
  freed, a `Lease` not aborted, a dead lease returned, `fenced` unbounded,
  and so on) must make a test fail; all are caught (`--prop-only` runs just the random
  sequences, which catch three of them). Five more misread a DynamoDB answer
  (a 500 or a dropped connection called `Fatal` or `Retry`, a `cas` sent
  again after a conflict when an earlier attempt may have applied); the
  answer-sequence tests catch each (issue #37).
- **Cancel faults in the simulation** (`RunOptions::cancels`, `docs/simulation.md`).
  Clients drop `acquire` and `release` at random points and acquire again
  with the same owner id. P1 to P3 hold, and the model monitor replays the
  runs as crashes (`cancelling_runs_follow_the_model`).
- **Untimed waits** (`scripts/audit-awaits.py`). Every `.await` in the
  client crate's non-test code must be bounded in a way the script can see:
  it is of or inside a `timeout(..)`, a sleep, or a request on DSQL's
  connection slot (whose limit is a required `Duration`); or it awaits a
  crate function whose own awaits are all bounded; or its function is only
  ever awaited in a bounded position. The rest need a note with a reason
  (`task`, `local`, `setup`, or `bounded`), and the script reports how many
  there are. It found that `DynamoStore::read` and `cas` had no limit of
  their own (now `with_request_timeout`) and that the DSQL slot trusted the
  connector to bound its connect (it now enforces a limit itself).
- **`lock-core`.** 20 unit tests of acquisition, heartbeats, ambiguous
  outcomes and release, including release while a heartbeat is unresolved.
- **`lock-client` driver.** 27 tests in `tests/driver.rs`. Six check the
  configuration: hold-window rounding at nanosecond and microsecond
  boundaries, oversized durations, sub-millisecond RPC timeouts, and the
  rejection of zero periods and backoffs and of heartbeat spacing plus RPC
  timeout (allowing for the clock rate error) that does not fit in the
  hold window, each 1 ms either side of the limit. The other 21 run on tokio's
  paused clock. They cover renew and
  release, crash expiry after one lease, one session per key per client
  (`KeyInUse`, freed by release, drop or a cancelled `acquire`), the
  acquire deadline (P8) with
  hanging and failing reads and at the smallest RPC timeout, an unbounded
  wait, theft detection, a lease-duration mismatch, and a store that injects
  `Unknown` results and SDK-style self-conflicting retries, and `read`
  bounded by the RPC timeout. Four of them
  release during or after a failed heartbeat: release gives up when the
  lease runs out, waits for a heartbeat that resolves in time, and reports a
  fatal heartbeat's error. Another checks that a store outage ends the
  lease with `LeaseStatus::Expired` when it runs out, and another that a
  waiter takes over within the P9 bound after a holder heartbeats and
  crashes. Two check the retry pacing: a minute of failing reads costs 30
  to 70 reads, not 1,200, also when `acquire` is called again and again,
  and heartbeats missed during a long resolution are not sent in a burst
  (both tests fail on the driver before the change).
- **Codec (P10).** Property tests check that encode and decode round-trip and
  that decoding fails closed on any missing or mistyped field. Unit tests
  reject non-canonical numbers. This is the bug class confirmed in
  dynamodb-lock-rs on 2026-11-22, where a Number was read only as a String.
- **Network simulation** ([`docs/simulation.md`](docs/simulation.md)).
  turmoil runs real `LockClient`s on three hosts against a store host over
  simulated TCP, for 200 seeds of 60 s each. Faults include latency, link
  failures, partitions, crashes with restart, and holders cut off from the
  store. Clients pause for up to the pause bound between check and act, a
  third run their clocks at each edge of the rate bound, and the store
  applies 3% of writes only after the client has timed out on them. A
  campaign must exercise 15 listed core transitions, the rare paths through
  `Unknown` writes, unresolved heartbeats and release. A crash-only scenario
  checks P9: after each of 1,299 holder crashes, another client acquires
  within the bound. Over 5,490 acquisitions and 19,725 fenced writes the
  oracles see no P1, P2 or P3 violation. P1 is checked on every lease's
  validity interval (extended by the pause bound), not only on sampled
  actions. The store applied 1,471 writes whose acknowledgement
  the client never received, and 53 acquisitions completed by the client
  recognising such a write by its writer nonce. Two scenarios break
  assumptions on purpose: pauses longer than a lease (A3), and a clock 90%
  fast (A1). Both produce P1 violations, and P2 and P3 still hold in both. A
  hold window 10 ms too large is caught; sampling actions alone misses
  anything under 50 ms. Most seeds draw their own timing configuration
  (lease, clock and pause bounds, timeouts, heartbeat periods per client,
  network latency).
  A seed replays exactly in any process (`tests/replay.rs`).
  `scripts/sim_mutants.py` checks that seven library mutants (an oversized
  hold window, a misdated lease, own-write recognition off, no polling, no
  late writes, and the retry timing bugs of issues #14 and #20, which the
  liveness checks catch) each make the simulation fail, and two more the
  model monitor (below) must catch. It applies them in a git
  worktree under `target/mutants`, never in the checkout.
- **Model monitor** ([`docs/simulation.md`](docs/simulation.md), "The model
  monitor"). Traced simulation runs, with every client's clock at the true
  rate, are replayed through the Veil model's own executable transitions
  (Veil's `#gen_executable` extraction of `Protocol.lean`, as
  `#model_check compiled` runs it). Each core step must be matched by the
  model actions `step_sim` uses, with the refinement relation (`R`, `E`,
  `CmdR`, transcribed from `Relation.lean`) checked before and after, and
  the model's lock record must equal the store's at every store operation.
  Over 200 seeds each of the nominal, crash and long-pause scenarios (1.9
  million core steps) there is no divergence, and the model's own P1, P2,
  P3 and P5 hold in every replayed state. `scripts/check-monitor-relation.sh`
  evaluates the Lean `R`, `E` and `CmdR` on 50,496 of the monitor's
  evaluations and one-field variants of them, and all agree. Corrupting one field of one traced event (a lease 1 ms
  late, a stale read, a reused nonce, and three more) is caught at that
  event. Two code mutants that break no property are caught: a driver that
  reports a failed read as an absent record (the simulation notices only a
  coverage gap), and a lease dated from the newest request when a pending
  write landed (the simulation passes over 200 seeds). 22 of the 600 runs
  stop early where a client's older timed-out write landed after a newer one
  also timed out, which the model's environment cannot produce (see "Gaps").
- **DynamoDB error handling** (`tests/dynamodb_faults.rs`, 20 tests besides
  the black holes below, run with
  `--features dynamodb`, no AWS account). The real `DynamoStore` and AWS SDK
  (signing, retries, error parsing) talk to a fake DynamoDB endpoint on
  127.0.0.1 that fails in scripted ways. A failed condition carries the
  current record, or none, and is not retried. Throttling (after the SDK's
  retries), server errors and a dropped connection are `Unknown`. A missing
  table, a validation error or denied access is fatal, on reads too. A
  malformed item is refused. A write applied on its first attempt whose
  response is lost makes the SDK's retry conflict with the client's own
  write, and the client still acquires by recognising its writer nonce; the
  test fails with own-write recognition turned off. Transaction
  cancellations map to `Rejected` only when the lock check failed, `Retry`
  for other reasons, and server errors or a lost response to `Unknown`. A
  fenced write that puts, updates or deletes in the lock table (by name or
  ARN) is refused without a request; a condition check there is allowed.
- **Black holes** (`black_hole_*` in `tests/dynamodb_faults.rs` and in
  `src/dsql.rs`'s `faults` module; stalled connects in
  `tests/dsql_connect_stall.rs`). For every store call (`read`, an
  acquire's writes, heartbeats, `release`, `fenced`), the endpoint takes the
  request and never answers, with the connection left open. Each call must
  return within its bound: `rpc_timeout` for the driver's calls, the end of
  the lease for heartbeats, the store's fenced timeout for `fenced` (5 s by
  default; `Retry` if DSQL's `COMMIT` was not sent, else `Unknown`). The
  store must work again once the endpoint answers. They found that
  `DynamoStore::fenced` had no bound, now `with_fenced_timeout`.
- **Stall sweeps** (`every_call_returns_when_the_server_stalls_at_any_message`
  in `src/dsql.rs`, `every_call_returns_when_the_endpoint_stalls_at_any_attempt`
  and `..._the_credentials_provider_stalls` in `tests/dynamodb_faults.rs`).
  The systematic form of the black holes: for each store call, DSQL's
  server goes silent after its k-th message, for every k from the startup
  message to the call's last, and DynamoDB's endpoint stalls on each SDK
  attempt, before it answers or after the headers, and the credentials
  provider stalls. Every call must return within its limits, and the store
  must answer the same call afterwards. Once the store is dropped, nothing
  may be left: no connection open at the server (the fakes keep reading
  until the client closes) and no task of the store's still alive (tokio's
  runtime metrics). The connection check catches issue #17 brought back.
- **Starvation sweep** (`no_kept_future_starves_the_clients_other_lease`
  in `src/dsql.rs`). Every public future that uses the DSQL store (`acquire`,
  `LockClient::read`, the store's `read`, `cas` and `fenced`, and
  `release`) is polled k times, for k from 1 to 6, and then kept without
  being polled for two leases. The client's lease on another key must stay
  `Held` and valid all that time. It catches issue #12 brought back
  (requests run in the caller's future instead of their own task).
  DynamoDB's requests share no connection, so this has no counterpart
  there.
- **DSQL error handling** (`src/dsql.rs`, module `faults`, 17 tests besides
  the black holes, run with
  `--features dsql`, no cluster). The real `DsqlStore` and tokio-postgres
  talk to a scripted Postgres server on 127.0.0.1 (`src/dsql_fake_pg.rs`)
  that answers each statement with rows, a row count, a SQLSTATE error or
  a dropped connection. An OCC abort (40001) or any other server error
  while the record still matches is `Unknown`; after the record moved on
  it is a `Conflict` with the new record (the test fails without the fix
  for unveil dsql-connection-serialisation-bug1). Zero rows updated or
  inserted is a `Conflict`, a dropped connection or a failed re-read is
  `Unknown`, and a missing table or privilege is fatal. Reads return the
  record, none, a transient error, or (for a mistyped column) a fatal
  one. A fenced transaction runs its lock-row write first and nothing else
  if that matches no row (`Rejected`); an aborted commit or a failed
  statement is `Retry`, a connection lost during `COMMIT` is `Unknown`.
- **Real services.** The opt-in conformance tests (`tests/dynamodb.rs`,
  `tests/dsql.rs`) pass against a DynamoDB table and a DSQL cluster in
  us-west-2. They cover acquire, heartbeats, a holder crash and takeover with
  a larger fence, fenced writes that apply and then get rejected after the
  takeover, release, and (DynamoDB) a malformed record refused. The DSQL
  clients run as a custom role, and a test checks that the role cannot
  delete lock records or create tables.

  The DSQL tests also race a takeover against an open fenced transaction
  (A6). The old holder checks the lock row and pauses. A new holder takes
  the lock and commits its own fenced write. Then the old holder tries to
  commit. DSQL aborts it (`OC000`, SQLSTATE 40001) because both transactions
  wrote the lock row. The same race with a transaction that only reads the
  lock row (a mutant written as SQL in the test, not something `DsqlStore`
  can issue) commits the stale fence after the new one, which shows the test
  would catch that bug.

## What is not covered

**Gaps in the formal chain.**

- **Mutual exclusion (P1) and P5 are proved for all sizes, but trusting cvc5.**
  They are proved on one module, whose verification conditions cvc5 checks
  without Lean proofs. P2, P3 and P4 are proved for all sizes with
  kernel-checked proofs.
- **The run theorems hold at any model time bound.** A run can have one
  core or several (`MultiRun`); the other clients are the model's. For P2, P3 and P4, the step
  from "reachable in the model" to "satisfies the property" is a theorem
  (`run_fencing`, `run_owner_only`). For P1 and P5 it rests on the
  trusted axiom `p1_p5_invariant` (`run_mutex`, `run_no_spurious_loss`).
- **The clock argument is only partly proved.** `Config::hold` now calls
  `lock_core::hold_window`, which is proved to compute exactly the largest
  window satisfying spec 3.2's real-time inequality (millisecond rounding
  included), and that window is proved shorter than the lease, the model's
  `holdMax < waitMin`. Spec 3.2's real-time argument is proved as well
  (`holder_acts_before_takeover`): on clocks that drift by up to ρ and are
  read in whole milliseconds, a holder's action lands before a waiter's
  takeover. That the model's discrete time describes such clocks is argued
  in spec 3.2, not mechanised.
- **The refinement is conditional.** It needs the configuration the core
  implements: every design flag on, the model's wait time equal to the lease,
  and the model's version bound above every `u64`.
- **Cancellation rests on three facts about the driver, argued not proved.**
  The Rust driver is not translated to Lean. `Cancel.lean` assumes it keeps
  no protocol state outside the core across an await (`Claim` and `Shared`
  are local mirrors), that dropping its future sends nothing new, and that
  `acquire` discarding a lease that ran out before the caller polled it
  (to return `None`, or to acquire again while `wait` remains) is a cancel
  of a holding core. Tests drop every future at every
  await to back this up. Futurelock is outside the model; the await audit
  and tests cover it.
- **The Shuttle tests cover the driver and the DSQL slot, not the network
  stores.** DynamoDB and DSQL need tokio's network I/O, so under Shuttle
  only the in-memory store and the extracted connection slot
  (`conn_slot.rs`) run. The DSQL code around the slot (queries, error
  classification) is covered by the single-threaded fake-Postgres tests.
  Shuttle's schedules are random and PCT samples, not an exhaustive search.
  Its virtual clock moves only when a task sleeps, so the tests check
  orderings, not timing bounds. The rule that a dropped `Lease` lands at
  most one more write assumes every store call waits at least once before
  it takes effect, as a network call does. Under Shuttle the channels are
  `futures`' rather than tokio's, and they differ: a tokio `send` can
  succeed after the receiver has closed, which left `release` waiting for
  ever (issue #5), and the Shuttle tests cannot see that; the
  multi-thread test `release_hang.rs` does. Sessions that end as `Lost`
  are rare in these schedules (about 15 in 40,000), so that path is covered
  mostly by the single-threaded tests.
- **The model's environment is smaller than a real network.** It keeps one
  timed-out write per client: a newer timeout overwrites the older one, so
  the older write can never land. In the simulation it can, and the model
  monitor finds it in 9 of 200 nominal seeds. The core handles it (the
  write is not recognised and the client waits out a lease), but the model
  checks, the P1 invariant and the run theorem do not cover those runs. (The
  monitor found a second gap of this kind, fenced writes landing after their
  session ended; the model now allows those, `docs/veil-model.md`.)

**Unverified code.** The refinement's hypotheses become obligations on this
code:

- **The driver** (`client.rs`). Each event must reflect what the store
  returned. `now` must be read after the response arrives, and before a
  request is sent; the driver does both. Nonces must be fresh: they are
  random 63-bit values from the operating system's generator. Timeouts
  must map to `Unknown`, and every request must be bounded by
  `rpc_timeout`. The holder task must hand a release
  request to the core while a heartbeat is out, not wait for the heartbeat
  to finish first.
- **The backends** (`dynamodb.rs`, `dsql.rs`). They must implement the
  abstract `read`/`cas`/`fenced` semantics, including the error
  classification. Reporting `Unknown` is always safe; the risk is in calling
  something definite when it was not.
- **The codec.** It is tested, not proved.

The simulation exercises the driver against these obligations. The
backends are tested against the real services, and their error
classification against scripted fakes (see "What is tested").

**Trusted.** DynamoDB and DSQL themselves (linearizable single-item
operations, A5; serializable transactions, A6), the AWS SDK, the TLS stack,
tokio, the OS monotonic clock, and the toolchain: rustc, Charon, Aeneas, Lean,
Veil. For P1 and P5 along runs, also cvc5's answers on the P1 module and
that module's identity with the refinement's (the axiom `p1_p5_invariant`).

**Assumptions a deployment must meet** (spec section 4):

- **Clocks and pauses (A1–A3).** Clock rate and pause bounds must hold for
  P1. Fenced writes (P3) do not need them.
- **Same configuration (A2).** All clients of a lock use the same lease. The
  client refuses a record with a longer lease.
- **Records are never deleted (A7).** No table TTL, no manual cleanup.
- **Supported topologies.** A single-region DynamoDB table, or a DSQL
  cluster. Not DynamoDB global tables: eventually consistent ones break A5,
  and strongly consistent ones reject the transactions fenced writes use.
- **External resources check fences.** A resource outside the store must
  itself reject writes carrying an old fence.

**Not modelled or not checked.** P9 (progress after a holder crash) is
proved for one waiter's core in local time, and tested end to end.
Behaviour is known to be conservative in one case: a write the
client has forgotten (an abandoned attempt, or a pre-crash request) can land.
An acquiring client then waits one lease and retakes the lock from itself
(narrowed P5). A holder keeps the lock.

## Further reading

- [`docs/spec.md`](docs/spec.md): properties, assumptions, protocol, backends.
- [`docs/veil-model.md`](docs/veil-model.md): the model, its mutation runs, and
  what the refinement changed in it.
- [`docs/refinement.md`](docs/refinement.md): the refinement theorem, its
  hypotheses, and the step correspondence.
- [`docs/simulation.md`](docs/simulation.md): the turmoil simulation, its
  oracle, scenarios and results.
