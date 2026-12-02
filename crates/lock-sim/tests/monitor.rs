//! Replays traced simulation runs through the Veil model (`lock_sim::monitor`).
//!
//! Needs the Veil oracle, so these tests are ignored by default:
//!
//! ```sh
//! scripts/build-veil-oracle.sh
//! cargo test -p lock-sim --release --test monitor -- --ignored
//! ```
//!
//! They fail, rather than skip, when the oracle is missing. `LOCK_SIM_SEEDS`
//! and `LOCK_SIM_SEED` choose seeds as in `tests/sim.rs`.

use std::time::Duration;

use lock_core::State;
use lock_sim::monitor::{self, MonitorReport, StopKind};
use lock_sim::{run_with, timing, RunOptions, Scenario, TraceEvent};

const DURATION: Duration = Duration::from_secs(60);

fn seeds() -> Vec<u64> {
    if let Ok(s) = std::env::var("LOCK_SIM_SEED") {
        return vec![s.parse().unwrap()];
    }
    let n: u64 = std::env::var("LOCK_SIM_SEEDS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(16);
    (0..n).collect()
}

fn oracle() -> std::path::PathBuf {
    let p = monitor::oracle_path();
    assert!(
        p.exists(),
        "no Veil oracle at {}: run scripts/build-veil-oracle.sh",
        p.display()
    );
    p
}

const OPTS: RunOptions = RunOptions {
    trace: true,
    true_clocks: true,
    cancels: false,
};

fn traced(seed: u64, scenario: Scenario) -> (Vec<TraceEvent>, monitor::Params) {
    traced_with(seed, scenario, OPTS)
}

fn traced_with(
    seed: u64,
    scenario: Scenario,
    opts: RunOptions,
) -> (Vec<TraceEvent>, monitor::Params) {
    let r = run_with(seed, scenario, monitor::CLIENTS as u64, DURATION, opts);
    let p = monitor::params(&timing(seed, scenario, monitor::CLIENTS as u64));
    (r.trace, p)
}

/// Runs each seed of `scenario` through the monitor. Every run must replay
/// without a divergence. A run may stop early at an environment behaviour
/// the model cannot express; those are counted and printed, and at least
/// `min_complete` of the runs must replay to the end.
fn campaign(scenario: Scenario, min_complete: f64) {
    campaign_with(scenario, min_complete, OPTS);
}

fn campaign_with(scenario: Scenario, min_complete: f64, opts: RunOptions) {
    let path = oracle();
    let seeds = seeds();
    let mut complete = 0;
    let mut outside = vec![];
    let (mut steps, mut events, mut replayed) = (0, 0, 0);
    let (mut ambiguous, mut fenced, mut fenced_late, mut late) = (0, 0, 0, 0);
    for &seed in &seeds {
        let (trace, p) = traced_with(seed, scenario, opts);
        let r: MonitorReport = monitor::check(&path, &trace, &p);
        if std::env::var("LOCK_SIM_MONITOR_VERBOSE").is_ok() {
            println!("seed {seed}: {r}");
        }
        assert!(
            !r.diverged(),
            "seed {seed} ({scenario:?}) diverged from the model:\n{r}"
        );
        assert_eq!(
            r.model_mutex_violations, 0,
            "seed {seed}: two valid leases in the model\n{r}"
        );
        assert!(
            r.model_property_violations.is_empty(),
            "seed {seed}: the model's own safety properties fail on this run\n{r}"
        );
        steps += r.core_steps;
        events += r.events;
        replayed += r.replayed;
        ambiguous += r.ambiguous_steps;
        fenced += r.fenced_replayed;
        fenced_late += r.fenced_after_session;
        late += r.late_crashes;
        match &r.stop {
            None => complete += 1,
            Some(s) => {
                assert_eq!(s.kind, StopKind::OutsideModel);
                outside.push((seed, s.at, s.what.clone()));
            }
        }
    }
    println!(
        "{scenario:?}: {complete} of {} runs replayed to the end; {replayed} of {events} events, \
         {steps} core steps ({ambiguous} ambiguous); fenced writes: {fenced} replayed, \
         {fenced_late} after their session; {late} late crashes",
        seeds.len()
    );
    for (seed, at, what) in &outside {
        println!("  seed {seed} stopped at {at:?}: {what}");
    }
    let need = (min_complete * seeds.len() as f64).ceil() as usize;
    assert!(
        complete >= need,
        "only {complete} of {} runs replayed to the end",
        seeds.len()
    );
}

#[test]
#[ignore = "needs the Veil oracle (scripts/build-veil-oracle.sh)"]
fn nominal_runs_follow_the_model() {
    campaign(Scenario::Nominal, 0.5);
}

#[test]
#[ignore = "needs the Veil oracle (scripts/build-veil-oracle.sh)"]
fn crash_runs_follow_the_model() {
    campaign(Scenario::Crashes, 1.0);
}

/// Clients also drop `acquire` and `release` futures part-way (a caller's
/// timeout). Each drop is a crash with the same owner id, so the model must
/// accept the run: this is the check that cancelling is the model's `crash`.
#[test]
#[ignore = "needs the Veil oracle (scripts/build-veil-oracle.sh)"]
fn cancelling_runs_follow_the_model() {
    campaign_with(
        Scenario::Nominal,
        0.5,
        RunOptions {
            cancels: true,
            ..OPTS
        },
    );
}

/// Long pauses break A3, which P1 needs, but not the client's protocol:
/// its transitions are still the model's.
#[test]
#[ignore = "needs the Veil oracle (scripts/build-veil-oracle.sh)"]
fn long_pause_runs_follow_the_model() {
    campaign(Scenario::LongPauses, 0.5);
}

/// Writes samples of the monitor's `R`, `E` and `CmdR` verdicts for
/// verification/monitor/RelationCheck.lean, which compares them with the
/// definitions in LockRefinement/Relation.lean
/// (scripts/check-monitor-relation.sh runs both). The file is
/// `LOCK_SIM_RELATION_SAMPLES`, or target/monitor-relation-samples.txt.
#[test]
#[ignore = "needs the Veil oracle (scripts/build-veil-oracle.sh)"]
fn write_relation_samples() {
    let path = oracle();
    let mut samples = monitor::Samples::new(40);
    for scenario in [Scenario::Nominal, Scenario::Crashes, Scenario::LongPauses] {
        for seed in 0..8 {
            let (trace, p) = traced(seed, scenario);
            let r = monitor::check_sampling(&path, &trace, &p, Some(&mut samples));
            assert!(!r.diverged(), "seed {seed} ({scenario:?}) diverged:\n{r}");
        }
    }
    let out = std::env::var_os("LOCK_SIM_RELATION_SAMPLES").map_or_else(
        || {
            std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../../target/monitor-relation-samples.txt")
        },
        std::path::PathBuf::from,
    );
    std::fs::write(&out, samples.lines.join("\n") + "\n").unwrap();
    let rejected = samples.lines.iter().filter(|l| l.starts_with('0')).count();
    println!(
        "{} samples ({rejected} the monitor rejects) in {}",
        samples.lines.len(),
        out.display()
    );
    assert!(rejected > 0 && rejected < samples.lines.len());
}

/// The monitor is not vacuous: each corruption of a real trace, one field
/// of one event, must be reported as a divergence.
#[test]
#[ignore = "needs the Veil oracle (scripts/build-veil-oracle.sh)"]
fn the_monitor_sees_a_corrupted_trace() {
    let path = oracle();
    let (trace, p) = traced(1, Scenario::Nominal);
    let clean = monitor::check(&path, &trace, &p);
    assert!(
        clean.stop.is_none() || clean.stop.as_ref().unwrap().index > 2_000,
        "{clean}"
    );
    let limit = clean.stop.as_ref().map_or(trace.len(), |s| s.index);

    type Mutation = fn(&mut TraceEvent) -> bool;
    let mutations: &[(&str, Mutation)] = &[
        // A lease that starts 1 ms late (the P7 mistake in the driver).
        ("lease start + 1", |e| match e {
            TraceEvent::Step {
                s2: State::Holding { lease_start, .. },
                ..
            } => {
                *lease_start += 1;
                true
            }
            _ => false,
        }),
        // A waiter's timer that starts 1 ms early.
        ("observation time - 1", |e| match e {
            TraceEvent::Step {
                s2: State::Waiting { obs, .. },
                ..
            } if obs.at > 0 => {
                obs.at -= 1;
                true
            }
            _ => false,
        }),
        // A read reply that is not what the store returned.
        ("stale read", |e| match e {
            TraceEvent::Step {
                ev: lock_core::Event::ReadDone(Some(r)),
                ..
            } => {
                r.version += 1;
                true
            }
            _ => false,
        }),
        // The store applies a write whose condition failed.
        ("write applied against its condition", |e| match e {
            TraceEvent::StoreCas { applied, .. } if !*applied => {
                *applied = true;
                true
            }
            _ => false,
        }),
        // The driver steps a stale copy of the core's state.
        ("step from a stale state", |e| match e {
            TraceEvent::Step {
                s: State::Holding { version, .. },
                ..
            } if *version > 1 => {
                *version -= 1;
                true
            }
            _ => false,
        }),
        // Two writes with the same nonce.
        ("nonce reuse", |e| match e {
            TraceEvent::Step {
                cmd: lock_core::Command::Cas { new, .. },
                s: State::Holding { .. },
                ..
            } => {
                new.writer = 1;
                true
            }
            _ => false,
        }),
    ];
    for (name, mutate) in mutations {
        let mut t = trace.clone();
        let Some(i) = (0..limit).find(|&i| mutate(&mut t[i])) else {
            panic!("seed 1 has no event for mutation {name}");
        };
        let r = monitor::check(&path, &t, &p);
        assert!(
            r.diverged(),
            "mutation {name} at event {i} was not detected:\n{r}"
        );
        println!(
            "{name}: event {i}, detected at event {}",
            r.stop.unwrap().index
        );
    }
}
