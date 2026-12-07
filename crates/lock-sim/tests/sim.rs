//! Simulation tests. `LOCK_SIM_SEEDS=n` runs n seeds per scenario (default
//! 16); `LOCK_SIM_SEED=s` runs one seed, for replaying a failure.
//!
//! Safety properties (P1-P3 in the nominal scenario, P2 and P3 everywhere)
//! are checked for every seed. The coverage checks (that an ambiguous write
//! was resolved by nonce, that a broken assumption produced a P1 violation)
//! are about a campaign of seeds, so a single-seed replay reports those
//! counters without requiring them.

use std::time::Duration;

use lock_sim::{run, run_with, RunOptions, Scenario};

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

/// True unless replaying a single seed.
fn campaign() -> bool {
    std::env::var("LOCK_SIM_SEED").is_err()
}

const DURATION: Duration = Duration::from_secs(60);

/// Core transitions a full campaign (100 seeds or more) of the nominal
/// scenario must exercise: the paths the protocol's subtle cases go through.
/// Each appeared at least a dozen times in 200 seeds when this list was made.
const REQUIRED: &[&str] = &[
    // An Unknown acquisition write resolved by reading it back, or seen
    // landed late by a poll (spec 3.4).
    "Writing + CasUnknown -> Resolving / Read",
    "Resolving + ReadDone -> Holding / Acquired",
    "Resolving + ReadDone -> Writing / Cas",
    "Reading + ReadDone -> Holding / Acquired",
    // A waiter polls while it waits (spec 3.1, P9).
    "Waiting + Wake -> Reading / Read",
    // A heartbeat's conflict is its own earlier write, landed late.
    "Renewing + CasConflict -> Holding / Nothing",
    // An unresolved heartbeat: resolved, or ended with the lease.
    "Renewing + CasUnknown -> RenewResolving / Read",
    "RenewResolving + ReadDone -> Holding / Nothing",
    "RenewResolving + ReadFailed -> Idle / Expired",
    // Release while a heartbeat is out (spec 3.3).
    "Renewing + Release -> Renewing / Nothing",
    "RenewResolving + Release -> RenewResolving / Nothing",
    "Renewing + CasOk -> Releasing / Cas",
    "RenewResolving + ReadDone -> Releasing / Cas",
    "RenewResolving + ReadFailed -> Idle / NotReleased",
    // A release write whose outcome is unknown.
    "Releasing + CasUnknown -> Idle / Released",
];

#[test]
fn nominal_faults_keep_p1_p2_p3() {
    let mut total_acq = 0;
    let mut total_fenced = 0;
    let mut total_unknown = 0;
    let mut total_unacked = 0;
    let mut total_by_nonce = 0;
    let mut total_intervals = 0;
    let mut late = [0u64; 4];
    let mut live = (0u64, 0u64);
    let mut transitions = std::collections::BTreeMap::<String, u64>::new();
    for seed in seeds() {
        let r = run(seed, Scenario::Nominal, 3, DURATION);
        assert!(
            r.p2_violations.is_empty(),
            "seed {seed}: P2 {:?}",
            r.p2_violations
        );
        assert!(
            r.p3_violations.is_empty(),
            "seed {seed}: P3 {:?}",
            r.p3_violations
        );
        let overlap = r.p1_interval_violations();
        assert!(
            overlap.is_empty(),
            "seed {seed}: P1 (validity intervals overlap) {:?}",
            &overlap[..overlap.len().min(3)]
        );
        let p1 = r.p1_violations();
        assert!(
            p1.is_empty(),
            "seed {seed}: P1 (acts) {:?}",
            &p1[..p1.len().min(3)]
        );
        total_intervals += r.validity.len();
        late[0] += r.late_writes_applied;
        late[1] += r.late_writes_rejected;
        late[2] += r.late_fenced_applied;
        late[3] += r.late_fenced_rejected;
        for (k, n) in r.transitions {
            *transitions.entry(k).or_default() += n;
        }
        assert!(
            r.liveness_violations.is_empty(),
            "seed {seed}: liveness {:?}",
            &r.liveness_violations[..r.liveness_violations.len().min(3)]
        );
        live.0 += r.liveness_checked.0;
        live.1 += r.liveness_checked.1;
        assert!(
            r.client_errors.is_empty(),
            "seed {seed}: {:?}",
            r.client_errors
        );
        // Non-vacuity: the lock changes hands and fenced writes happen.
        assert!(
            r.acquisitions >= 5,
            "seed {seed}: only {} acquisitions",
            r.acquisitions
        );
        total_acq += r.acquisitions;
        total_fenced += r.fenced_applied;
        total_unknown += r.unknown_writes;
        total_unacked += r.applied_unacknowledged;
        total_by_nonce += r.acquired_by_writer_nonce;
    }
    eprintln!(
        "nominal: {total_acq} acquisitions, {total_intervals} validity intervals, {total_fenced} \
         fenced writes, {total_unknown} Unknown outcomes, {total_unacked} applied-but-unacknowledged \
         writes, {total_by_nonce} acquisitions resolved by writer nonce; late writes: {} applied, \
         {} rejected; late fenced writes: {} applied, {} rejected",
        late[0], late[1], late[2], late[3]
    );
    if std::env::var("LOCK_SIM_TRANSITIONS").is_ok() {
        for (k, n) in &transitions {
            eprintln!("{n:>9}  {k}");
        }
    }
    if !campaign() {
        return;
    }
    if seeds().len() >= 100 {
        let missing: Vec<_> = REQUIRED
            .iter()
            .filter(|t| !transitions.contains_key(**t))
            .collect();
        assert!(missing.is_empty(), "transitions not exercised: {missing:?}");
    }
    assert!(total_fenced > 0);
    // Non-vacuity: writes held back past the client's timeout land both
    // ways, as do late fenced writes.
    assert!(
        late.iter().all(|&n| n > 0),
        "late writes not exercised both ways: {late:?}"
    );
    // Non-vacuity: writes the store applied but whose OK was lost really
    // happen, and clients complete acquisitions from them by recognising
    // their own writer nonce (the late-write resolution path of spec 3.4).
    // `Unknown` outcomes alone do not show this: they include requests that
    // never reached the store.
    assert!(
        total_unacked > 0,
        "no applied-but-unacknowledged write was exercised"
    );
    assert!(
        total_by_nonce > 0,
        "no acquisition was resolved by its writer nonce"
    );
    // Non-vacuity of the liveness checks: failed reads were retried, and
    // sessions ended on a failed read after their hold window.
    eprintln!(
        "liveness: {} retries and {} sessions ended on a failed read checked",
        live.0, live.1
    );
    assert!(
        live.0 > 0 && live.1 > 0,
        "liveness checks not exercised: {live:?}"
    );
}

#[test]
fn long_pauses_break_p1_but_not_fencing() {
    let mut p1 = 0;
    let mut rejected = 0;
    for seed in seeds() {
        let r = run(seed, Scenario::LongPauses, 3, DURATION);
        assert!(
            r.p2_violations.is_empty(),
            "seed {seed}: P2 {:?}",
            r.p2_violations
        );
        assert!(
            r.p3_violations.is_empty(),
            "seed {seed}: P3 {:?}",
            r.p3_violations
        );
        // Pauses break A3, which validity intervals do not see: only the act
        // oracle may find P1 violations here.
        let overlap = r.p1_interval_violations();
        assert!(
            overlap.is_empty(),
            "seed {seed}: validity intervals overlap with only A3 broken {:?}",
            &overlap[..overlap.len().min(3)]
        );
        p1 += r.p1_violations().len();
        rejected += r.fenced_rejected;
    }
    eprintln!("long pauses: {p1} P1 violations, {rejected} fenced writes rejected");
    if campaign() {
        // The oracle sees the timing violation, and the store turns away
        // stale fenced writes.
        assert!(p1 > 0, "no P1 violation found with long pauses");
        assert!(rejected > 0, "no stale fenced write was rejected");
    }
}

#[test]
fn a_fast_clock_breaks_p1_but_not_fencing() {
    let mut p1 = 0;
    let mut overlaps = 0;
    for seed in seeds() {
        let r = run(seed, Scenario::FastClock, 3, DURATION);
        overlaps += r.p1_interval_violations().len();
        assert!(
            r.p2_violations.is_empty(),
            "seed {seed}: P2 {:?}",
            r.p2_violations
        );
        assert!(
            r.p3_violations.is_empty(),
            "seed {seed}: P3 {:?}",
            r.p3_violations
        );
        p1 += r.p1_violations().len();
        eprintln!(
            "seed {seed}: takeovers {:?}, acquisitions {}",
            r.takeovers, r.acquisitions
        );
    }
    eprintln!("fast clock: {p1} P1 violations by acts, {overlaps} overlapping validity intervals");
    if campaign() {
        assert!(p1 > 0, "no P1 violation found with a 90% fast clock");
        assert!(
            overlaps > 0,
            "no validity overlap found with a 90% fast clock"
        );
    }
}

#[test]
fn a_seed_replays_exactly() {
    let a = run(7, Scenario::Nominal, 3, Duration::from_secs(20));
    let b = run(7, Scenario::Nominal, 3, Duration::from_secs(20));
    let key = |r: &lock_sim::Report| {
        (
            r.acquisitions,
            r.writes_applied,
            r.unknown_writes,
            r.fenced_applied,
            r.acts.len(),
        )
    };
    assert_eq!(key(&a), key(&b));
    assert_eq!(
        a.acts
            .iter()
            .map(|x| (x.owner, x.fence, x.at))
            .collect::<Vec<_>>(),
        b.acts
            .iter()
            .map(|x| (x.owner, x.fence, x.at))
            .collect::<Vec<_>>()
    );
}

#[test]
fn holder_crashes_are_followed_by_a_takeover_within_p9() {
    let mut checked = 0;
    for seed in seeds() {
        let r = run(seed, Scenario::Crashes, 3, DURATION);
        assert!(
            r.p9_violations.is_empty(),
            "seed {seed}: P9 (crash time, time to next acquisition) {:?}",
            &r.p9_violations[..r.p9_violations.len().min(3)]
        );
        assert!(r.p1_interval_violations().is_empty(), "seed {seed}: P1");
        assert!(r.p2_violations.is_empty() && r.p3_violations.is_empty());
        checked += r.p9_checked;
    }
    eprintln!("crashes: P9 checked after {checked} holder crashes");
    if campaign() {
        assert!(checked > 0, "no holder crash to check P9 on");
    }
}

/// Clients drop `acquire` and `release` futures at random points. The lock
/// stays safe (P1 to P3), and the dropped sessions do not stop others from
/// acquiring. The model monitor replays the same runs in
/// `tests/monitor.rs` (`cancelling_runs_follow_the_model`).
#[test]
fn cancelling_clients_keep_p1_p2_p3() {
    let (mut acquires, mut releases, mut acquisitions) = (0, 0, 0);
    for seed in seeds() {
        let r = run_with(
            seed,
            Scenario::Nominal,
            3,
            DURATION,
            RunOptions {
                cancels: true,
                ..RunOptions::default()
            },
        );
        assert!(
            r.p2_violations.is_empty(),
            "seed {seed}: P2 {:?}",
            r.p2_violations
        );
        assert!(
            r.p3_violations.is_empty(),
            "seed {seed}: P3 {:?}",
            r.p3_violations
        );
        let overlap = r.p1_interval_violations();
        assert!(
            overlap.is_empty(),
            "seed {seed}: P1 (validity intervals overlap) {:?}",
            &overlap[..overlap.len().min(3)]
        );
        let p1 = r.p1_violations();
        assert!(
            p1.is_empty(),
            "seed {seed}: P1 (acts) {:?}",
            &p1[..p1.len().min(3)]
        );
        assert!(
            r.client_errors.is_empty(),
            "seed {seed}: {:?}",
            r.client_errors
        );
        acquires += r.cancelled_acquires;
        releases += r.cancelled_releases;
        acquisitions += r.acquisitions;
    }
    eprintln!(
        "cancels: {acquires} acquires and {releases} releases dropped, {acquisitions} acquisitions"
    );
    // Non-vacuity.
    assert!(acquisitions > 0);
    if campaign() && seeds().len() >= 16 {
        assert!(acquires > 0, "no acquire was cancelled");
        assert!(releases > 0, "no release was cancelled");
    }
}
