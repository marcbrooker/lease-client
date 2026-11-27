//! A seed must replay exactly in a fresh process, not just twice in one:
//! `LOCK_SIM_SEED=s` is how a CI failure is reproduced.
//!
//! The parent test runs `report_child` in two fresh processes of this test
//! binary and compares the complete reports.

use std::process::Command;
use std::time::Duration;

use lock_sim::{run, Scenario};

const CHILD: &str = "LOCK_SIM_REPLAY_CHILD";

/// Prints the full report for one seed. Does nothing unless run as a child.
#[test]
fn report_child() {
    let Ok(seed) = std::env::var(CHILD) else {
        return;
    };
    let scenario = match std::env::var("LOCK_SIM_REPLAY_SCENARIO").as_deref() {
        Ok("LongPauses") => Scenario::LongPauses,
        Ok("FastClock") => Scenario::FastClock,
        _ => Scenario::Nominal,
    };
    let secs = std::env::var("LOCK_SIM_REPLAY_SECS").map_or(20, |s| s.parse().unwrap());
    let r = run(
        seed.parse().unwrap(),
        scenario,
        3,
        Duration::from_secs(secs),
    );
    println!("REPORT {r:?}");
}

/// Starts `report_child` for one seed in a fresh process.
fn spawn_child(seed: u64, scenario: &str) -> std::process::Child {
    Command::new(std::env::current_exe().unwrap())
        .args([
            "report_child",
            "--exact",
            "--nocapture",
            "--test-threads",
            "1",
        ])
        .env(CHILD, seed.to_string())
        .env("LOCK_SIM_REPLAY_SCENARIO", scenario)
        .env("LOCK_SIM_REPLAY_SECS", "60")
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap()
}

fn report_of(child: std::process::Child) -> String {
    let out = child.wait_with_output().unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8(out.stdout).unwrap();
    stdout
        .lines()
        .find_map(|l| l.split_once("REPORT ").map(|(_, r)| r))
        .unwrap_or_else(|| panic!("no report in child output:\n{stdout}"))
        .to_string()
}

#[test]
fn a_seed_replays_across_processes() {
    // Before nonces were seeded and the holder's select! made biased, at
    // least one of these seeds differed between fresh processes in every
    // run of this test.
    let cases: Vec<(u64, &str)> = (0..8)
        .map(|s| (s, "Nominal"))
        .chain((0..4).map(|s| (s, "LongPauses")))
        .chain((0..4).map(|s| (s, "FastClock")))
        .collect();
    // Two fresh processes per case, all running at once.
    let children: Vec<_> = cases
        .iter()
        .map(|&(seed, scenario)| (spawn_child(seed, scenario), spawn_child(seed, scenario)))
        .collect();
    for ((seed, scenario), (a, b)) in cases.into_iter().zip(children) {
        let (a, b) = (report_of(a), report_of(b));
        assert!(
            a == b,
            "seed {seed} ({scenario}) differs across processes:\n{a}\n---\n{b}"
        );
    }
}

/// Prints a seed's timing, for debugging a failure:
/// `SEED=s cargo test -p lock-sim --release --test replay print_timing -- --ignored --nocapture`.
#[test]
#[ignore]
fn print_timing() {
    let seed: u64 = std::env::var("SEED").unwrap().parse().unwrap();
    let t = lock_sim::timing(seed, Scenario::Crashes, 3);
    for c in &t.clients {
        eprintln!("{c:?} hold {:?}", c.hold());
    }
    eprintln!(
        "latency {:?} p9 {:?}",
        t.max_latency,
        lock_sim::p9_bound(
            &t.clients
                .iter()
                .copied()
                .max_by_key(|c| c.heartbeat_period)
                .unwrap()
        )
    );
}
