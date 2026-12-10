//! Issue #39: a runtime shut down while a `Lease` is held, at each point
//! the renewal task can be in. Whatever the point, `status()`, `guard()`
//! and `is_valid()` agree that the session is over.
use std::time::Duration;

use distributed_lock_client::*;

fn runtime() -> tokio::runtime::Runtime {
    tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap()
}

fn assert_over(lease: &Lease, when: &str) {
    let seen = (lease.status(), lease.guard(), lease.is_valid());
    assert!(
        matches!(seen, (LeaseStatus::Failed(_), None, false)),
        "{when}: status, guard, is_valid: {seen:?}"
    );
}

/// Reproducer from the issue: `acquire` returns before the spawned renewal
/// task has run, so the task is dropped without ever being polled.
#[test]
fn no_guard_or_validity_after_shutdown_before_the_task_runs() {
    let rt = runtime();
    let client = LockClient::with_owner(MemStore::new(), Config::default(), 1).unwrap();
    let lease = rt.block_on(async {
        client
            .acquire("k", Duration::from_secs(10))
            .await
            .unwrap()
            .unwrap()
    });
    drop(rt);
    assert_over(&lease, "shut down before the first poll");
}

/// The same, shut down with `shutdown_timeout`, and with
/// `shutdown_background`.
#[test]
fn every_way_of_shutting_down_before_the_first_poll() {
    for how in ["timeout", "background"] {
        let rt = runtime();
        let client = LockClient::with_owner(MemStore::new(), Config::default(), 1).unwrap();
        let lease = rt.block_on(async {
            client
                .acquire("k", Duration::from_secs(10))
                .await
                .unwrap()
                .unwrap()
        });
        match how {
            "timeout" => rt.shutdown_timeout(Duration::ZERO),
            _ => rt.shutdown_background(),
        }
        assert_over(&lease, how);
    }
}

/// After the task has been polled once, and while it sleeps until its
/// first heartbeat.
#[test]
fn no_guard_or_validity_after_shutdown_once_the_task_has_run() {
    for yields in [1, 10] {
        let rt = runtime();
        let client = LockClient::with_owner(MemStore::new(), Config::default(), 1).unwrap();
        let lease = rt.block_on(async {
            let l = client
                .acquire("k", Duration::from_secs(10))
                .await
                .unwrap()
                .unwrap();
            for _ in 0..yields {
                tokio::task::yield_now().await;
            }
            assert!(l.guard().is_some() && l.status() == LeaseStatus::Held);
            l
        });
        drop(rt);
        assert_over(&lease, &format!("shut down after {yields} yields"));
    }
}
