//! Conformance tests against a real Aurora DSQL cluster. Opt-in:
//!
//! ```sh
//! LOCK_CLIENT_DSQL_ENDPOINT=<id>.dsql.us-west-2.on.aws AWS_REGION=us-west-2 \
//! LOCK_CLIENT_DSQL_IAM_ARN=arn:aws:iam::<account>:role/<role> \
//!   cargo test -p distributed-lock-client --features dsql --test dsql -- --ignored
//! ```
//!
//! The race tests need the test hooks (`cfg(distributed_lock_test_hooks)`,
//! which this repository's .cargo/config.toml sets); without them only the
//! life-cycle test is built.
//!
//! Setup runs as `admin` (the caller needs `dsql:DbConnectAdmin`): it creates
//! the tables `lock_client_it_records`, `lock_client_it_resource` and
//! `lock_client_it_log`, and the login role `lock_client_it`, mapped to
//! `LOCK_CLIENT_DSQL_IAM_ARN` (the IAM role or user the tests run as) and
//! granted `SELECT`, `INSERT` and `UPDATE` on those tables. The lock clients
//! then connect as `lock_client_it` with `dsql:DbConnect`. Rows go under a
//! fresh key prefix. It deletes nothing.
#![cfg(feature = "dsql")]

use std::sync::Arc;
use std::time::Duration;

use distributed_lock_client::dsql::{DsqlAdmin, DsqlStore, Statement};
use distributed_lock_client::*;

fn cfg() -> Config {
    Config {
        lease: Duration::from_secs(4),
        max_clock_rate_error_ppm: 1_000,
        max_pause: Duration::from_millis(500),
        heartbeat_period: Duration::from_millis(800),
        // max(heartbeat, rpc_timeout) + rpc_timeout must fit the 3.49 s
        // hold window (Config::validate).
        rpc_timeout: Duration::from_millis(1_500),
        retry_backoff: Duration::from_millis(100),
    }
}

/// Runs without the service: the tests below must not fail at
/// `LockClient::new` on their own `Config` (issue #13).
#[test]
fn the_config_is_accepted() {
    cfg().validate().unwrap();
}

const ROLE: &str = "lock_client_it";
const RECORDS: &str = "lock_client_it_records";
/// The tables fenced writes touch.
const RESOURCES: [&str; 2] = ["lock_client_it_resource", "lock_client_it_log"];

/// The one-time administrative setup, then a store connected as the
/// least-privilege role. Idempotent.
async fn store() -> DsqlStore {
    let endpoint =
        std::env::var("LOCK_CLIENT_DSQL_ENDPOINT").expect("set LOCK_CLIENT_DSQL_ENDPOINT");
    let arn = std::env::var("LOCK_CLIENT_DSQL_IAM_ARN")
        .expect("set LOCK_CLIENT_DSQL_IAM_ARN to the IAM role or user ARN the tests run as");
    let region = std::env::var("AWS_REGION").unwrap_or_else(|_| "us-west-2".into());
    let sdk = aws_config::load_from_env().await;
    let admin = DsqlAdmin::connect(&sdk, &endpoint, &region).await.unwrap();
    admin.create_lock_table(RECORDS).await.unwrap();
    admin
        .batch_execute(
            "CREATE TABLE IF NOT EXISTS lock_client_it_resource \
             (key text PRIMARY KEY, value bigint NOT NULL)",
        )
        .await
        .unwrap();
    admin
        .batch_execute(
            "CREATE TABLE IF NOT EXISTS lock_client_it_log \
             (id text PRIMARY KEY, fence bigint NOT NULL, owner bigint NOT NULL)",
        )
        .await
        .unwrap();
    admin.create_role(ROLE, &arn).await.unwrap();
    admin.grant_lock_table(ROLE, RECORDS).await.unwrap();
    for t in RESOURCES {
        admin
            .batch_execute(&format!("GRANT SELECT, INSERT, UPDATE ON {t} TO {ROLE}"))
            .await
            .unwrap();
    }
    DsqlStore::new(sdk, endpoint, region, ROLE, RECORDS).unwrap()
}

#[tokio::test]
#[ignore]
async fn dsql_life_cycle() {
    let store = Arc::new(store().await);
    let run = random_id();
    let key = format!("lock-client-it/{run}/lock");
    let resource = format!("lock-client-it/{run}/resource");

    let a = LockClient::new(store.clone(), cfg()).unwrap();
    let b = LockClient::new(store.clone(), cfg()).unwrap();

    let lease = a
        .acquire(&key, Duration::from_secs(10))
        .await
        .unwrap()
        .unwrap();
    assert_eq!(lease.fence(), 1);
    let rec = b.read(&key).await.unwrap().unwrap();
    assert_eq!(rec.record.owner, a.owner());

    tokio::time::sleep(Duration::from_secs(3)).await;
    assert!(lease.is_valid());
    assert!(b.read(&key).await.unwrap().unwrap().record.version > rec.record.version);

    // Fenced write: the transaction writes the lock row, so a concurrent
    // steal conflicts with it at commit (A6).
    let guard = lease.guard().unwrap();
    let insert = "INSERT INTO lock_client_it_resource (key, value) VALUES ($1, $2) \
                  ON CONFLICT (key) DO UPDATE SET value = excluded.value";
    let v1: i64 = 1;
    assert_eq!(
        store
            .fenced(
                &guard,
                vec![Statement::new(insert).bind(resource.clone()).bind(v1)]
            )
            .await,
        FencedOutcome::Applied
    );

    assert!(b
        .acquire(&key, Duration::from_secs(2))
        .await
        .unwrap()
        .is_none());

    drop(lease);
    let last_a = b.read(&key).await.unwrap().unwrap().record.version;
    let lease_b = b
        .acquire(&key, Duration::from_secs(20))
        .await
        .unwrap()
        .unwrap();
    assert!(lease_b.fence() > last_a);

    let v99: i64 = 99;
    assert_eq!(
        store
            .fenced(
                &guard,
                vec![Statement::new(insert).bind(resource.clone()).bind(v99)]
            )
            .await,
        FencedOutcome::Rejected
    );

    lease_b.release().await.unwrap();
    let lease_a = a
        .acquire(&key, Duration::from_secs(10))
        .await
        .unwrap()
        .unwrap();
    lease_a.release().await.unwrap();
}

/// How the old holder's fenced transaction checks the lock row in `race`.
#[cfg(distributed_lock_test_hooks)]
#[derive(Clone, Copy)]
enum Check {
    /// `DsqlStore::fenced` itself: a no-op update of the lock row (A6).
    Production,
    /// A mutant written here, not in the store: it only reads the lock row,
    /// which is open to write skew under snapshot isolation (Veil mutation 8).
    ReadOnlyMutant,
}

/// The read-only mutant of `DsqlStore::fenced`, as independent SQL on its own
/// connection. Pauses after the lock-row read like `fenced_with_pause`.
#[cfg(distributed_lock_test_hooks)]
async fn read_only_fenced(
    store: &DsqlStore,
    guard: &FenceGuard,
    insert: &str,
    id: &str,
    reached: tokio::sync::oneshot::Sender<()>,
    resume: tokio::sync::oneshot::Receiver<()>,
) -> FencedOutcome {
    let mut client = store.connect_for_tests().await.unwrap();
    let r: Result<bool, tokio_postgres::Error> = async {
        let tx = client.transaction().await?;
        let (fence, owner) = (guard.fence as i64, guard.owner as i64);
        let rows = tx
            .query(
                "SELECT 1 FROM lock_client_it_records \
                 WHERE key = $1 AND owner = $2 AND fence = $3 AND released = false",
                &[&guard.key, &owner, &fence],
            )
            .await?;
        if rows.len() != 1 {
            return Ok(false);
        }
        let _ = reached.send(());
        let _ = resume.await;
        tx.execute(insert, &[&id, &fence, &owner]).await?;
        tx.commit().await?;
        Ok(true)
    }
    .await;
    match r {
        Ok(true) => FencedOutcome::Applied,
        Ok(false) => FencedOutcome::Rejected,
        Err(e) => FencedOutcome::Retry(format!("{e:?}")),
    }
}

/// Races a takeover against an open fenced transaction (assumption A6):
///
/// 1. A holds the lock, stops heartbeating, and starts a fenced write. Its
///    transaction checks the lock row, then pauses before its own write and
///    commit.
/// 2. B waits out the lease, takes the lock (its conditional write to the
///    lock row commits), and commits a fenced write with the new fence.
/// 3. A resumes and tries to commit a write carrying the old fence.
///
/// The writes go to different rows of a log table, so the lock row is the
/// only thing the two transactions could conflict on. Returns A's and B's
/// outcomes and their fences.
#[cfg(distributed_lock_test_hooks)]
async fn race(check: Check) -> (FencedOutcome, FencedOutcome, u64, u64) {
    // A's transaction stays open while B waits out a lease, longer than
    // the default fenced timeout.
    let store_a = Arc::new(store().await.with_fenced_timeout(Duration::from_secs(60)));
    let store_b = Arc::new(store().await); // a separate connection
    let run = random_id();
    let key = format!("lock-client-it/{run}/skew");
    let insert = "INSERT INTO lock_client_it_log (id, fence, owner) VALUES ($1, $2, $3)";

    let a = LockClient::new(store_a.clone(), cfg()).unwrap();
    let b = LockClient::new(store_b.clone(), cfg()).unwrap();
    let lease_a = a
        .acquire(&key, Duration::from_secs(10))
        .await
        .unwrap()
        .unwrap();
    let guard_a = lease_a.guard().unwrap();
    drop(lease_a); // A stops heartbeating but still believes it may write

    let (reached_tx, reached_rx) = tokio::sync::oneshot::channel();
    let (resume_tx, resume_rx) = tokio::sync::oneshot::channel();
    let task_a = {
        let store_a = store_a.clone();
        let guard_a = guard_a.clone();
        let id = format!("{run}/a");
        tokio::spawn(async move {
            match check {
                Check::Production => {
                    let fence = guard_a.fence as i64;
                    let owner = guard_a.owner as i64;
                    store_a
                        .fenced_with_pause(
                            &guard_a,
                            vec![Statement::new(insert).bind(id).bind(fence).bind(owner)],
                            reached_tx,
                            resume_rx,
                        )
                        .await
                }
                Check::ReadOnlyMutant => {
                    read_only_fenced(&store_a, &guard_a, insert, &id, reached_tx, resume_rx).await
                }
            }
        })
    };
    reached_rx
        .await
        .expect("A's fenced transaction checked the lock row");

    let lease_b = b
        .acquire(&key, Duration::from_secs(20))
        .await
        .unwrap()
        .unwrap();
    let guard_b = lease_b.guard().unwrap();
    assert!(guard_b.fence > guard_a.fence);
    let id_b = format!("{run}/b");
    let (fence_b, owner_b) = (guard_b.fence as i64, guard_b.owner as i64);
    let out_b = store_b
        .fenced(
            &guard_b,
            vec![Statement::new(insert)
                .bind(id_b)
                .bind(fence_b)
                .bind(owner_b)],
        )
        .await;

    resume_tx.send(()).unwrap();
    let out_a = task_a.await.unwrap();
    lease_b.release().await.unwrap();
    (out_a, out_b, guard_a.fence, guard_b.fence)
}

#[cfg(distributed_lock_test_hooks)]
#[tokio::test]
#[ignore]
async fn dsql_fenced_write_cannot_commit_after_a_takeover() {
    let (out_a, out_b, fa, fb) = race(Check::Production).await;
    eprintln!("old holder (fence {fa}) after takeover (fence {fb}): {out_a:?}");
    assert_eq!(
        out_b,
        FencedOutcome::Applied,
        "the new holder's fenced write"
    );
    // A's transaction wrote the lock row, which B's takeover also wrote and
    // committed first: DSQL must abort A (OCC conflict, reported as Retry).
    assert!(
        matches!(out_a, FencedOutcome::Retry(_) | FencedOutcome::Rejected),
        "stale fence {fa} committed after fence {fb}: {out_a:?}"
    );
}

/// The same race with a fenced transaction that only reads the lock row. It
/// must show the write skew, or the test above would not prove anything.
#[cfg(distributed_lock_test_hooks)]
#[tokio::test]
#[ignore]
async fn dsql_read_only_lock_check_allows_write_skew() {
    let (out_a, out_b, fa, fb) = race(Check::ReadOnlyMutant).await;
    assert_eq!(out_b, FencedOutcome::Applied);
    assert_eq!(
        out_a,
        FencedOutcome::Applied,
        "expected the read-only check to let fence {fa} commit after fence {fb}"
    );
}

/// The lock role has only the privileges a lock client needs: a fenced
/// write that deletes lock records, and DDL, are refused.
#[cfg(distributed_lock_test_hooks)]
#[tokio::test]
#[ignore]
async fn dsql_lock_role_is_least_privilege() {
    let store = store().await;
    let c = LockClient::new(store, cfg()).unwrap();
    let key = format!("lock-client-it/{}/priv", random_id());
    let lease = c
        .acquire(&key, Duration::from_secs(10))
        .await
        .unwrap()
        .unwrap();
    let guard = lease.guard().unwrap();
    let delete = format!("DELETE FROM {RECORDS} WHERE key = $1");
    let out = c
        .store()
        .fenced(&guard, vec![Statement::new(delete).bind(key.clone())])
        .await;
    assert!(
        matches!(&out, FencedOutcome::Fatal(m) if m.contains("42501")),
        "DELETE on the lock table: {out:?}"
    );
    let client = c.store().connect_for_tests().await.unwrap();
    let ddl = client
        .batch_execute("CREATE TABLE lock_client_it_forbidden (k text PRIMARY KEY)")
        .await
        .expect_err("the lock role created a table");
    assert_eq!(
        ddl.code(),
        Some(&tokio_postgres::error::SqlState::INSUFFICIENT_PRIVILEGE),
        "{ddl:?}"
    );
    lease.release().await.unwrap();
}
