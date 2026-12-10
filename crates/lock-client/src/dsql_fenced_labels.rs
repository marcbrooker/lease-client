//! Issue #38: `fenced` outcomes when the transaction fails before COMMIT is
//! sent (reproducer from the issue, plus a wrong-type parameter).
use std::sync::Arc;

use super::fake_pg::{start, Answer, Log};
use super::*;

async fn store(script: impl Fn(&str, bool) -> Answer + Send + Sync + 'static) -> (DsqlStore, Log) {
    let (port, log) = start(Arc::new(script)).await;
    let sdk = SdkConfig::builder()
        .behavior_version(aws_config::BehaviorVersion::latest())
        .build();
    let s = DsqlStore::new(sdk, "127.0.0.1", "us-east-1", "lock_client", "locks").unwrap();
    let mut cfg = tokio_postgres::Config::new();
    cfg.host("127.0.0.1")
        .port(port)
        .user("lock_client")
        .dbname("postgres")
        .ssl_mode(tokio_postgres::config::SslMode::Disable);
    let (client, conn) = cfg.connect(tokio_postgres::NoTls).await.unwrap();
    s.conn.install(PgConn::spawn(client, conn)).await;
    (s, log)
}

/// Runs one fenced statement; `lock_rows` is what the lock-row UPDATE
/// matches, and the statement starting with `at` gets `bad`.
async fn run(
    at: &'static str,
    bad: Answer,
    lock_rows: u64,
    st: Statement,
) -> (FencedOutcome, Vec<String>) {
    let (s, log) = store(move |sql, _| {
        if sql.starts_with(at) {
            bad.clone()
        } else if sql.starts_with("UPDATE locks") {
            Answer::Count(lock_rows)
        } else {
            Answer::Count(1)
        }
    })
    .await;
    let guard = FenceGuard {
        key: "k".into(),
        owner: 1,
        fence: 3,
    };
    let out = s.fenced(&guard, vec![st]).await;
    let ran = log.lock().unwrap().clone();
    assert!(
        !ran.iter().any(|q| q.starts_with("COMMIT")),
        "COMMIT was sent: {ran:?}"
    );
    (out, ran)
}

fn insert() -> Statement {
    Statement::new("INSERT INTO resource (v) VALUES (1)")
}

#[tokio::test]
async fn fenced_failures_before_commit_are_labelled_precisely() {
    let mut wrong = vec![];
    // Lock held; the connection drops before COMMIT: nothing applied.
    for at in ["START", "UPDATE locks", "INSERT"] {
        let (out, ran) = run(at, Answer::Drop, 1, insert()).await;
        if !matches!(out, FencedOutcome::Retry(_)) {
            wrong.push(format!("drop at {at}: {out:?}, want Retry; ran {ran:?}"));
        }
    }
    // Lock lost (0 rows); the ROLLBACK fails: the lock check failed.
    for (name, bad) in [("drop", Answer::Drop), ("57P01", Answer::Error("57P01"))] {
        let (out, ran) = run("ROLLBACK", bad, 0, insert()).await;
        if !matches!(out, FencedOutcome::Rejected) {
            wrong.push(format!(
                "lock lost, ROLLBACK {name}: {out:?}, want Rejected; ran {ran:?}"
            ));
        }
    }
    // A missing parameter, or one of the wrong type, fails in the client
    // before the statement runs, and would fail the same way again.
    let short = Statement::new("UPDATE acct SET v = $2 WHERE id = $1").bind("a".to_string());
    let typed = Statement::new("UPDATE locks SET fence = $1 WHERE key = $2")
        .bind("not a number".to_string())
        .bind("k".to_string());
    for (name, st) in [("missing parameter", short), ("wrong type", typed)] {
        let (out, ran) = run("NONE", Answer::Count(1), 1, st).await;
        if !matches!(out, FencedOutcome::Fatal(_)) {
            wrong.push(format!("{name}: {out:?}, want Fatal; ran {ran:?}"));
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// After a lost lock whose ROLLBACK failed with the connection still open,
/// the connection is not reused: the next call connects again, so it does
/// not run inside the old transaction.
#[tokio::test]
async fn a_failed_rollback_does_not_leave_its_connection_in_use() {
    use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
    let script = |sql: &str, _| {
        if sql.starts_with("ROLLBACK") {
            Answer::Error("XX000")
        } else if sql.starts_with("UPDATE locks") {
            Answer::Count(0)
        } else {
            Answer::Count(1)
        }
    };
    let (port, _log) = start(Arc::new(script)).await;
    let (mut s, _) = store(script).await;
    let connects = Arc::new(AtomicUsize::new(0));
    let n = connects.clone();
    s.conn.set_connector(Arc::new(move || {
        let n = n.clone();
        Box::pin(async move {
            n.fetch_add(1, SeqCst);
            let to = format!("host=127.0.0.1 port={port} user=lock_client sslmode=disable");
            let (client, conn) = tokio_postgres::connect(&to, tokio_postgres::NoTls)
                .await
                .map_err(|e| StoreError::Transient(e.to_string()))?;
            Ok(PgConn::spawn(client, conn))
        })
    }));
    let guard = FenceGuard {
        key: "k".into(),
        owner: 1,
        fence: 3,
    };
    for _ in 0..2 {
        let out = s.fenced(&guard, vec![insert()]).await;
        assert!(matches!(out, FencedOutcome::Rejected), "{out:?}");
    }
    assert_eq!(
        connects.load(SeqCst),
        1,
        "the connection whose ROLLBACK failed was used again"
    );
}
