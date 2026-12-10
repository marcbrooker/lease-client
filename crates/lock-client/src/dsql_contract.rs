//! The store-adapter contract (docs/spec.md 1.4) for `DsqlStore`: every
//! combination of answers to the statements of one `cas` or `fenced` call,
//! against the scripted Postgres server, checked against what each outcome
//! promises. The script is a stateful model of the lock table: it applies a
//! write when its condition holds and the answer says the server got that
//! far, and it knows whether the call's write took effect.

use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

use super::fake_pg::{start, Answer, Val};
use super::*;
use crate::Record;

/// What the server does with one statement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ans {
    /// Do it (apply a write if its condition holds) and answer truthfully.
    Normal,
    /// Do it, then drop the connection before answering.
    AppliedThenDrop,
    /// Do it, then answer with this SQLSTATE: the server committed, and the
    /// error came after (40003 completion unknown, XX000 internal error).
    AppliedThenError(&'static str),
    /// Not done: drop the connection.
    Dropped,
    /// Not done: this SQLSTATE.
    Error(&'static str),
}

const CAS_WRITE: [Ans; 9] = [
    Ans::Normal,
    Ans::AppliedThenDrop,
    Ans::AppliedThenError("40003"),
    Ans::AppliedThenError("XX000"),
    Ans::Dropped,
    Ans::Error("40001"),
    Ans::Error("53300"),
    Ans::Error("42501"),
    Ans::Error("XX000"),
];
const READ: [Ans; 4] = [
    Ans::Normal,
    Ans::Dropped,
    Ans::Error("53300"),
    Ans::Error("42501"),
];
const BEGIN: [Ans; 4] = [
    Ans::Normal,
    Ans::Dropped,
    Ans::Error("53300"),
    Ans::Error("42501"),
];
const LOCK_ROW: [Ans; 4] = [
    Ans::Normal,
    Ans::Dropped,
    Ans::Error("40001"),
    Ans::Error("42501"),
];
const USER: [Ans; 4] = [
    Ans::Normal,
    Ans::Dropped,
    Ans::Error("40001"),
    Ans::Error("23505"),
];
const COMMIT: [Ans; 7] = [
    Ans::Normal,
    Ans::AppliedThenDrop,
    Ans::AppliedThenError("40003"),
    Ans::Dropped,
    Ans::Error("40001"),
    Ans::Error("42501"),
    Ans::Error("XX000"),
];
const ROLLBACK: [Ans; 2] = [Ans::Normal, Ans::Dropped];

const ME: u64 = 1;

fn stored(owner: u64, fence: u64, version: u64, writer: u64) -> StoredRecord {
    StoredRecord {
        record: Record {
            owner,
            fence,
            version,
            released: false,
            writer,
        },
        lease_ms: 10_000,
    }
}

fn row(r: &StoredRecord) -> Vec<(&'static str, Val)> {
    vec![
        ("owner", Val::Int(r.record.owner as i64)),
        ("fence", Val::Int(r.record.fence as i64)),
        ("version", Val::Int(r.record.version as i64)),
        ("released", Val::Bool(r.record.released)),
        ("writer", Val::Int(r.record.writer as i64)),
        ("lease_ms", Val::Int(r.lease_ms as i64)),
    ]
}

/// The answer to a statement that was done: `ok` if it went through,
/// else the failure the answer names.
fn done(a: Ans, ok: Answer) -> Answer {
    match a {
        Ans::Normal => ok,
        Ans::AppliedThenDrop | Ans::Dropped => Answer::Drop,
        Ans::AppliedThenError(c) | Ans::Error(c) => Answer::Error(c),
    }
}

fn applies(a: Ans) -> bool {
    matches!(
        a,
        Ans::Normal | Ans::AppliedThenDrop | Ans::AppliedThenError(_)
    )
}

/// A store with one connection to a server running `script`.
async fn store_on(script: impl Fn(&str, bool) -> Answer + Send + Sync + 'static) -> DsqlStore {
    let (port, _log) = start(Arc::new(script)).await;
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
    let client = PgConn::spawn(client, conn);
    s.conn.install(client).await;
    s
}

#[derive(Default)]
struct CasModel {
    record: Option<StoredRecord>,
    applied: usize,
}

#[derive(Default, Debug)]
struct Seen(BTreeMap<String, usize>);

impl Seen {
    fn note(&mut self, what: String) {
        *self.0.entry(what).or_default() += 1;
    }
    fn require(&self, all: &[&str]) {
        for must in all {
            assert!(
                self.0.contains_key(*must),
                "never reached: {must}; saw {self:?}"
            );
        }
    }
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn every_cas_outcome_keeps_its_promise() {
    let other = stored(2, 3, 3, 77);
    let newer = stored(2, 4, 4, 78);
    // (stored record, expected version): the condition holds or fails.
    let starts = [(None, None), (Some(other), Some(3)), (Some(newer), Some(3))];
    let mut seen = Seen::default();
    let mut cases = tokio::task::JoinSet::new();
    for (start, expect) in starts {
        let v = expect.map_or(1, |v| v + 1);
        let new = stored(ME, v, v, 5);
        for write in CAS_WRITE {
            for read in READ {
                cases.spawn(async move {
                    let model = Arc::new(Mutex::new(CasModel {
                        record: start,
                        applied: 0,
                    }));
                    let m = model.clone();
                    let s = store_on(move |sql, describe| {
                        let mut m = m.lock().unwrap();
                        if sql.starts_with("SELECT") {
                            if describe {
                                return Answer::Rows(vec![row(&stored(0, 0, 0, 0))]);
                            }
                            let rows = m.record.iter().map(row).collect();
                            return done(read, Answer::Rows(rows));
                        }
                        if describe {
                            return Answer::Count(0);
                        }
                        // The conditional INSERT or UPDATE.
                        let holds = lock_core::condition_holds(expect, m.record.map(|r| r.record));
                        if holds && applies(write) {
                            m.record = Some(new);
                            m.applied += 1;
                        }
                        done(write, Answer::Count(u64::from(holds)))
                    })
                    .await;
                    let out = s.cas("k", expect, new).await;
                    let m = model.lock().unwrap();
                    let ctx = format!(
                    "start {start:?}, expect {expect:?}, write {write:?}, read {read:?}: {out:?}"
                );
                    assert!(m.applied <= 1, "{ctx}");
                    let kind = match &out {
                        CasOutcome::Ok => {
                            assert_eq!(m.applied, 1, "{ctx}: Ok, but not applied");
                            "Ok"
                        }
                        CasOutcome::Conflict(r) => {
                            assert!(
                                !lock_core::condition_holds(expect, r.map(|r| r.record)),
                                "{ctx}: a Conflict whose record satisfies the condition"
                            );
                            assert_eq!(
                                *r, m.record,
                                "{ctx}: the Conflict's record is not the store's"
                            );
                            assert!(
                                m.applied == 0 || *r == Some(new),
                                "{ctx}: applied, but the Conflict does not carry this write"
                            );
                            "Conflict"
                        }
                        CasOutcome::Fatal(_) => {
                            assert_eq!(m.applied, 0, "{ctx}: Fatal, but applied");
                            "Fatal"
                        }
                        CasOutcome::Unknown(_) => "Unknown",
                    };
                    format!("{kind}, applied {}", m.applied)
                });
            }
        }
    }
    while let Some(r) = cases.join_next().await {
        seen.note(r.unwrap());
    }
    println!("{seen:?}");
    seen.require(&[
        "Ok, applied 1",
        "Conflict, applied 0",
        "Conflict, applied 1",
        "Fatal, applied 0",
        "Unknown, applied 0",
        "Unknown, applied 1",
    ]);
}

/// The one outcome `fenced` must give for each combination of answers
/// (issue #38): the README's outcome table, case by case. Before COMMIT is
/// sent nothing can have applied, so nothing there is `Unknown`; a lock row
/// that matched no rows is `Rejected`, whatever ROLLBACK answers; at COMMIT,
/// only an OCC abort (40001) says `Retry` and only a fatal SQLSTATE says
/// `Fatal`, since anything else may come after the server committed.
fn fenced_label(lock_held: bool, begin: Ans, lock: Ans, user: Ans, commit: Ans) -> &'static str {
    fn before(a: Ans) -> Option<&'static str> {
        match a {
            Ans::Normal => None,
            Ans::Error("42501") => Some("Fatal"),
            Ans::Dropped | Ans::Error(_) => Some("Retry"),
            Ans::AppliedThenDrop | Ans::AppliedThenError(_) => {
                unreachable!("not an answer before COMMIT: {a:?}")
            }
        }
    }
    if let Some(l) = before(begin).or_else(|| before(lock)) {
        return l;
    }
    if !lock_held {
        return "Rejected";
    }
    if let Some(l) = before(user) {
        return l;
    }
    match commit {
        Ans::Normal => "Applied",
        Ans::Error("40001") => "Retry",
        Ans::Error("42501") => "Fatal",
        _ => "Unknown",
    }
}

#[derive(Default)]
struct TxModel {
    committed: usize,
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn every_fenced_outcome_keeps_its_promise() {
    let guard = FenceGuard {
        key: "k".into(),
        owner: ME,
        fence: 3,
    };
    let mut seen = Seen::default();
    let mut cases = tokio::task::JoinSet::new();
    for lock_held in [true, false] {
        for begin in BEGIN {
            for lock in LOCK_ROW {
                for user in USER {
                    for commit in COMMIT {
                        for rollback in ROLLBACK {
                            let guard = guard.clone();
                            cases.spawn(async move {
                            let user_sql = "INSERT INTO resource (id) VALUES ('r')";
                            let model = Arc::new(Mutex::new(TxModel::default()));
                            let m = model.clone();
                            let s = store_on(move |sql, describe| {
                                if describe {
                                    return Answer::Count(0);
                                }
                                let verb =
                                    sql.split_whitespace().next().unwrap_or("").to_uppercase();
                                match verb.as_str() {
                                    "BEGIN" | "START" => done(begin, Answer::Count(0)),
                                    "UPDATE" => done(lock, Answer::Count(u64::from(lock_held))),
                                    "INSERT" => done(user, Answer::Count(1)),
                                    "COMMIT" => {
                                        if applies(commit) {
                                            m.lock().unwrap().committed += 1;
                                        }
                                        done(commit, Answer::Count(0))
                                    }
                                    "ROLLBACK" => done(rollback, Answer::Count(0)),
                                    other => panic!("unexpected statement {other}: {sql}"),
                                }
                            })
                            .await;
                            let out = s.fenced(&guard, vec![Statement::new(user_sql)]).await;
                            let committed = model.lock().unwrap().committed;
                            let ctx = format!(
                                "lock held {lock_held}, BEGIN {begin:?}, lock row {lock:?}, \
                                 statement {user:?}, COMMIT {commit:?}, ROLLBACK {rollback:?}: {out:?}"
                            );
                            assert!(committed <= 1, "{ctx}");
                            assert!(
                                committed == 0 || lock_held,
                                "{ctx}: committed without the lock"
                            );
                            let kind = match &out {
                                FencedOutcome::Applied => {
                                    assert_eq!(committed, 1, "{ctx}: Applied, but not committed");
                                    "Applied"
                                }
                                FencedOutcome::Rejected => {
                                    assert_eq!(committed, 0, "{ctx}: Rejected, but committed");
                                    "Rejected"
                                }
                                FencedOutcome::Retry(_) => {
                                    assert_eq!(committed, 0, "{ctx}: Retry, but committed");
                                    "Retry"
                                }
                                FencedOutcome::Fatal(_) => {
                                    assert_eq!(committed, 0, "{ctx}: Fatal, but committed");
                                    "Fatal"
                                }
                                FencedOutcome::Unknown(_) => "Unknown",
                            };
                            let want = fenced_label(lock_held, begin, lock, user, commit);
                            assert_eq!(kind, want, "{ctx}: the wrong outcome");
                            format!("{kind}, applied {committed}")
                            });
                        }
                    }
                }
            }
        }
    }
    while let Some(r) = cases.join_next().await {
        seen.note(r.unwrap());
    }
    println!("{seen:?}");
    seen.require(&[
        "Applied, applied 1",
        "Rejected, applied 0",
        "Retry, applied 0",
        "Fatal, applied 0",
        "Unknown, applied 0",
        "Unknown, applied 1",
    ]);
}
