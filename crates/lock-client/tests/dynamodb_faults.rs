//! DynamoDB error handling, against a local fake DynamoDB endpoint.
//!
//! These tests run the real `DynamoStore` and the real AWS SDK (signing,
//! retries, error parsing) against a small HTTP server on 127.0.0.1 that
//! speaks DynamoDB's JSON protocol and fails in scripted ways: condition
//! failures with and without the old item, throttling, server errors, a
//! connection dropped before the response, fatal error codes, malformed
//! items, transaction cancellation reasons, and a write applied on the first
//! attempt whose response is lost, so the SDK's retry conflicts with it. They
//! need no AWS account and run in the default test suite with `--features
//! dynamodb`.
#![cfg(feature = "dynamodb")]

use std::collections::HashMap;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use aws_sdk_dynamodb::config::{Credentials, Region};
use aws_sdk_dynamodb::types::{
    AttributeValue, ConditionCheck, Delete, Put, TransactWriteItem, Update,
};
use distributed_lock_client::dynamodb::DynamoStore;
use distributed_lock_client::*;
use serde_json::{json, Value};
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::{TcpListener, TcpStream};

/// What the fake endpoint does with one request.
enum Reply {
    /// HTTP 200 with this JSON body.
    Ok(Value),
    /// An error: HTTP status, the DynamoDB error type, and extra fields.
    Err(u16, &'static str, Value),
    /// Close the connection without answering.
    Drop,
    /// Keep the connection open and never answer (a black hole).
    Hang,
    /// Send the status line and headers of a 200, then nothing more, with
    /// the connection left open.
    HangAfterHead,
}

type Handler = Arc<dyn Fn(&str, &Value) -> Reply + Send + Sync>;

/// Serves DynamoDB requests on a local port; `handler` gets the operation
/// (`PutItem`, `GetItem`, `TransactWriteItems`) and the request body.
async fn fake_dynamodb(handler: Handler) -> u16 {
    fake_dynamodb_counted(handler).await.0
}

/// `fake_dynamodb`, with a count of the connections open: accepted and not
/// yet closed by the client. A stalled endpoint keeps reading, and
/// discarding, until the client closes, so this counts what the client
/// leaves open.
async fn fake_dynamodb_counted(handler: Handler) -> (u16, Arc<AtomicUsize>) {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let port = listener.local_addr().unwrap().port();
    let open = Arc::new(AtomicUsize::new(0));
    let o = open.clone();
    tokio::spawn(async move {
        while let Ok((sock, _)) = listener.accept().await {
            o.fetch_add(1, Ordering::SeqCst);
            let (h, o) = (handler.clone(), o.clone());
            tokio::spawn(async move {
                serve(sock, h).await;
                o.fetch_sub(1, Ordering::SeqCst);
            });
        }
    });
    (port, open)
}

/// Reads and discards until the client closes the connection.
async fn silent_until_closed(sock: &mut TcpStream) {
    let mut buf = [0u8; 4096];
    while let Ok(n) = sock.read(&mut buf).await {
        if n == 0 {
            return;
        }
    }
}

async fn serve(mut sock: TcpStream, handler: Handler) {
    let mut buf = Vec::new();
    loop {
        // One HTTP/1.1 request: headers, then Content-Length bytes of body.
        let head_end = loop {
            if let Some(i) = buf.windows(4).position(|w| w == b"\r\n\r\n") {
                break i + 4;
            }
            let mut chunk = [0u8; 8192];
            match sock.read(&mut chunk).await {
                Ok(0) | Err(_) => return,
                Ok(n) => buf.extend_from_slice(&chunk[..n]),
            }
        };
        let head = String::from_utf8_lossy(&buf[..head_end]).to_string();
        let header = |name: &str| {
            head.lines().find_map(|l| {
                let (k, v) = l.split_once(':')?;
                k.trim()
                    .eq_ignore_ascii_case(name)
                    .then(|| v.trim().to_string())
            })
        };
        let len: usize = header("content-length")
            .and_then(|v| v.parse().ok())
            .unwrap_or(0);
        while buf.len() < head_end + len {
            let mut chunk = [0u8; 8192];
            match sock.read(&mut chunk).await {
                Ok(0) | Err(_) => return,
                Ok(n) => buf.extend_from_slice(&chunk[..n]),
            }
        }
        let body: Value =
            serde_json::from_slice(&buf[head_end..head_end + len]).unwrap_or(json!({}));
        buf.drain(..head_end + len);
        let target = header("x-amz-target").unwrap_or_default();
        let op = target.rsplit('.').next().unwrap_or("").to_string();
        let (status, json) = match handler(&op, &body) {
            Reply::Ok(v) => (200, v),
            Reply::Err(status, kind, extra) => {
                let mut v = json!({
                    "__type": format!("com.amazonaws.dynamodb.v20120810#{kind}"),
                    "message": format!("injected {kind}"),
                });
                if let (Value::Object(m), Value::Object(e)) = (&mut v, extra) {
                    m.extend(e);
                }
                (status, v)
            }
            Reply::Drop => return,
            Reply::Hang => {
                silent_until_closed(&mut sock).await;
                return;
            }
            Reply::HangAfterHead => {
                let head = "HTTP/1.1 200 X\r\ncontent-type: application/x-amz-json-1.0\r\n\
                            content-length: 100\r\n\r\n";
                let _ = sock.write_all(head.as_bytes()).await;
                silent_until_closed(&mut sock).await;
                return;
            }
        };
        let text = json.to_string();
        let resp = format!(
            "HTTP/1.1 {status} X\r\ncontent-type: application/x-amz-json-1.0\r\n\
             content-length: {}\r\n\r\n{text}",
            text.len()
        );
        if sock.write_all(resp.as_bytes()).await.is_err() {
            return;
        }
    }
}

/// A store whose SDK client talks to the fake endpoint, retrying up to
/// `attempts` times with a 1 ms backoff.
///
/// Each client gets its own retry partition, so its own retry quota. In
/// the SDK's default partition every client in the process shares one
/// quota, the earlier tests' retries use it up, and later sequences get
/// fewer attempts than they list (issue #37). The quota itself is wanted:
/// a client with one attempt is what a used-up quota looks like, and the
/// answer-sequence tests run one on purpose.
fn store(port: u16, attempts: u32) -> DynamoStore {
    use aws_sdk_dynamodb::config::retry::RetryPartition;
    let conf = aws_sdk_dynamodb::Config::builder()
        .retry_partition(RetryPartition::custom("dynamodb_faults").build())
        .behavior_version_latest()
        .region(Region::new("us-east-1"))
        .credentials_provider(Credentials::new("AKIDTEST", "SECRET", None, None, "test"))
        .endpoint_url(format!("http://127.0.0.1:{port}"))
        .retry_config(
            aws_sdk_dynamodb::config::retry::RetryConfig::standard()
                .with_max_attempts(attempts)
                .with_initial_backoff(Duration::from_millis(1)),
        )
        .build();
    DynamoStore::new(aws_sdk_dynamodb::Client::from_conf(conf), "locks")
}

fn record(owner: u64, fence: u64, version: u64, writer: u64) -> StoredRecord {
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

/// The DynamoDB JSON for a stored record.
fn item(r: &StoredRecord) -> Value {
    json!({
        "key": {"S": "k"},
        "owner": {"N": r.record.owner.to_string()},
        "fence": {"N": r.record.fence.to_string()},
        "version": {"N": r.record.version.to_string()},
        "released": {"BOOL": r.record.released},
        "writer": {"N": r.record.writer.to_string()},
        "lease_ms": {"N": r.lease_ms.to_string()},
    })
}

fn handler(f: impl Fn(&str, &Value) -> Reply + Send + Sync + 'static) -> Handler {
    Arc::new(f)
}

/// Every request gets `reply`; counts the requests.
async fn always(reply: fn() -> Reply) -> (DynamoStore, Arc<AtomicUsize>) {
    let n = Arc::new(AtomicUsize::new(0));
    let seen = n.clone();
    let port = fake_dynamodb(handler(move |_, _| {
        seen.fetch_add(1, Ordering::SeqCst);
        reply()
    }))
    .await;
    (store(port, 3), n)
}

#[tokio::test]
async fn a_failed_condition_carries_the_current_record() {
    let current = record(2, 4, 9, 77);
    let body = item(&current);
    let port = fake_dynamodb(handler(move |_, _| {
        Reply::Err(
            400,
            "ConditionalCheckFailedException",
            json!({"Item": body.clone()}),
        )
    }))
    .await;
    let out = store(port, 3).cas("k", Some(8), record(1, 4, 9, 5)).await;
    assert_eq!(out, CasOutcome::Conflict(Some(current)));
}

#[tokio::test]
async fn a_failed_condition_on_an_absent_record_is_a_conflict_with_none() {
    let (s, n) = always(|| Reply::Err(400, "ConditionalCheckFailedException", json!({}))).await;
    assert_eq!(
        s.cas("k", Some(3), record(1, 1, 4, 5)).await,
        CasOutcome::Conflict(None)
    );
    // A failed condition is final: the SDK does not retry it.
    assert_eq!(n.load(Ordering::SeqCst), 1);
}

#[tokio::test]
async fn throttling_is_unknown_after_the_sdks_retries() {
    let (s, n) =
        always(|| Reply::Err(400, "ProvisionedThroughputExceededException", json!({}))).await;
    assert!(matches!(
        s.cas("k", Some(1), record(1, 1, 2, 5)).await,
        CasOutcome::Unknown(_)
    ));
    // Each retry could have landed, so the outcome cannot be definite.
    assert_eq!(n.load(Ordering::SeqCst), 3);
}

#[tokio::test]
async fn a_server_error_is_unknown() {
    let (s, _) = always(|| Reply::Err(500, "InternalServerError", json!({}))).await;
    assert!(matches!(
        s.cas("k", Some(1), record(1, 1, 2, 5)).await,
        CasOutcome::Unknown(_)
    ));
}

#[tokio::test]
async fn a_lost_response_is_unknown() {
    let (s, _) = always(|| Reply::Drop).await;
    assert!(matches!(
        s.cas("k", Some(1), record(1, 1, 2, 5)).await,
        CasOutcome::Unknown(_)
    ));
}

#[tokio::test]
async fn a_missing_table_or_a_bad_request_is_fatal() {
    for kind in [
        "ResourceNotFoundException",
        "ValidationException",
        "AccessDeniedException",
        // A wrong secret key (issue #31).
        "InvalidSignatureException",
    ] {
        let port = fake_dynamodb(handler(move |_, _| Reply::Err(400, kind, json!({})))).await;
        let s = store(port, 3);
        assert!(
            matches!(
                s.cas("k", Some(1), record(1, 1, 2, 5)).await,
                CasOutcome::Fatal(_)
            ),
            "{kind}"
        );
        assert!(
            matches!(s.read("k").await, Err(StoreError::Fatal(_))),
            "{kind}"
        );
    }
}

#[tokio::test]
async fn read_failures_are_transient_and_malformed_items_fatal() {
    let (s, _) = always(|| Reply::Err(500, "InternalServerError", json!({}))).await;
    assert!(matches!(s.read("k").await, Err(StoreError::Transient(_))));
    let (s, _) = always(|| Reply::Drop).await;
    assert!(matches!(s.read("k").await, Err(StoreError::Transient(_))));

    // A fence stored as a string, the dynamodb-lock-rs bug class (P10).
    let mut bad = item(&record(2, 4, 9, 77));
    bad["fence"] = json!({"S": "4"});
    let port = fake_dynamodb(handler(move |_, _| Reply::Ok(json!({"Item": bad.clone()})))).await;
    assert!(matches!(
        store(port, 3).read("k").await,
        Err(StoreError::Fatal(_))
    ));
    // An absent item is a definite answer.
    let (s, _) = always(|| Reply::Ok(json!({}))).await;
    assert_eq!(s.read("k").await, Ok(None));
}

/// A one-item DynamoDB: PutItem with either of the store's two conditions,
/// and GetItem. `lose_first_response`: the first PutItem is applied and then
/// answered with a server error, as when the response is lost on the way
/// back.
fn one_item_table(
    lose_first_response: bool,
) -> (Handler, Arc<Mutex<Option<Value>>>, Arc<AtomicUsize>) {
    let table = Arc::new(Mutex::new(None::<Value>));
    let puts = Arc::new(AtomicUsize::new(0));
    let requests = Arc::new(AtomicUsize::new(0));
    let (t, r) = (table.clone(), requests.clone());
    let h = handler(move |op, body| {
        let mut cur = t.lock().unwrap();
        match op {
            "GetItem" => match &*cur {
                Some(i) => Reply::Ok(json!({"Item": i})),
                None => Reply::Ok(json!({})),
            },
            "PutItem" => {
                r.fetch_add(1, Ordering::SeqCst);
                let cond = body["ConditionExpression"].as_str().unwrap_or("");
                let holds = if cond.starts_with("attribute_not_exists") {
                    cur.is_none()
                } else {
                    let want = &body["ExpressionAttributeValues"][":v"]["N"];
                    cur.as_ref().is_some_and(|i| &i["version"]["N"] == want)
                };
                if !holds {
                    let mut extra = json!({});
                    if let Some(i) = &*cur {
                        extra = json!({"Item": i});
                    }
                    return Reply::Err(400, "ConditionalCheckFailedException", extra);
                }
                *cur = Some(body["Item"].clone());
                if lose_first_response && puts.fetch_add(1, Ordering::SeqCst) == 0 {
                    return Reply::Err(500, "InternalServerError", json!({}));
                }
                Reply::Ok(json!({}))
            }
            _ => Reply::Err(400, "ValidationException", json!({})),
        }
    });
    (h, table, requests)
}

fn cfg() -> Config {
    Config {
        lease: Duration::from_secs(10),
        max_clock_rate_error_ppm: 1_000,
        max_pause: Duration::from_millis(500),
        heartbeat_period: Duration::from_secs(2),
        rpc_timeout: Duration::from_secs(2),
        retry_backoff: Duration::from_millis(50),
    }
}

#[tokio::test]
async fn an_sdk_retry_that_conflicts_with_its_own_write_still_acquires() {
    // The first attempt lands and its response is lost; the SDK retries,
    // the condition now fails, and the conflict carries the client's own
    // write. The client recognises its writer nonce (spec 3.1 step 5, Veil
    // mutation 7) instead of waiting a lease against itself.
    let (h, table, puts) = one_item_table(true);
    let port = fake_dynamodb(h).await;
    let client = LockClient::with_owner(store(port, 3), cfg(), 1).unwrap();
    let lease = tokio::time::timeout(
        Duration::from_secs(5),
        client.acquire("k", Duration::from_secs(1)),
    )
    .await
    .expect("acquire waited a lease against its own write")
    .unwrap()
    .expect("not acquired");
    assert_eq!(lease.fence(), 1);
    assert_eq!(table.lock().unwrap().as_ref().unwrap()["owner"]["N"], "1");
    // The SDK did retry: the second attempt is the one that conflicted.
    assert_eq!(puts.load(Ordering::SeqCst), 2);
}

#[tokio::test]
async fn the_same_retry_without_the_lost_response_is_a_plain_acquire() {
    let (h, _, _) = one_item_table(false);
    let port = fake_dynamodb(h).await;
    let client = LockClient::with_owner(store(port, 3), cfg(), 1).unwrap();
    let lease = client
        .acquire("k", Duration::from_secs(1))
        .await
        .unwrap()
        .unwrap();
    assert_eq!(lease.fence(), 1);
}

fn guard() -> FenceGuard {
    FenceGuard {
        key: "k".into(),
        owner: 1,
        fence: 4,
    }
}

fn a_put() -> Vec<TransactWriteItem> {
    let put = Put::builder()
        .table_name("resource")
        .set_item(Some(HashMap::from([(
            "id".to_string(),
            AttributeValue::S("r".into()),
        )])))
        .build()
        .unwrap();
    vec![TransactWriteItem::builder().put(put).build()]
}

async fn fenced_with(reply: fn() -> Reply) -> FencedOutcome {
    let port = fake_dynamodb(handler(move |_, _| reply())).await;
    store(port, 3).fenced(&guard(), a_put()).await
}

#[tokio::test]
async fn fenced_writes_to_the_lock_table_are_refused_unsent() {
    let item = HashMap::from([("key".to_string(), AttributeValue::S("other".into()))]);
    let put = |table: &str| {
        let p = Put::builder()
            .table_name(table)
            .set_item(Some(item.clone()))
            .build()
            .unwrap();
        vec![TransactWriteItem::builder().put(p).build()]
    };
    let delete = Delete::builder()
        .table_name("locks")
        .set_key(Some(item.clone()))
        .build()
        .unwrap();
    let update = Update::builder()
        .table_name("locks")
        .set_key(Some(item.clone()))
        .update_expression("SET #o = :o")
        .build()
        .unwrap();
    let (s, requests) = always(|| Reply::Ok(json!({}))).await;
    for items in [
        put("locks"),
        put("arn:aws:dynamodb:us-east-1:123456789012:table/locks"),
        [a_put(), put("locks")].concat(),
        vec![TransactWriteItem::builder().delete(delete).build()],
        vec![TransactWriteItem::builder().update(update).build()],
    ] {
        assert!(matches!(
            s.fenced(&guard(), items).await,
            FencedOutcome::Fatal(_)
        ));
    }
    assert_eq!(requests.load(Ordering::SeqCst), 0);
    // A condition check on the lock table, and writes elsewhere, go through.
    let check = ConditionCheck::builder()
        .table_name("locks")
        .set_key(Some(item.clone()))
        .condition_expression("attribute_exists(#k)")
        .build()
        .unwrap();
    let items = [
        a_put(),
        vec![TransactWriteItem::builder().condition_check(check).build()],
    ]
    .concat();
    assert_eq!(s.fenced(&guard(), items).await, FencedOutcome::Applied);
    assert_eq!(requests.load(Ordering::SeqCst), 1);
}

#[tokio::test]
async fn fenced_write_outcomes() {
    // The lock check (the first item) failed: the session no longer holds
    // the lock.
    assert_eq!(
        fenced_with(|| Reply::Err(
            400,
            "TransactionCanceledException",
            json!({"CancellationReasons": [{"Code": "ConditionalCheckFailed"}, {"Code": "None"}]})
        ))
        .await,
        FencedOutcome::Rejected
    );
    // Cancelled for another reason: nothing applied, retry.
    assert!(matches!(
        fenced_with(|| Reply::Err(
            400,
            "TransactionCanceledException",
            json!({"CancellationReasons": [{"Code": "None"}, {"Code": "TransactionConflict"}]})
        ))
        .await,
        FencedOutcome::Retry(_)
    ));
    // A condition on the caller's own item failed, not the lock check: the
    // session still holds the lock, so this is not a rejection.
    assert!(matches!(
        fenced_with(|| Reply::Err(
            400,
            "TransactionCanceledException",
            json!({"CancellationReasons": [{"Code": "None"}, {"Code": "ConditionalCheckFailed"}]})
        ))
        .await,
        FencedOutcome::Retry(_)
    ));
    assert_eq!(
        fenced_with(|| Reply::Ok(json!({}))).await,
        FencedOutcome::Applied
    );
    assert!(matches!(
        fenced_with(|| Reply::Err(500, "InternalServerError", json!({}))).await,
        FencedOutcome::Unknown(_)
    ));
    assert!(matches!(
        fenced_with(|| Reply::Drop).await,
        FencedOutcome::Unknown(_)
    ));
    assert!(matches!(
        fenced_with(|| Reply::Err(400, "ResourceNotFoundException", json!({}))).await,
        FencedOutcome::Fatal(_)
    ));
}

#[test]
fn a_key_attribute_that_names_a_record_field_is_refused() {
    for field in [
        "owner", "fence", "version", "released", "writer", "lease_ms",
    ] {
        let r = std::panic::catch_unwind(|| store(1, 1).with_key_attribute(field));
        assert!(r.is_err(), "{field} was accepted as the key attribute");
    }
    // Any other name is fine.
    let _ = store(1, 1).with_key_attribute("lock_id");
}

/// Issue #2: the first attempt of a fenced transaction is applied but
/// answered 500, and the SDK's retry is denied. The transaction landed, so
/// the outcome must not say it did not: `Unknown`, not `Fatal`.
#[tokio::test]
async fn a_fenced_write_denied_after_an_applied_attempt_is_unknown() {
    let applied = Arc::new(AtomicUsize::new(0));
    let calls = Arc::new(AtomicUsize::new(0));
    let (a, c) = (applied.clone(), calls.clone());
    let port = fake_dynamodb(handler(move |op, _| match op {
        "TransactWriteItems" if c.fetch_add(1, Ordering::SeqCst) == 0 => {
            a.fetch_add(1, Ordering::SeqCst); // applied...
            Reply::Err(500, "InternalServerError", json!({})) // ...but answered 500
        }
        _ => Reply::Err(400, "AccessDeniedException", json!({})), // write permission revoked
    }))
    .await;
    let out = store(port, 3).fenced(&guard(), a_put()).await;
    assert_eq!(applied.load(Ordering::SeqCst), 1);
    assert!(matches!(out, FencedOutcome::Unknown(_)), "{out:?}");
}

/// The same for a cancelled transaction after a retry: `Retry` promises
/// nothing was applied, which an earlier attempt may have broken.
#[tokio::test]
async fn a_fenced_write_cancelled_after_a_retry_is_unknown() {
    let calls = Arc::new(AtomicUsize::new(0));
    let c = calls.clone();
    let port = fake_dynamodb(handler(move |op, _| match op {
        "TransactWriteItems" if c.fetch_add(1, Ordering::SeqCst) == 0 => {
            Reply::Err(500, "InternalServerError", json!({}))
        }
        _ => Reply::Err(
            400,
            "TransactionCanceledException",
            json!({"CancellationReasons": [{"Code": "None"}, {"Code": "TransactionConflict"}]}),
        ),
    }))
    .await;
    let out = store(port, 3).fenced(&guard(), a_put()).await;
    assert!(matches!(out, FencedOutcome::Unknown(_)), "{out:?}");
}

/// Issue #2 for `cas`: the put is applied but answered 500, and the retry
/// is denied. The record is in the table, so `cas` must say `Unknown`.
#[tokio::test]
async fn a_cas_denied_after_an_applied_attempt_is_unknown() {
    let table: Arc<Mutex<Option<Value>>> = Arc::default();
    let puts = Arc::new(AtomicUsize::new(0));
    let (t, p) = (table.clone(), puts.clone());
    let port = fake_dynamodb(handler(move |op, body| match op {
        "PutItem" if p.fetch_add(1, Ordering::SeqCst) == 0 => {
            *t.lock().unwrap() = Some(body["Item"].clone()); // applied...
            Reply::Err(500, "InternalServerError", json!({})) // ...but answered 500
        }
        "PutItem" => Reply::Err(400, "AccessDeniedException", json!({})),
        _ => match &*t.lock().unwrap() {
            Some(i) => Reply::Ok(json!({ "Item": i })),
            None => Reply::Ok(json!({})),
        },
    }))
    .await;
    let s = store(port, 3);
    let out = s.cas("k", None, record(1, 1, 1, 5)).await;
    assert!(matches!(out, CasOutcome::Unknown(_)), "{out:?}");
    assert!(s.read("k").await.unwrap().is_some(), "the put was applied");
}

/// A fatal error on the only attempt is still `Fatal`: nothing was sent
/// before it.
#[tokio::test]
async fn a_fatal_error_on_the_first_attempt_is_still_fatal() {
    let port = fake_dynamodb(handler(|_, _| {
        Reply::Err(400, "AccessDeniedException", json!({}))
    }))
    .await;
    let s = store(port, 3);
    assert!(matches!(
        s.cas("k", None, record(1, 1, 1, 5)).await,
        CasOutcome::Fatal(_)
    ));
    assert!(matches!(
        s.fenced(&guard(), a_put()).await,
        FencedOutcome::Fatal(_)
    ));
}

// ------------------------------------------------- the adapter contract
//
// Every sequence of answers the SDK's attempts can get, checked against
// what each outcome promises (docs/spec.md 1.4). The fake is a real
// conditional store: it applies a write when its condition holds and the
// answer says so, and it knows how many times each call was applied.

/// What the fake does with one attempt.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ans {
    /// Apply if the condition holds and answer truthfully.
    Normal,
    /// Apply if the condition holds, then answer 500.
    AppliedThen500,
    /// Apply if the condition holds, then drop the connection.
    AppliedThenDrop,
    /// Not applied: throttled.
    Throttled,
    /// Not applied: 500.
    ServerError,
    /// Not applied: access denied.
    Denied,
    /// Not applied: the connection drops before the request is read.
    Dropped,
    /// Not applied: the transaction is cancelled by a conflict (fenced only).
    Cancelled,
    /// Not applied: `TransactionConflictException`, an ongoing transaction
    /// includes the item (cas only). The SDK does not retry it; `cas`
    /// sends the write again if no earlier attempt may have applied (#9).
    TxConflict,
}

const CAS_ANSWERS: [Ans; 8] = [
    Ans::Normal,
    Ans::AppliedThen500,
    Ans::AppliedThenDrop,
    Ans::Throttled,
    Ans::ServerError,
    Ans::Denied,
    Ans::Dropped,
    Ans::TxConflict,
];
const FENCED_ANSWERS: [Ans; 8] = [
    Ans::Normal,
    Ans::AppliedThen500,
    Ans::AppliedThenDrop,
    Ans::Throttled,
    Ans::ServerError,
    Ans::Denied,
    Ans::Dropped,
    Ans::Cancelled,
];
/// The SDK's attempts per request in these tests.
const ATTEMPTS: u32 = 3;

/// Every sequence of `n` answers from `menu`.
fn sequences(menu: &[Ans], n: u32) -> Vec<Vec<Ans>> {
    let mut out = vec![vec![]];
    for _ in 0..n {
        out = out
            .into_iter()
            .flat_map(|s| {
                menu.iter().map(move |a| {
                    let mut s = s.clone();
                    s.push(*a);
                    s
                })
            })
            .collect();
    }
    out
}

#[derive(Default)]
struct Fake {
    answers: Vec<Ans>,
    attempt: usize,
    record: Option<StoredRecord>,
    /// Times this call's write took effect.
    applied: usize,
    /// Whether the lock record names the guard's session (fenced).
    lock_held: bool,
    /// Transaction tokens already applied: DynamoDB answers a retry with
    /// the same `ClientRequestToken` as the first, without applying again.
    tokens: Vec<String>,
}

impl Fake {
    fn next(&mut self) -> Ans {
        let a = self
            .answers
            .get(self.attempt)
            .copied()
            .unwrap_or(Ans::Normal);
        self.attempt += 1;
        a
    }
}

fn error_for(a: Ans) -> Reply {
    match a {
        Ans::Throttled => Reply::Err(400, "ProvisionedThroughputExceededException", json!({})),
        Ans::ServerError | Ans::AppliedThen500 => Reply::Err(500, "InternalServerError", json!({})),
        Ans::Denied => Reply::Err(400, "AccessDeniedException", json!({})),
        Ans::Dropped | Ans::AppliedThenDrop => Reply::Drop,
        Ans::Cancelled => Reply::Err(
            400,
            "TransactionCanceledException",
            json!({"CancellationReasons": [{"Code": "None"}, {"Code": "TransactionConflict"}]}),
        ),
        Ans::TxConflict => Reply::Err(400, "TransactionConflictException", json!({})),
        Ans::Normal => unreachable!(),
    }
}

/// The attempts a sequence of `n` answers lists: up to the first answer
/// the SDK does not retry, or all `n`. The call must make at least these
/// (`cas` may send again after a `TxConflict`); fewer means something,
/// such as a shared retry quota, cut the sequence short (issue #37).
fn listed(answers: &[Ans], n: u32) -> usize {
    let last = |a: &Ans| {
        matches!(
            a,
            Ans::Normal | Ans::Denied | Ans::Cancelled | Ans::TxConflict
        )
    };
    answers.iter().position(last).map_or(n as usize, |i| i + 1)
}

/// The cas half of the fake: `PutItem` against one record, `GetItem` of it.
fn cas_fake(state: Arc<Mutex<Fake>>, expect: Option<u64>, new: StoredRecord) -> Handler {
    handler(move |op, _| {
        let mut f = state.lock().unwrap();
        match op {
            "PutItem" => {
                let a = f.next();
                let holds = lock_core::condition_holds(expect, f.record.map(|r| r.record));
                match a {
                    Ans::Normal if holds => {
                        f.record = Some(new);
                        f.applied += 1;
                        Reply::Ok(json!({}))
                    }
                    Ans::Normal => {
                        let extra = match f.record {
                            Some(r) => json!({"Item": item(&r)}),
                            None => json!({}),
                        };
                        Reply::Err(400, "ConditionalCheckFailedException", extra)
                    }
                    Ans::AppliedThen500 | Ans::AppliedThenDrop => {
                        if holds {
                            f.record = Some(new);
                            f.applied += 1;
                        }
                        error_for(a)
                    }
                    _ => error_for(a),
                }
            }
            _ => match f.record {
                Some(r) => Reply::Ok(json!({"Item": item(&r)})),
                None => Reply::Ok(json!({})),
            },
        }
    })
}

/// The fenced half: `TransactWriteItems` with the lock check first.
fn fenced_fake(state: Arc<Mutex<Fake>>) -> Handler {
    handler(move |op, body| {
        let mut f = state.lock().unwrap();
        assert_eq!(op, "TransactWriteItems");
        let a = f.next();
        let token = body["ClientRequestToken"]
            .as_str()
            .unwrap_or("")
            .to_string();
        let seen = !token.is_empty() && f.tokens.contains(&token);
        let apply = |f: &mut Fake| {
            if !seen && f.lock_held {
                f.applied += 1;
                if !token.is_empty() {
                    f.tokens.push(token.clone());
                }
            }
        };
        match a {
            Ans::Normal if seen || f.lock_held => {
                apply(&mut f);
                Reply::Ok(json!({}))
            }
            Ans::Normal => Reply::Err(
                400,
                "TransactionCanceledException",
                json!({"CancellationReasons": [{"Code": "ConditionalCheckFailed"}, {"Code": "None"}]}),
            ),
            Ans::AppliedThen500 | Ans::AppliedThenDrop => {
                apply(&mut f);
                error_for(a)
            }
            _ => error_for(a),
        }
    })
}

/// How often each outcome was seen, and with what truth: so the test shows
/// it reached the cases that matter.
#[derive(Default, Debug)]
struct Seen(std::collections::BTreeMap<String, usize>);

impl Seen {
    fn note(&mut self, what: impl Into<String>) {
        *self.0.entry(what.into()).or_default() += 1;
    }
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn every_cas_outcome_keeps_its_promise() {
    let other = record(2, 3, 3, 77);
    let newer = record(2, 3, 4, 78);
    // (stored record, expected version): the condition holds or fails.
    let starts = [(None, None), (Some(other), Some(3)), (Some(newer), Some(3))];
    let mut seen = Seen::default();
    for (start, expect) in starts {
        // A valid record: its fence is at most its version (P10).
        let v = expect.map_or(1, |v| v + 1);
        let new = record(1, v, v, 5);
        // Clients with one, two and three SDK attempts: one is also what a
        // used-up retry quota gives.
        let runs = (1..=ATTEMPTS)
            .flat_map(|n| sequences(&CAS_ANSWERS, n).into_iter().map(move |a| (n, a)));
        for (n, answers) in runs {
            let state = Arc::new(Mutex::new(Fake {
                answers: answers.clone(),
                record: start,
                ..Fake::default()
            }));
            let port = fake_dynamodb(cas_fake(state.clone(), expect, new)).await;
            let out = store(port, n).cas("k", expect, new).await;
            let f = state.lock().unwrap();
            let ctx = format!(
                "start {start:?}, expect {expect:?}, {n} attempts, answers {answers:?}: {out:?}"
            );
            assert!(
                f.attempt >= listed(&answers, n),
                "{ctx}: cut short at {} attempts",
                f.attempt
            );
            assert!(f.applied <= 1, "{ctx}: applied {} times", f.applied);
            match &out {
                CasOutcome::Ok => {
                    assert_eq!(f.applied, 1, "{ctx}: Ok, but not applied");
                    assert_eq!(f.record, Some(new), "{ctx}");
                }
                CasOutcome::Conflict(r) => {
                    assert!(
                        !lock_core::condition_holds(expect, r.map(|r| r.record)),
                        "{ctx}: a Conflict whose record satisfies the condition"
                    );
                    assert_eq!(
                        *r, f.record,
                        "{ctx}: the Conflict's record is not the store's"
                    );
                    assert!(
                        f.applied == 0 || *r == Some(new),
                        "{ctx}: applied, but the Conflict does not carry this write"
                    );
                }
                CasOutcome::Fatal(_) => assert_eq!(f.applied, 0, "{ctx}: Fatal, but applied"),
                CasOutcome::Unknown(_) => {}
            }
            let kind = match &out {
                CasOutcome::Ok => "Ok",
                CasOutcome::Conflict(_) => "Conflict",
                CasOutcome::Fatal(_) => "Fatal",
                CasOutcome::Unknown(_) => "Unknown",
            };
            seen.note(format!("{kind}, applied {}", f.applied));
        }
    }
    println!("{seen:?}");
    for must in [
        "Ok, applied 1",
        "Conflict, applied 0",
        "Conflict, applied 1",
        "Fatal, applied 0",
        "Unknown, applied 0",
        "Unknown, applied 1",
    ] {
        assert!(seen.0.contains_key(must), "never reached: {must}");
    }
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn every_fenced_outcome_keeps_its_promise() {
    let mut seen = Seen::default();
    for lock_held in [true, false] {
        let runs = (1..=ATTEMPTS).flat_map(|n| {
            sequences(&FENCED_ANSWERS, n)
                .into_iter()
                .map(move |a| (n, a))
        });
        for (n, answers) in runs {
            let state = Arc::new(Mutex::new(Fake {
                answers: answers.clone(),
                lock_held,
                ..Fake::default()
            }));
            let port = fake_dynamodb(fenced_fake(state.clone())).await;
            let out = store(port, n).fenced(&guard(), a_put()).await;
            let f = state.lock().unwrap();
            let ctx = format!("lock held {lock_held}, {n} attempts, answers {answers:?}: {out:?}");
            assert_eq!(f.attempt, listed(&answers, n), "{ctx}: attempts made");
            assert!(f.applied <= 1, "{ctx}: applied {} times", f.applied);
            let kind = match &out {
                FencedOutcome::Applied => {
                    assert_eq!(f.applied, 1, "{ctx}: Applied, but not applied");
                    "Applied"
                }
                FencedOutcome::Rejected => {
                    assert_eq!(f.applied, 0, "{ctx}: Rejected, but applied");
                    "Rejected"
                }
                FencedOutcome::Retry(_) => {
                    assert_eq!(f.applied, 0, "{ctx}: Retry, but applied");
                    "Retry"
                }
                FencedOutcome::Fatal(_) => {
                    assert_eq!(f.applied, 0, "{ctx}: Fatal, but applied");
                    "Fatal"
                }
                FencedOutcome::Unknown(_) => "Unknown",
            };
            seen.note(format!("{kind}, applied {}", f.applied));
        }
    }
    println!("{seen:?}");
    for must in [
        "Applied, applied 1",
        "Rejected, applied 0",
        "Retry, applied 0",
        "Fatal, applied 0",
        "Unknown, applied 0",
        "Unknown, applied 1",
    ] {
        assert!(seen.0.contains_key(must), "never reached: {must}");
    }
}

/// Issue #7, a follow-up to issue #2. Attempt 1 of a fenced transaction is applied and
/// answered 500. Before the SDK's next attempt arrives, another client takes
/// the lock and the `ClientRequestToken` passes its 10 minutes, so DynamoDB
/// checks that attempt as a new request and cancels it on the lock check.
/// The transaction landed, so the outcome must not be `Rejected`.
#[tokio::test]
async fn a_fenced_write_rejected_after_an_applied_attempt_is_unknown() {
    let state = Arc::new(Mutex::new(Fake {
        answers: vec![Ans::AppliedThen500],
        lock_held: true,
        ..Fake::default()
    }));
    let (fake, s) = (fenced_fake(state.clone()), state.clone());
    let port = fake_dynamodb(handler(move |op, body| {
        let reply = fake(op, body);
        // Between the attempts: the takeover, and the token expires.
        let mut f = s.lock().unwrap();
        f.lock_held = false;
        f.tokens.clear();
        reply
    }))
    .await;
    let out = store(port, ATTEMPTS).fenced(&guard(), a_put()).await;
    let f = state.lock().unwrap();
    let ctx = format!(
        "{out:?} after {} attempts, applied {}",
        f.attempt, f.applied
    );
    assert_eq!(f.applied, 1, "{ctx}");
    assert!(matches!(out, FencedOutcome::Unknown(_)), "{ctx}");
}

/// Issue #9. A holder with the default `Config` that sends a fenced write every
/// 100 ms. Every fenced transaction includes the lock item, as a
/// `ConditionCheck`, and DynamoDB rejects a `PutItem` on an item that an
/// ongoing transaction includes with `TransactionConflictException`. The
/// fake gives that answer to the first `PutItem` of every heartbeat, would
/// apply one sent again within a second, and answers every request at once.
/// The store is never unreachable, so the lease must not end `Expired`.
#[tokio::test(start_paused = true)]
async fn heartbeats_that_meet_the_holders_own_transactions_do_not_expire_the_lease() {
    let (table, _, _) = one_item_table(false);
    let (puts, rejected) = (Arc::new(AtomicUsize::new(0)), Mutex::new(None));
    let p = puts.clone();
    let port = fake_dynamodb(handler(move |op, body| match op {
        "TransactWriteItems" => Reply::Ok(json!({})),
        // The first PutItem is the acquire; the later ones are heartbeats.
        "PutItem" if p.fetch_add(1, Ordering::SeqCst) > 0 => {
            let now = tokio::time::Instant::now();
            match rejected.lock().unwrap().replace(now) {
                Some(t) if now - t < Duration::from_secs(1) => table(op, body),
                _ => Reply::Err(400, "TransactionConflictException", json!({})),
            }
        }
        _ => table(op, body),
    }))
    .await;
    let client = LockClient::with_owner(store(port, 3), Config::default(), 1)
        .unwrap()
        .with_tokio_clock();
    let lease = client
        .acquire("k", Duration::from_secs(1))
        .await
        .unwrap()
        .unwrap();
    let t0 = tokio::time::Instant::now();
    let (mut applied, mut invalid_at) = (0, None);
    while lease.status() == LeaseStatus::Held && t0.elapsed() < Duration::from_secs(30) {
        if let Some(g) = lease.guard() {
            let out = client.store().fenced(&g, a_put()).await;
            applied += usize::from(matches!(out, FencedOutcome::Applied));
        }
        if !lease.is_valid() && invalid_at.is_none() {
            invalid_at = Some(t0.elapsed());
        }
        tokio::time::sleep(Duration::from_millis(100)).await;
    }
    let ctx = format!(
        "{:?} after {:.1?}, is_valid() false from {invalid_at:.1?}; {} heartbeat PutItems, \
         {applied} fenced writes Applied",
        lease.status(),
        t0.elapsed(),
        puts.load(Ordering::SeqCst) - 1
    );
    assert_eq!(lease.status(), LeaseStatus::Held, "{ctx}");
}

// Black-hole tests: for every store call, a DynamoDB endpoint that accepts
// the request and never answers, keeping the connection open. Every call
// must still return within its bound, and the store must work again once
// the endpoint answers. Real time, short leases.

fn black_hole_cfg() -> Config {
    Config {
        lease: Duration::from_secs(4),
        max_clock_rate_error_ppm: 1_000,
        max_pause: Duration::from_millis(200),
        heartbeat_period: Duration::from_secs(1),
        rpc_timeout: Duration::from_millis(500),
        retry_backoff: Duration::from_millis(50),
    }
}

/// A one-item table that hangs every request while `dark` is set.
async fn black_hole() -> (DynamoStore, Arc<std::sync::atomic::AtomicBool>) {
    let (table, _, _) = one_item_table(false);
    let dark = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let d = dark.clone();
    let port = fake_dynamodb(handler(move |op, body| {
        if d.load(Ordering::SeqCst) {
            Reply::Hang
        } else {
            table(op, body)
        }
    }))
    .await;
    (store(port, 3), dark)
}

/// Runs `f`, and fails unless it returns within `bound`.
async fn within<T>(what: &str, bound: Duration, f: impl std::future::Future<Output = T>) -> T {
    let start = tokio::time::Instant::now();
    match tokio::time::timeout(bound, f).await {
        Ok(v) => v,
        Err(_) => panic!(
            "{what} into a black hole had not returned after {:?}",
            start.elapsed()
        ),
    }
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn black_hole_read_and_acquire_return_and_the_store_recovers() {
    let (s, dark) = black_hole().await;
    let client = LockClient::with_owner(s, black_hole_cfg(), 1).unwrap();
    dark.store(true, Ordering::SeqCst);
    // read: one request, bounded by rpc_timeout.
    let r = within("read", Duration::from_secs(2), client.read("k")).await;
    assert!(r.is_err(), "read: {r:?}");
    // acquire: reads and writes, bounded by wait + rpc_timeout (P8).
    let wait = Duration::from_secs(1);
    let r = within("acquire", Duration::from_secs(3), client.acquire("k", wait)).await;
    assert!(matches!(r, Ok(None) | Err(_)), "acquire: {r:?}");
    dark.store(false, Ordering::SeqCst);
    let wait = Duration::from_secs(8);
    let l = within(
        "acquire after",
        Duration::from_secs(10),
        client.acquire("k", wait),
    )
    .await;
    assert!(matches!(l, Ok(Some(_))), "the store did not recover: {l:?}");
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn black_hole_heartbeats_end_the_lease_and_release_returns() {
    let (s, dark) = black_hole().await;
    let client = LockClient::with_owner(s, black_hole_cfg(), 1).unwrap();
    let wait = Duration::from_secs(1);
    let mut lease = client.acquire("k", wait).await.unwrap().unwrap();
    dark.store(true, Ordering::SeqCst);
    // Heartbeats (cas) and their resolving reads go unanswered: the lease
    // must end within about one lease, not stay Held.
    let st = within("heartbeats", Duration::from_secs(8), lease.wait_lost()).await;
    assert_ne!(st, LeaseStatus::Held);
    assert!(!lease.is_valid() && lease.guard().is_none(), "{st:?}");
    let _ = within("release", Duration::from_secs(2), lease.release()).await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn black_hole_release_returns() {
    let (s, dark) = black_hole().await;
    let client = LockClient::with_owner(s, black_hole_cfg(), 1).unwrap();
    let wait = Duration::from_secs(1);
    let lease = client.acquire("k", wait).await.unwrap().unwrap();
    dark.store(true, Ordering::SeqCst);
    // The release write is never answered. Release is best-effort: it times
    // out at rpc_timeout and returns (`Ok`: sent; the lock expires).
    let _ = within("release", Duration::from_secs(2), lease.release()).await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn black_hole_fenced_returns_unknown() {
    let (s, dark) = black_hole().await;
    dark.store(true, Ordering::SeqCst);
    // Called by the application, not the driver: no rpc_timeout around it,
    // so the store's own fenced timeout (5 s) must end it.
    let out = within(
        "fenced",
        Duration::from_secs(7),
        s.fenced(&guard(), a_put()),
    )
    .await;
    assert!(matches!(out, FencedOutcome::Unknown(_)), "fenced: {out:?}");
}

// The stall sweep: for each store call, the endpoint stalls on the SDK's
// k-th attempt (the attempts before it answered 500), either before it
// answers or after the status line and headers, with the connection left
// open; and once with a credentials provider that never answers. Every call
// must return within its limits, and the store must answer the same call
// afterwards. The systematic form of the black-hole tests above.

#[derive(Clone, Copy, Debug)]
enum Call {
    Read,
    Insert,
    Update,
    Fenced,
}

async fn ddb_call(s: &DynamoStore, c: Call) -> String {
    let out = match c {
        Call::Read => format!("{:?}", s.read("k").await),
        Call::Insert => format!("{:?}", s.cas("k", None, record(1, 1, 1, 5)).await),
        Call::Update => format!("{:?}", s.cas("k", Some(1), record(1, 1, 2, 6)).await),
        Call::Fenced => format!("{:?}", s.fenced(&guard(), a_put()).await),
    };
    // Only the kind of answer: error messages carry details that differ.
    out.split('(').next().unwrap_or("").to_string()
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn every_call_returns_when_the_endpoint_stalls_at_any_attempt() {
    let mut swept = 0;
    for c in [Call::Read, Call::Insert, Call::Update, Call::Fenced] {
        for attempt in 1..=3usize {
            for phase in [Reply::Hang, Reply::HangAfterHead] {
                let stall = Arc::new(Mutex::new(Some((attempt, phase))));
                let seen = Arc::new(AtomicUsize::new(0));
                let (st, sn) = (stall.clone(), seen.clone());
                let tasks = tokio::runtime::Handle::current()
                    .metrics()
                    .num_alive_tasks();
                let (port, open) = fake_dynamodb_counted(handler(move |_, _| {
                    let n = sn.fetch_add(1, Ordering::SeqCst) + 1;
                    let mut st = st.lock().unwrap();
                    match st.take() {
                        Some((k, p)) if n < k => {
                            *st = Some((k, p));
                            Reply::Err(500, "InternalServerError", json!({}))
                        }
                        Some((_, p)) => p,
                        None => Reply::Ok(json!({})),
                    }
                }))
                .await;
                let s = store(port, 3)
                    .with_request_timeout(Duration::from_millis(500))
                    .with_fenced_timeout(Duration::from_millis(500));
                let start = tokio::time::Instant::now();
                let out = tokio::time::timeout(Duration::from_secs(3), ddb_call(&s, c)).await;
                assert!(
                    out.is_ok(),
                    "{c:?}, stall at attempt {attempt}: still waiting after {:?}",
                    start.elapsed()
                );
                // The endpoint answers again; the store recovers. Under the
                // load of the other tests a first try can still time out.
                let mut again = String::new();
                for _ in 0..10 {
                    again = ddb_call(&s, c).await;
                    if !again.starts_with("Err") && !again.starts_with("Unknown") {
                        break;
                    }
                }
                assert!(
                    !again.starts_with("Err") && !again.starts_with("Unknown"),
                    "{c:?} after a stall at attempt {attempt}: {again}"
                );
                // Nothing left: once the store is dropped, no connection
                // stays open and no task of its own runs (+1: the endpoint's
                // accept loop, started after `tasks` was read).
                drop(s);
                let metrics = tokio::runtime::Handle::current().metrics();
                let mut left = (usize::MAX, usize::MAX);
                for _ in 0..100 {
                    left = (open.load(Ordering::SeqCst), metrics.num_alive_tasks());
                    if left.0 == 0 && left.1 <= tasks + 1 {
                        break;
                    }
                    tokio::time::sleep(Duration::from_millis(20)).await;
                }
                assert!(
                    left.0 == 0 && left.1 <= tasks + 1,
                    "{c:?}, stall at attempt {attempt}: after the store was dropped, \
                     (connections open, tasks alive) = {left:?}, tasks before {tasks}"
                );
                swept += 1;
            }
        }
    }
    assert_eq!(swept, 24);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn every_call_returns_when_the_credentials_provider_stalls() {
    #[derive(Debug)]
    struct Stalled;
    impl aws_credential_types::provider::ProvideCredentials for Stalled {
        fn provide_credentials<'a>(
            &'a self,
        ) -> aws_credential_types::provider::future::ProvideCredentials<'a>
        where
            Self: 'a,
        {
            aws_credential_types::provider::future::ProvideCredentials::new(std::future::pending())
        }
    }
    let port = fake_dynamodb(handler(|_, _| Reply::Ok(json!({})))).await;
    let conf = aws_sdk_dynamodb::Config::builder()
        .behavior_version_latest()
        .region(Region::new("us-east-1"))
        .credentials_provider(Stalled)
        .endpoint_url(format!("http://127.0.0.1:{port}"))
        .build();
    let s = DynamoStore::new(aws_sdk_dynamodb::Client::from_conf(conf), "locks")
        .with_request_timeout(Duration::from_millis(500))
        .with_fenced_timeout(Duration::from_millis(500));
    for c in [Call::Read, Call::Insert, Call::Update, Call::Fenced] {
        let out = tokio::time::timeout(Duration::from_secs(3), ddb_call(&s, c)).await;
        assert!(
            out.is_ok(),
            "{c:?} with stalled credentials: still waiting after 3 s"
        );
    }
}
