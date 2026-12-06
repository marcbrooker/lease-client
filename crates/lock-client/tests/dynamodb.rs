//! Conformance tests against real DynamoDB. Opt-in:
//!
//! ```sh
//! LOCK_CLIENT_DDB_TABLE=my-locks LOCK_CLIENT_DDB_RESOURCE_TABLE=my-data AWS_REGION=us-west-2 \
//!   cargo test -p distributed-lock-client --features dynamodb --test dynamodb -- --ignored
//! ```
//!
//! Both tables need a string partition key named `key`. The lock table holds
//! only lock records; fenced writes go to the resource table, since
//! `DynamoStore::fenced` refuses writes to the lock table. Each run writes a
//! few items under a fresh `lock-client-it/<id>/` prefix and deletes nothing.
#![cfg(feature = "dynamodb")]

use std::sync::Arc;
use std::time::Duration;

use aws_sdk_dynamodb::types::{AttributeValue, Put, TransactWriteItem};
use distributed_lock_client::dynamodb::DynamoStore;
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

async fn store() -> Option<DynamoStore> {
    let table = std::env::var("LOCK_CLIENT_DDB_TABLE").ok()?;
    Some(DynamoStore::from_env(table).await)
}

fn resource_table() -> String {
    std::env::var("LOCK_CLIENT_DDB_RESOURCE_TABLE").expect("set LOCK_CLIENT_DDB_RESOURCE_TABLE")
}

fn put_resource(table: &str, key: &str, value: u64) -> TransactWriteItem {
    TransactWriteItem::builder()
        .put(
            Put::builder()
                .table_name(table)
                .item("key", AttributeValue::S(key.to_string()))
                .item("value", AttributeValue::N(value.to_string()))
                .build()
                .unwrap(),
        )
        .build()
}

#[tokio::test]
#[ignore]
async fn dynamodb_life_cycle() {
    let Some(store) = store().await else {
        panic!("set LOCK_CLIENT_DDB_TABLE");
    };
    let store = Arc::new(store);
    let run = random_id();
    let key = format!("lock-client-it/{run}/lock");
    let resource = format!("lock-client-it/{run}/resource");

    let a = LockClient::new(store.clone(), cfg()).unwrap();
    let b = LockClient::new(store.clone(), cfg()).unwrap();

    // Absent record: acquired at fence 1, stored with Number attributes that
    // decode strictly (P10).
    let lease = a
        .acquire(&key, Duration::from_secs(5))
        .await
        .unwrap()
        .unwrap();
    assert_eq!(lease.fence(), 1);
    let rec = b.read(&key).await.unwrap().unwrap();
    assert_eq!(rec.record.owner, a.owner());
    assert_eq!(rec.lease_ms, 4000);

    // Heartbeats advance the version.
    tokio::time::sleep(Duration::from_secs(3)).await;
    assert!(lease.is_valid());
    let rec2 = b.read(&key).await.unwrap().unwrap();
    assert!(rec2.record.version > rec.record.version);

    // A fenced write by the holder applies.
    let guard = lease.guard().unwrap();
    let data = resource_table();
    let out = store
        .fenced(&guard, vec![put_resource(&data, &resource, 1)])
        .await;
    assert_eq!(out, FencedOutcome::Applied);
    // One aimed at the lock table is refused before it is sent.
    let out = store
        .fenced(&guard, vec![put_resource(store.table(), &resource, 1)])
        .await;
    assert!(matches!(out, FencedOutcome::Fatal(_)), "{out:?}");

    // B cannot take a live lock in 2 s.
    assert!(b
        .acquire(&key, Duration::from_secs(2))
        .await
        .unwrap()
        .is_none());

    // A stops heartbeating (crash); B takes over after one lease, with a
    // fence above every version A wrote (P2).
    drop(lease);
    let last_a = b.read(&key).await.unwrap().unwrap().record.version;
    let lease_b = b
        .acquire(&key, Duration::from_secs(15))
        .await
        .unwrap()
        .unwrap();
    assert!(lease_b.fence() > last_a);

    // A's old guard is now rejected by DynamoDB (P3), whatever A's clock says.
    let out = store
        .fenced(&guard, vec![put_resource(&data, &resource, 99)])
        .await;
    assert_eq!(out, FencedOutcome::Rejected);

    // Release frees the lock at once for A.
    lease_b.release().await.unwrap();
    let start = std::time::Instant::now();
    let lease_a = a
        .acquire(&key, Duration::from_secs(5))
        .await
        .unwrap()
        .unwrap();
    assert!(start.elapsed() < Duration::from_secs(2));
    assert_eq!(
        lease_a.fence(),
        b.read(&key).await.unwrap().unwrap().record.version
    );
    lease_a.release().await.unwrap();
}

#[tokio::test]
#[ignore]
async fn dynamodb_rejects_a_malformed_record() {
    let Some(store) = store().await else {
        panic!("set LOCK_CLIENT_DDB_TABLE");
    };
    let key = format!("lock-client-it/{}/malformed", random_id());
    // The shape the Java client and dynamodb-lock-rs disagree on: a lease
    // duration stored as a String.
    store
        .client()
        .put_item()
        .table_name(store.table())
        .item("key", AttributeValue::S(key.clone()))
        .item("owner", AttributeValue::N("5".into()))
        .item("fence", AttributeValue::N("1".into()))
        .item("version", AttributeValue::N("1".into()))
        .item("released", AttributeValue::Bool(false))
        .item("writer", AttributeValue::N("7".into()))
        .item("lease_ms", AttributeValue::S("4000".into()))
        .send()
        .await
        .unwrap();
    let c = LockClient::new(store, cfg()).unwrap();
    let err = c.acquire(&key, Duration::from_secs(1)).await.unwrap_err();
    assert!(
        matches!(err, Error::Store(ref m) if m.contains("lease_ms")),
        "{err:?}"
    );
}
