//! Issue #35 (reproducer from the issue): `release` at the last version is
//! `NotReleased`, not `Internal`.
use std::time::Duration;

use distributed_lock_client::*;

#[tokio::test(start_paused = true)]
async fn release_at_the_last_version_is_not_released() {
    let cfg = Config {
        lease: Duration::from_secs(10),
        max_clock_rate_error_ppm: 1_000,
        max_pause: Duration::from_millis(500),
        heartbeat_period: Duration::from_secs(2),
        rpc_timeout: Duration::from_millis(500),
        retry_backoff: Duration::from_millis(50),
    };
    let store = MemStore::new();
    // A released record one version below the end of the range.
    let free = Record {
        owner: 9,
        fence: 1,
        version: u64::MAX - 1,
        released: true,
        writer: 9,
    };
    store.cas_now(
        "k",
        None,
        StoredRecord {
            record: free,
            lease_ms: 10_000,
        },
    );

    let client = LockClient::with_owner(store, cfg, 1)
        .unwrap()
        .with_tokio_clock();
    let lease = client
        .acquire("k", Duration::from_secs(1))
        .await
        .unwrap()
        .unwrap();
    assert_eq!(lease.fence(), u64::MAX);

    let r = lease.release().await;
    assert!(matches!(r, Err(Error::NotReleased(_))), "{r:?}");
}
