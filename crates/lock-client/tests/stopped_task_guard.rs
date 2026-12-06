//! Issue #15 (reproducer from the issue).
use std::time::Duration;

use distributed_lock_client::*;

/// A store with a bug: a write over an existing record (a heartbeat) panics.
struct Panics(MemStore);

impl Store for Panics {
    async fn read(&self, key: &str) -> Result<Option<StoredRecord>, StoreError> {
        self.0.read(key).await
    }

    async fn cas(&self, key: &str, expect: Option<u64>, new: StoredRecord) -> CasOutcome {
        assert!(expect.is_none(), "a bug in this store");
        self.0.cas(key, expect, new).await
    }
}

/// Once `status()` is `Failed`, a lease has no guard and is not valid.
#[tokio::test(start_paused = true)]
async fn no_guard_or_validity_once_status_is_failed() {
    let cfg = Config::default();
    let client = LockClient::with_owner(Panics(MemStore::new()), cfg, 1)
        .unwrap()
        .with_tokio_clock();
    let lease = client.acquire("k", cfg.lease).await.unwrap().unwrap();
    // The first heartbeat panics in the store and the renewal task stops.
    tokio::time::sleep(cfg.heartbeat_period + Duration::from_millis(100)).await;
    let seen = (lease.status(), lease.guard(), lease.is_valid());
    assert!(
        matches!(seen, (LeaseStatus::Failed(_), None, false)),
        "status, guard, is_valid: {seen:?}"
    );
}
