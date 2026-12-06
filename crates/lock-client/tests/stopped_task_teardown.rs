//! Issue #24 (reproducer from the issue).
use std::time::Duration;

use distributed_lock_client::*;

/// A store with a bug (a heartbeat panics) that takes 500 ms to drop.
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

impl Drop for Panics {
    fn drop(&mut self) {
        std::thread::sleep(Duration::from_millis(500));
    }
}

/// A renewal task that stopped without reporting is `Failed` to `wait_lost`
/// and `release` even before the runtime counts it as finished.
#[tokio::test(flavor = "multi_thread")]
async fn a_stopped_renewal_task_is_failed_while_it_is_torn_down() {
    let cfg = Config {
        heartbeat_period: Duration::from_millis(100),
        ..Config::default()
    };
    let client = LockClient::with_owner(Panics(MemStore::new()), cfg, 1).unwrap();
    let mut lease = client.acquire("k", cfg.lease).await.unwrap().unwrap();
    // The renewal task now has the only handle on the store and drops it.
    drop(client);
    // The first heartbeat panics in the store and the renewal task stops.
    let seen = (lease.wait_lost().await, lease.release().await);
    assert!(
        matches!(seen, (LeaseStatus::Failed(_), Err(Error::Store(_)))),
        "wait_lost(), release(): {seen:?}"
    );
}
