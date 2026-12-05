//! `Lease::release` returns when the lease is lost just as it is called, on a
//! multi-thread runtime (issue #5; reproducer from the issue).

use std::sync::atomic::{AtomicU32, Ordering::Relaxed};
use std::sync::Arc;
use std::time::{Duration, Instant};

use distributed_lock_client::*;

/// A store in which another client takes the lock before every heartbeat.
struct Stolen(MemStore);

impl Store for Stolen {
    async fn read(&self, key: &str) -> Result<Option<StoredRecord>, StoreError> {
        self.0.read(key).await
    }

    async fn cas(&self, key: &str, expect: Option<u64>, new: StoredRecord) -> CasOutcome {
        if expect.is_some() {
            let mut rival = new;
            rival.record.owner += 1;
            rival.record.fence += 1;
            self.0.cas_now(key, expect, rival);
        }
        self.0.cas_now(key, expect, new)
    }
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn release_returns_when_the_lease_was_just_lost() {
    let cfg = Config {
        lease: Duration::from_millis(12),
        max_pause: Duration::from_millis(1),
        heartbeat_period: Duration::from_millis(1),
        rpc_timeout: Duration::from_millis(1),
        retry_backoff: Duration::from_millis(1),
        ..Config::default()
    };
    let client = Arc::new(LockClient::with_owner(Stolen(MemStore::new()), cfg, 1).unwrap());
    let returned = Arc::new(AtomicU32::new(0));
    let start = Instant::now();
    let mut apps = tokio::task::JoinSet::new();
    for app in 0..16 {
        let (client, returned) = (client.clone(), returned.clone());
        apps.spawn(async move {
            for i in 0..2_000 {
                let key = format!("{app}-{i}");
                let wait = Duration::from_secs(1);
                let Ok(Some(mut lease)) = client.acquire(&key, wait).await else {
                    continue;
                };
                // The application works until it sees the lease gone, then releases.
                loop {
                    tokio::select! {
                        _ = lease.wait_lost() => break,
                        _ = tokio::task::yield_now() => {} // the application's work
                    }
                }
                let (n, at) = (returned.load(Relaxed), start.elapsed());
                let release = tokio::time::timeout(Duration::from_secs(2), lease.release());
                if release.await.is_err() {
                    return Some((n, at));
                }
                returned.fetch_add(1, Relaxed);
            }
            None
        });
    }
    while let Some(app) = apps.join_next().await {
        assert_eq!(
            app.unwrap(),
            None,
            "a release() was still pending after 2 s (releases returned before it, time of the call)"
        );
    }
}
