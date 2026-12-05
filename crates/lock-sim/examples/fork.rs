//! Two workers forked by a parent that has used rand's thread generator
//! must draw different owner ids and nonces, so they take the lock in turn
//! (issue #11; reproducer from the issue). Unix only; takes about 12 s:
//! `cargo run -p lock-sim --example fork`.
#![cfg_attr(not(unix), allow(dead_code, unused_imports))]
use std::time::Duration;

use lock_client::{CasOutcome, Config, FenceGuard, LockClient, MemStore, Record, Store};
use lock_client::{StoreError, StoredRecord};

#[cfg(unix)]
extern "C" {
    fn fork() -> i32;
    fn wait(status: *mut i32) -> i32;
}

/// A store both processes reach: a file of eight integers, used under an
/// exclusive lock. Six are the lock record (version 0: absent). The last two
/// are the data the lock protects: how many workers are in the critical
/// section, and the most there have been at once.
#[derive(Clone)]
struct FileStore(std::path::PathBuf);

impl FileStore {
    fn with<T>(&self, f: impl FnOnce(&mut Vec<u64>) -> T) -> T {
        let file = std::fs::File::open(&self.0).unwrap();
        file.lock().unwrap();
        let text = std::fs::read_to_string(&self.0).unwrap();
        let mut n = text.split(' ').map(|w| w.parse().unwrap()).collect();
        let out = f(&mut n);
        let text: Vec<String> = n.iter().map(u64::to_string).collect();
        std::fs::write(&self.0, text.join(" ")).unwrap();
        out
    }

    /// A fenced write (spec 3.5): enter (+1) or leave (-1) the section.
    fn fenced(&self, g: &FenceGuard, by: i64) -> Option<u64> {
        self.with(|n| {
            let named = n[0] == g.owner && n[1] == g.fence && n[3] == 0;
            named.then(|| {
                n[6] = n[6].wrapping_add_signed(by);
                n[7] = n[7].max(n[6]);
                n[6]
            })
        })
    }
}

fn record(n: &[u64]) -> Option<StoredRecord> {
    let record = Record {
        owner: n[0],
        fence: n[1],
        version: n[2],
        released: n[3] == 1,
        writer: n[4],
    };
    let lease_ms = n[5];
    (n[2] > 0).then_some(StoredRecord { record, lease_ms })
}

impl Store for FileStore {
    async fn read(&self, _: &str) -> Result<Option<StoredRecord>, StoreError> {
        Ok(self.with(|n| record(n)))
    }

    async fn cas(&self, _: &str, expect: Option<u64>, new: StoredRecord) -> CasOutcome {
        // A write takes 50 ms to arrive, so both workers read before it.
        tokio::time::sleep(Duration::from_millis(50)).await;
        self.with(|n| {
            let (cur, r) = (record(n), new.record);
            if cur.map(|c| c.record.version) != expect {
                return CasOutcome::Conflict(cur);
            }
            let (released, ms) = (r.released as u64, new.lease_ms);
            n[..6].copy_from_slice(&[r.owner, r.fence, r.version, released, r.writer, ms]);
            CasOutcome::Ok
        })
    }
}

async fn worker(id: u32, store: FileStore) {
    let client = LockClient::new(store, Config::default()).unwrap();
    let lease = client.acquire("k", Duration::from_secs(60)).await;
    let lease = lease.unwrap().unwrap();
    let guard = lease.guard().unwrap();
    let inside = client.store().fenced(&guard, 1);
    // Two heartbeats of the default configuration.
    tokio::time::sleep(Duration::from_secs(12)).await;
    let (owner, fence, status) = (client.owner(), lease.fence(), lease.status());
    println!("worker {id}: owner {owner} fence {fence} entered {inside:?}, 12 s later {status:?}");
    client.store().fenced(&guard, -1);
    let _ = lease.release().await;
}

#[cfg(not(unix))]
fn main() {
    eprintln!("this example needs fork (Unix)");
}

#[cfg(unix)]
fn main() {
    let store = FileStore(std::env::temp_dir().join("fork-example-store"));
    std::fs::write(&store.0, "0 0 0 0 0 0 0 0").unwrap();
    // The parent uses the thread generator before it forks: it builds a client.
    let parent = LockClient::new(MemStore::new(), Config::default()).unwrap();
    println!("parent: owner {}", parent.owner());
    for id in 0..2 {
        if unsafe { fork() } == 0 {
            let mut rt = tokio::runtime::Builder::new_current_thread();
            let rt = rt.enable_time().build().unwrap();
            rt.block_on(worker(id, store.clone()));
            std::process::exit(0);
        }
    }
    for _ in 0..2 {
        unsafe { wait(std::ptr::null_mut()) };
    }
    let most = store.with(|n| n[7]);
    assert_eq!(most, 1, "most workers in the critical section at once");
}
