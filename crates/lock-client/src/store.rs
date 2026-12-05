//! The abstract store interface (spec 1.3) and an in-memory implementation.

use crate::rt::Mutex;
use std::collections::HashMap;
use std::future::Future;

use lock_core::Record;

/// A lock record as stored, with the lease its writer promised to heartbeat
/// within.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StoredRecord {
    pub record: Record,
    pub lease_ms: u64,
}

/// Why a store operation failed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StoreError {
    /// The operation definitely did not take effect and may succeed if
    /// retried (throttling, a dropped connection before sending).
    Transient(String),
    /// Retrying will not help: missing table, access denied, or a record that
    /// does not decode (spec P10: fail closed).
    Fatal(String),
}

/// Outcome of a conditional write.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CasOutcome {
    /// The write was applied.
    Ok,
    /// The condition failed against the record it carries, as the store last
    /// showed it (`None`: absent). An earlier attempt of the same call (an
    /// SDK retry) may have applied the write; then the record is that write
    /// or a later one (spec 1.4).
    Conflict(Option<StoredRecord>),
    /// The write may or may not have been applied, now or later.
    Unknown(String),
    /// The write was not applied and retrying will not help.
    Fatal(String),
}

/// Outcome of a fenced write (spec 3.5).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FencedOutcome {
    /// The lock record still named the session and the writes were applied.
    Applied,
    /// The lock record no longer names the session; nothing was applied.
    Rejected,
    /// Nothing was applied, for a reason unrelated to the lock (a conflicting
    /// transaction, throttling). Retrying may succeed.
    Retry(String),
    /// The writes may or may not have been applied.
    Unknown(String),
    /// Nothing was applied, and retrying will not help (a missing table,
    /// denied access).
    Fatal(String),
}

/// A linearizable store of lock records (assumption A5).
///
/// `read` must be a strongly consistent read. `cas` must apply `new` if and
/// only if the record's version equals `expect` (`None`: the record is
/// absent), atomically. Implementations must never delete records
/// (assumption A7).
pub trait Store: Send + Sync + 'static {
    fn read(
        &self,
        key: &str,
    ) -> impl Future<Output = Result<Option<StoredRecord>, StoreError>> + Send;

    fn cas(
        &self,
        key: &str,
        expect: Option<u64>,
        new: StoredRecord,
    ) -> impl Future<Output = CasOutcome> + Send;
}

/// An in-memory store for tests. Linearizable because every operation takes
/// one lock.
#[derive(Default)]
pub struct MemStore {
    records: Mutex<HashMap<String, StoredRecord>>,
}

impl MemStore {
    pub fn new() -> Self {
        Self::default()
    }

    /// The current record, for test assertions.
    pub fn get(&self, key: &str) -> Option<StoredRecord> {
        self.records.lock().unwrap().get(key).copied()
    }

    /// Applies `f` atomically if the record still names `owner` at `fence`
    /// and is not released: the in-memory equivalent of a fenced write
    /// (spec 3.5). Returns `None` if the check failed.
    pub fn fenced<T>(&self, key: &str, owner: u64, fence: u64, f: impl FnOnce() -> T) -> Option<T> {
        let records = self.records.lock().unwrap();
        match records.get(key) {
            Some(r) if r.record.owner == owner && r.record.fence == fence && !r.record.released => {
                Some(f())
            }
            _ => None,
        }
    }

    /// Applies a conditional write synchronously.
    pub fn cas_now(&self, key: &str, expect: Option<u64>, new: StoredRecord) -> CasOutcome {
        let mut records = self.records.lock().unwrap();
        let current = records.get(key).copied();
        if current.map(|r| r.record.version) == expect {
            records.insert(key.to_string(), new);
            CasOutcome::Ok
        } else {
            CasOutcome::Conflict(current)
        }
    }
}

impl Store for MemStore {
    async fn read(&self, key: &str) -> Result<Option<StoredRecord>, StoreError> {
        Ok(self.get(key))
    }

    async fn cas(&self, key: &str, expect: Option<u64>, new: StoredRecord) -> CasOutcome {
        self.cas_now(key, expect, new)
    }
}

impl<S: Store> Store for std::sync::Arc<S> {
    fn read(
        &self,
        key: &str,
    ) -> impl Future<Output = Result<Option<StoredRecord>, StoreError>> + Send {
        (**self).read(key)
    }

    fn cas(
        &self,
        key: &str,
        expect: Option<u64>,
        new: StoredRecord,
    ) -> impl Future<Output = CasOutcome> + Send {
        (**self).cas(key, expect, new)
    }
}
