//! A lease-based distributed lock client for Amazon DynamoDB and Aurora
//! DSQL, with fencing tokens.
//!
//! All protocol decisions are made by a sans-IO state machine (the
//! `distributed-lock-core` crate, an implementation detail of this one),
//! whose Lean model (extracted by Aeneas) is proved to refine a Veil protocol
//! model. This crate drives it: it reads the clock, applies timeouts, sends
//! requests and turns their results into events. The
//! [README](https://github.com/marcbrooker/lease-client#readme) says what is
//! proved, what is model-checked and what is only tested; the
//! [spec](https://github.com/marcbrooker/lease-client/blob/main/docs/spec.md)
//! gives the properties and the assumptions they rest on.
//!
//! The backends are behind features: `dynamodb` ([`dynamodb::DynamoStore`])
//! and `dsql` ([`dsql::DsqlStore`]). [`MemStore`] is an in-memory store for
//! tests.
//!
//! ```no_run
//! # async fn example() -> Result<(), distributed_lock_client::Error> {
//! use distributed_lock_client::{Config, LockClient, MemStore};
//! use std::time::Duration;
//!
//! let client = LockClient::new(MemStore::new(), Config::default())?;
//! if let Some(lease) = client.acquire("job-42", Duration::from_secs(30)).await? {
//!     // Use lease.guard() for fenced writes, lease.is_valid() for
//!     // timing-based exclusion.
//!     lease.release().await?;
//! }
//! # Ok(()) }
//! ```

#![forbid(unsafe_code)]

mod client;
pub mod codec;
#[cfg(shuttle)]
pub mod conn_slot;
#[cfg(all(not(shuttle), feature = "dsql"))]
mod conn_slot;
mod rt;
mod store;

#[cfg(shuttle)]
pub use rt::shuttle_time;

#[cfg(feature = "dsql")]
pub mod dsql;
#[cfg(feature = "dynamodb")]
pub mod dynamodb;

#[cfg(distributed_lock_test_hooks)]
pub use client::Validity;
pub use client::{random_id, Config, Error, FenceGuard, Lease, LeaseStatus, LockClient};
pub use lock_core::Record;
pub use store::{CasOutcome, FencedOutcome, MemStore, Store, StoreError, StoredRecord};
