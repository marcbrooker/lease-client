//! A lease-based distributed lock client for Amazon DynamoDB and Aurora
//! DSQL.
//!
//! All protocol decisions are made by the sans-IO state machine in
//! [`lock_core`], whose Lean model (extracted by Aeneas) is proved to refine
//! the Veil protocol model. This crate drives it: see `docs/` for what is
//! proved, what is model-checked, and what is only tested.
//!
//! ```no_run
//! # async fn example() -> Result<(), lock_client::Error> {
//! use lock_client::{Config, LockClient, MemStore};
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
mod store;

#[cfg(feature = "dsql")]
pub mod dsql;
#[cfg(feature = "dynamodb")]
pub mod dynamodb;

#[cfg(feature = "sim-hooks")]
pub use client::Validity;
pub use client::{random_id, Config, Error, FenceGuard, Lease, LeaseStatus, LockClient};
pub use lock_core::Record;
pub use store::{CasOutcome, FencedOutcome, MemStore, Store, StoreError, StoredRecord};
