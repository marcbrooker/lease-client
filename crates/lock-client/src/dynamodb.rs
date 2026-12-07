//! DynamoDB backend (spec 1.3 and 5).
//!
//! The table needs a string partition key (default attribute name `key`).
//! Use a single-region table: multi-region eventually consistent global
//! tables break assumption A5, and multi-region strongly consistent tables
//! reject the transactions fenced writes need.
//!
//! - `read` is `GetItem` with `ConsistentRead`.
//! - `cas` is `PutItem` conditioned on the stored `version` (or on the item
//!   not existing), with `ReturnValuesOnConditionCheckFailure=ALL_OLD` so a
//!   conflict carries the current record.
//! - Every error other than a failed condition is reported as `Unknown`
//!   unless the request certainly did not reach DynamoDB or certainly cannot
//!   succeed. The SDK's own retries are left on: a retry that conflicts with
//!   the client's own earlier write is recognised by its writer nonce (spec
//!   3.1 step 5, Veil mutation 7).
//! - An outcome that says nothing was applied (`Fatal`, and for `fenced`
//!   also `Retry`) holds only for a request the SDK sent once. After a
//!   retry, an earlier attempt may have been applied and answered with an
//!   error the SDK retried (a 500, a dropped connection), so the outcome is
//!   `Unknown` instead: the retry's `AccessDeniedException` says nothing
//!   about the attempt before it (issue #2).

use std::collections::HashMap;
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::Arc;
use std::time::Duration;

use aws_sdk_dynamodb::config::interceptors::BeforeTransmitInterceptorContextRef;
use aws_sdk_dynamodb::config::{ConfigBag, Intercept, RuntimeComponents};
use aws_sdk_dynamodb::error::BoxError;
use aws_sdk_dynamodb::error::{ProvideErrorMetadata, SdkError};
use aws_sdk_dynamodb::operation::put_item::PutItemError;
use aws_sdk_dynamodb::types::{
    AttributeValue, ConditionCheck, ReturnValuesOnConditionCheckFailure, TransactWriteItem,
};
use aws_sdk_dynamodb::Client;

use crate::codec::{self, Raw};
use crate::store::{settle_cas, CasOutcome, FencedOutcome, Store, StoreError, StoredRecord};
use crate::{random_id, FenceGuard};
use lock_core::WriteAnswer;

/// Counts the attempts the SDK makes for one request, retries included.
#[derive(Debug, Clone, Default)]
struct Attempts(Arc<AtomicU32>);

impl Attempts {
    fn count(&self) -> u32 {
        self.0.load(Ordering::SeqCst)
    }

    /// Whether a "not applied" from the last attempt still holds for the
    /// whole call (`lock_core::settle`, proved in Lean): only if the SDK
    /// sent the request once.
    fn not_applied_holds(&self) -> bool {
        lock_core::settle(self.count(), lock_core::Attempt::NotApplied)
            == lock_core::Attempt::NotApplied
    }
}

impl Intercept for Attempts {
    fn name(&self) -> &'static str {
        "lease-client attempt counter"
    }

    fn read_before_attempt(
        &self,
        _: &BeforeTransmitInterceptorContextRef<'_>,
        _: &RuntimeComponents,
        _: &mut ConfigBag,
    ) -> Result<(), BoxError> {
        self.0.fetch_add(1, Ordering::SeqCst);
        Ok(())
    }
}

#[derive(Clone)]
pub struct DynamoStore {
    client: Client,
    table: String,
    key_attr: String,
    /// How long `fenced` waits for DynamoDB, SDK retries included.
    fenced_timeout: Duration,
    /// How long `read` and `cas` wait for DynamoDB, SDK retries included.
    request_timeout: Duration,
}

/// How many times `cas` sends a write again after `TransactionConflictException`,
/// and the first delay, doubled each time (10, 20, 40, 80 ms).
const CONFLICT_RETRIES: u32 = 4;
const CONFLICT_BACKOFF: std::time::Duration = std::time::Duration::from_millis(5);

const FATAL_CODES: &[&str] = &[
    "ResourceNotFoundException",
    "ValidationException",
    "AccessDeniedException",
    "UnrecognizedClientException",
    "MissingAuthenticationTokenException",
    // A wrong secret key: every attempt is refused alike (issue #31).
    "InvalidSignatureException",
];

fn to_raw(v: &AttributeValue) -> Raw {
    match v {
        AttributeValue::N(s) => Raw::Num(s.clone()),
        AttributeValue::Bool(b) => Raw::Bool(*b),
        AttributeValue::S(_) => Raw::Other("a string"),
        AttributeValue::Null(_) => Raw::Other("null"),
        _ => Raw::Other("another DynamoDB type"),
    }
}

/// The outcome of a `PutItem` that DynamoDB rejected with
/// `ConditionalCheckFailedException`, given the record it returned
/// (`ALL_OLD`; `None`: absent). `Conflict` promises the condition failed, and
/// the refinement assumes it of every conflict (its hypothesis `E`). A
/// returned record that still satisfies the condition contradicts the
/// rejection; it is reported as `Unknown`, which is always safe, rather than
/// trusted. The test is `lock_core::condition_holds`, proved in Lean.
#[cfg(test)]
fn condition_failed(expect: Option<u64>, cur: Option<StoredRecord>) -> CasOutcome {
    settle_cas(
        expect,
        WriteAnswer::NotApplied { certain: true },
        Some(Ok(cur)),
        "DynamoDB reported a failed condition",
    )
}

fn from_raw(r: Raw) -> AttributeValue {
    match r {
        Raw::Num(s) => AttributeValue::N(s),
        Raw::Int(i) => AttributeValue::N(i.to_string()),
        Raw::Bool(b) => AttributeValue::Bool(b),
        Raw::Other(_) => AttributeValue::Null(true),
    }
}

impl DynamoStore {
    pub fn new(client: Client, table: impl Into<String>) -> Self {
        DynamoStore {
            client,
            table: table.into(),
            key_attr: "key".to_string(),
            fenced_timeout: Duration::from_secs(5),
            request_timeout: Duration::from_secs(5),
        }
    }

    /// Uses a partition key attribute other than `key`.
    ///
    /// # Panics
    ///
    /// If `attr` is the name of a lock record field (`owner`, `fence`,
    /// `version`, `released`, `writer` or `lease_ms`): the key would
    /// overwrite that field on every write, and the record would no longer
    /// decode.
    pub fn with_key_attribute(mut self, attr: impl Into<String>) -> Self {
        let attr = attr.into();
        assert!(
            !codec::FIELDS.contains(&attr.as_str()),
            "the key attribute {attr:?} is a lock record field"
        );
        self.key_attr = attr;
        self
    }

    /// How long [`DynamoStore::fenced`] waits for DynamoDB's answer, the
    /// SDK's retries included, before returning [`FencedOutcome::Unknown`].
    /// The default is 5 s. Without a bound, an endpoint or path that
    /// accepts the request and never answers would hold the caller for as
    /// long as the SDK's own timeouts allow, minutes by default.
    pub fn with_fenced_timeout(mut self, limit: Duration) -> Self {
        self.fenced_timeout = limit;
        self
    }

    /// How long `read` and `cas` wait for DynamoDB's answer, the SDK's
    /// retries included. The default is 5 s. The driver's `rpc_timeout` ends
    /// its own wait sooner; this bounds a call made some other way.
    pub fn with_request_timeout(mut self, limit: Duration) -> Self {
        self.request_timeout = limit;
        self
    }

    /// Builds a store from the default AWS configuration chain.
    pub async fn from_env(table: impl Into<String>) -> Self {
        // await-audit: setup: building a store from the environment is setup the application does once, not a request the lock client makes.
        let cfg = aws_config::load_from_env().await;
        Self::new(Client::new(&cfg), table)
    }

    pub fn client(&self) -> &Client {
        &self.client
    }

    pub fn table(&self) -> &str {
        &self.table
    }

    fn key(&self, key: &str) -> (String, AttributeValue) {
        (self.key_attr.clone(), AttributeValue::S(key.to_string()))
    }

    fn decode(item: &HashMap<String, AttributeValue>) -> Result<StoredRecord, StoreError> {
        codec::decode(|f| item.get(f).map(to_raw)).map_err(|e| StoreError::Fatal(e.to_string()))
    }

    /// Applies `items` in one transaction, together with a check that the
    /// lock record still names `guard`'s session (spec 3.5, P3).
    ///
    /// Returns `Fatal` without sending anything if an item puts, updates or
    /// deletes in the lock table: only the lock client may write lock
    /// records, and deleting one breaks assumption A7. (A condition check on
    /// the lock table is allowed.) Tables are compared by name, or by the
    /// name in a table ARN.
    pub async fn fenced(&self, guard: &FenceGuard, items: Vec<TransactWriteItem>) -> FencedOutcome {
        let name = |t: &str| t.rsplit_once(":table/").map_or(t, |(_, n)| n).to_string();
        let lock_table = name(&self.table);
        for item in &items {
            let tables = [
                item.put().map(|p| p.table_name()),
                item.update().map(|u| u.table_name()),
                item.delete().map(|d| d.table_name()),
            ];
            if tables.into_iter().flatten().any(|t| name(t) == lock_table) {
                return FencedOutcome::Fatal(format!(
                    "a fenced write must not write to the lock table {}",
                    self.table
                ));
            }
        }
        let (k, v) = self.key(&guard.key);
        let check = ConditionCheck::builder()
            .table_name(&self.table)
            .key(k, v)
            .condition_expression("#o = :o AND #f = :f AND #r = :false")
            .expression_attribute_names("#o", codec::OWNER)
            .expression_attribute_names("#f", codec::FENCE)
            .expression_attribute_names("#r", codec::RELEASED)
            .expression_attribute_values(":o", AttributeValue::N(guard.owner.to_string()))
            .expression_attribute_values(":f", AttributeValue::N(guard.fence.to_string()))
            .expression_attribute_values(":false", AttributeValue::Bool(false))
            .build();
        let check = match check {
            Ok(c) => c,
            Err(e) => return FencedOutcome::Fatal(e.to_string()),
        };
        let mut all = vec![TransactWriteItem::builder().condition_check(check).build()];
        all.extend(items);
        let attempts = Attempts::default();
        let send = self
            .client
            .transact_write_items()
            .set_transact_items(Some(all))
            // Our own token, from the OS generator. The SDK's draws from a
            // generator that `fork` copies, so forked workers sent the same
            // tokens, and DynamoDB refused or deduplicated every call but
            // the first to use each one (issue #34). The SDK's retries of
            // this call still share it.
            .client_request_token(format!("{:016x}{:016x}", random_id(), random_id()))
            .customize()
            .interceptor(attempts.clone())
            .send();
        // The application calls `fenced` directly, so no `rpc_timeout` bounds
        // it, and the SDK's defaults leave an unanswered request waiting for
        // minutes. A request that runs out of time may have been applied.
        let out = match tokio::time::timeout(self.fenced_timeout, send).await {
            Ok(r) => self.fenced_outcome(r),
            Err(_) => {
                return FencedOutcome::Unknown(format!(
                    "no answer within the fenced timeout {:?}",
                    self.fenced_timeout
                ))
            }
        };
        // `Rejected` is settled too: a retry is checked as a new request once
        // its `ClientRequestToken` is more than 10 minutes old, so a lock
        // check that fails on a retry says nothing about an earlier attempt
        // that applied (issue #7).
        match out {
            FencedOutcome::Rejected if !attempts.not_applied_holds() => FencedOutcome::Unknown(
                format!(
                    "the lock check failed (after {} attempts: an earlier one may have been applied)",
                    attempts.count()
                ),
            ),
            FencedOutcome::Fatal(m) | FencedOutcome::Retry(m) if !attempts.not_applied_holds() => {
                FencedOutcome::Unknown(format!(
                    "{m} (after {} attempts: an earlier one may have been applied)",
                    attempts.count()
                ))
            }
            out => out,
        }
    }

    fn fenced_outcome(
        &self,
        r: Result<
            aws_sdk_dynamodb::operation::transact_write_items::TransactWriteItemsOutput,
            SdkError<
                aws_sdk_dynamodb::operation::transact_write_items::TransactWriteItemsError,
                aws_sdk_dynamodb::config::http::HttpResponse,
            >,
        >,
    ) -> FencedOutcome {
        match r {
            Ok(_) => FencedOutcome::Applied,
            Err(SdkError::ServiceError(se)) => {
                let e = se.err();
                if e.code() == Some("TransactionCanceledException") {
                    let reasons = match e {
                        aws_sdk_dynamodb::operation::transact_write_items::TransactWriteItemsError::TransactionCanceledException(t) => {
                            t.cancellation_reasons().to_vec()
                        }
                        _ => vec![],
                    };
                    let first = reasons.first().and_then(|r| r.code());
                    if first == Some("ConditionalCheckFailed") {
                        return FencedOutcome::Rejected;
                    }
                    // Cancelled for another reason (a conflicting transaction,
                    // throttling): nothing was applied; the caller may retry.
                    return FencedOutcome::Retry(format!("transaction cancelled: {reasons:?}"));
                }
                match e.code() {
                    Some(c) if FATAL_CODES.contains(&c) => FencedOutcome::Fatal(format!("{e}")),
                    _ => FencedOutcome::Unknown(format!("{e}")),
                }
            }
            Err(SdkError::ConstructionFailure(e)) => FencedOutcome::Fatal(format!("{e:?}")),
            Err(e) => FencedOutcome::Unknown(format!("{e}")),
        }
    }
}

impl Store for DynamoStore {
    /// Bounded by `with_request_timeout` (default 5 s), whoever calls it.
    async fn read(&self, key: &str) -> Result<Option<StoredRecord>, StoreError> {
        let limit = self.request_timeout;
        match tokio::time::timeout(limit, self.read_unbounded(key)).await {
            Ok(r) => r,
            Err(_) => Err(StoreError::Transient(format!(
                "no answer within the request timeout {limit:?}"
            ))),
        }
    }

    /// Bounded by `with_request_timeout` (default 5 s), whoever calls it. A
    /// write that runs out of time may have been applied: `Unknown`.
    async fn cas(&self, key: &str, expect: Option<u64>, new: StoredRecord) -> CasOutcome {
        let limit = self.request_timeout;
        match tokio::time::timeout(limit, self.cas_unbounded(key, expect, new)).await {
            Ok(r) => r,
            Err(_) => {
                CasOutcome::Unknown(format!("no answer within the request timeout {limit:?}"))
            }
        }
    }
}

impl DynamoStore {
    async fn read_unbounded(&self, key: &str) -> Result<Option<StoredRecord>, StoreError> {
        let (k, v) = self.key(key);
        let out = self
            .client
            .get_item()
            .table_name(&self.table)
            .key(k, v)
            .consistent_read(true)
            .send()
            .await;
        match out {
            Ok(o) => match o.item() {
                None => Ok(None),
                Some(item) => Self::decode(item).map(Some),
            },
            Err(SdkError::ServiceError(se)) => match se.err().code() {
                Some(c) if FATAL_CODES.contains(&c) => {
                    Err(StoreError::Fatal(format!("{}", se.err())))
                }
                _ => Err(StoreError::Transient(format!("{}", se.err()))),
            },
            Err(SdkError::ConstructionFailure(e)) => Err(StoreError::Fatal(format!("{e:?}"))),
            Err(e) => Err(StoreError::Transient(format!("{e}"))),
        }
    }

    async fn cas_unbounded(&self, key: &str, expect: Option<u64>, new: StoredRecord) -> CasOutcome {
        if let Err(e) = codec::check(&new) {
            return CasOutcome::Fatal(e.to_string());
        }
        let (k, v) = self.key(key);
        let mut item: HashMap<String, AttributeValue> = codec::encode(&new)
            .into_iter()
            .map(|(f, r)| (f.to_string(), from_raw(r)))
            .collect();
        item.insert(k, v);
        let req = self
            .client
            .put_item()
            .table_name(&self.table)
            .set_item(Some(item))
            .return_values_on_condition_check_failure(ReturnValuesOnConditionCheckFailure::AllOld);
        let req = match expect {
            None => req
                .condition_expression("attribute_not_exists(#k)")
                .expression_attribute_names("#k", &self.key_attr),
            Some(ver) => req
                .condition_expression("#v = :v")
                .expression_attribute_names("#v", codec::VERSION)
                .expression_attribute_values(":v", AttributeValue::N(ver.to_string())),
        };
        // A `PutItem` on an item that an ongoing transaction includes is
        // rejected with `TransactionConflictException`, and every `fenced`
        // transaction includes the lock item as a `ConditionCheck`, so a
        // holder's own fenced writes can make its heartbeat meet one. The SDK
        // does not retry it. Sent once, it was certainly not applied, so send
        // it again a few times, briefly apart (issue #9); otherwise it would
        // be `Unknown` and the next heartbeat a whole period away. The
        // driver's `rpc_timeout` still bounds the call.
        let mut conflicts = 0;
        let (r, attempts) = loop {
            let attempts = Attempts::default();
            let r = req
                .clone()
                .customize()
                .interceptor(attempts.clone())
                .send()
                .await;
            let conflict = matches!(&r, Err(SdkError::ServiceError(se))
                if se.err().code() == Some("TransactionConflictException"));
            if conflict && attempts.not_applied_holds() && conflicts < CONFLICT_RETRIES {
                conflicts += 1;
                tokio::time::sleep(CONFLICT_BACKOFF * (1 << conflicts)).await;
                continue;
            }
            break (r, attempts);
        };
        // A "not applied" from the last attempt holds for the call only if
        // the SDK sent it once (`lock_core::settle`).
        let certain = attempts.not_applied_holds();
        let retried = |m: String| {
            if certain {
                m
            } else {
                format!(
                    "{m} (after {} attempts: an earlier one may have been applied)",
                    attempts.count()
                )
            }
        };
        let (write, read, why) = match r {
            Ok(_) => (WriteAnswer::Applied, None, String::new()),
            Err(SdkError::ServiceError(se)) => match se.err() {
                // The condition failed, and the record it failed against
                // came back with the answer (`ALL_OLD`).
                PutItemError::ConditionalCheckFailedException(c) => {
                    let cur = match c.item() {
                        None => Ok(None),
                        Some(item) => Self::decode(item).map(Some),
                    };
                    (
                        WriteAnswer::NotApplied { certain },
                        Some(cur),
                        "DynamoDB reported a failed condition".to_string(),
                    )
                }
                e => match e.code() {
                    Some(c) if FATAL_CODES.contains(&c) && certain => {
                        (WriteAnswer::Fatal, None, format!("{e}"))
                    }
                    // Throttling and server errors, or a fatal error after
                    // a retry: the write may have landed.
                    _ => (WriteAnswer::Unknown, None, retried(format!("{e}"))),
                },
            },
            // Never sent.
            Err(SdkError::ConstructionFailure(e)) => (WriteAnswer::Fatal, None, format!("{e:?}")),
            Err(e) => (WriteAnswer::Unknown, None, format!("{e}")),
        };
        settle_cas(expect, write, read, &why)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rec(version: u64) -> StoredRecord {
        StoredRecord {
            record: crate::Record {
                owner: 1,
                fence: 1,
                version,
                released: false,
                writer: 5,
            },
            lease_ms: 1_000,
        }
    }

    #[test]
    fn a_rejected_write_is_a_conflict_only_if_the_returned_record_fails_the_condition() {
        // The record moved on, exists when absence was expected, or is gone.
        assert_eq!(
            condition_failed(Some(3), Some(rec(4))),
            CasOutcome::Conflict(Some(rec(4)))
        );
        assert_eq!(
            condition_failed(None, Some(rec(1))),
            CasOutcome::Conflict(Some(rec(1)))
        );
        assert_eq!(condition_failed(Some(3), None), CasOutcome::Conflict(None));
        // A rejection the returned record contradicts is not trusted.
        assert!(matches!(
            condition_failed(Some(3), Some(rec(3))),
            CasOutcome::Unknown(_)
        ));
        assert!(matches!(
            condition_failed(None, None),
            CasOutcome::Unknown(_)
        ));
    }
}
