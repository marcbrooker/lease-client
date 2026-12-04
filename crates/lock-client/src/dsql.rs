//! Aurora DSQL backend (spec 1.3 and 5).
//!
//! DSQL runs optimistic concurrency control at snapshot isolation. A single
//! conditional `UPDATE` (or `INSERT ... ON CONFLICT DO NOTHING`) in its own
//! transaction is a correct compare-and-set: concurrent writers of the same
//! row conflict at commit. A fenced transaction must make the lock row part
//! of its write set; reading it is not enough (assumption A6, Veil mutation
//! 8). [`DsqlStore::fenced`] does this with a no-op update of the lock row.
//!
//! Every value is stored as `bigint`, so `codec` limits them to `i64::MAX`.
//!
//! Lock clients connect as a dedicated custom database role, which needs
//! only `dsql:DbConnect` and `SELECT`, `INSERT` and `UPDATE` on the lock
//! table (plus whatever its fenced writes touch). [`DsqlAdmin`] is the
//! separate, one-time setup path that connects as `admin` to create the
//! table and role and grant those privileges. No `DsqlStore` holds admin
//! authority.

use std::sync::Arc;
use std::time::Duration;

use aws_config::SdkConfig;
use aws_sdk_dsql::auth_token::{AuthTokenGenerator, Config as TokenConfig};
use tokio::sync::{oneshot, Mutex};

/// Where the test-hooks pause (`cfg(distributed_lock_test_hooks)`) stops a fenced transaction: it signals
/// the first channel and waits on the second. Without that feature nothing
/// can construct one, so production fenced transactions never pause.
type Pause = (oneshot::Sender<()>, oneshot::Receiver<()>);
use tokio_postgres::error::SqlState;
use tokio_postgres::types::ToSql;
use tokio_postgres::Client;

use crate::codec::{self, Raw};
use crate::store::{CasOutcome, FencedOutcome, Store, StoreError, StoredRecord};
use crate::FenceGuard;

/// A lock store on one DSQL table, connected as a custom database role.
pub struct DsqlStore {
    endpoint: String,
    region: String,
    sdk: SdkConfig,
    role: String,
    table: String,
    conn: Mutex<Slot>,
    /// How long `fenced` waits for the connection before giving up.
    fenced_wait: Duration,
    /// After a failed connect, when the next may start (`Reconnect`).
    reconnect: std::sync::Mutex<Reconnect>,
    /// Test seam: replaces the IAM-and-TLS connect with a local one.
    #[cfg(test)]
    connector: Option<Connector>,
}

#[cfg(test)]
type Connector = Arc<
    dyn Fn() -> std::pin::Pin<
            Box<dyn std::future::Future<Output = Result<Client, StoreError>> + Send>,
        > + Send
        + Sync,
>;

/// The store's one connection.
/// Paces reconnects after a connect fails. A connect costs the server far
/// more than a query (TLS, IAM authentication, a session), and the failures
/// that are worth retrying (53300 too many connections, 57P03 cannot
/// connect now) mean the server is short of exactly that. So after a failed
/// connect, requests fail at once with the same error, without connecting,
/// until a delay has passed: 100 ms doubled for each consecutive failure, up
/// to 5 s, with equal jitter. A successful connect resets it. The driver's
/// own retry backoff still applies on top.
#[derive(Default)]
struct Reconnect {
    failures: u32,
    not_before: Option<tokio::time::Instant>,
    last: Option<StoreError>,
}

impl Reconnect {
    const BASE: Duration = Duration::from_millis(100);
    const MAX: Duration = Duration::from_secs(5);

    /// The error to return instead of connecting, while backing off.
    fn holding_off(&self, now: tokio::time::Instant) -> Option<StoreError> {
        match (self.not_before, &self.last) {
            (Some(t), Some(e)) if now < t => Some(match e {
                StoreError::Fatal(m) => StoreError::Fatal(m.clone()),
                StoreError::Transient(m) => StoreError::Transient(format!(
                    "{m} (not reconnecting for {} ms after the failed connect)",
                    (t - now).as_millis()
                )),
            }),
            _ => None,
        }
    }

    fn failed(&mut self, now: tokio::time::Instant, e: &StoreError) {
        self.failures = self.failures.saturating_add(1);
        let doublings = (self.failures - 1).min(16);
        let d = Self::BASE.saturating_mul(1 << doublings).min(Self::MAX);
        let ms = d.as_millis() as u64;
        let jittered = ms / 2 + rand::random_range(0..=ms - ms / 2);
        self.not_before = Some(now + Duration::from_millis(jittered));
        self.last = Some(e.clone());
    }

    fn succeeded(&mut self) {
        *self = Reconnect::default();
    }
}

enum Slot {
    Empty,
    /// A connect running in its own task, so a request that is cancelled
    /// while it waits (the driver's `rpc_timeout`) does not cancel it.
    Connecting(tokio::task::JoinHandle<Result<Client, StoreError>>),
    Ready(Client),
}

/// Clears the connection slot on drop unless the request finished.
struct Discard<'a> {
    conn: &'a mut Slot,
    done: bool,
}

impl Drop for Discard<'_> {
    fn drop(&mut self) {
        if !self.done {
            *self.conn = Slot::Empty;
        }
    }
}

/// The database role a connection logs in as. It also decides the IAM
/// action the caller needs and the kind of token signed for it.
enum Login<'a> {
    /// `admin`: `dsql:DbConnectAdmin`.
    Admin,
    /// A custom role mapped to the caller with `AWS IAM GRANT`:
    /// `dsql:DbConnect`.
    Role(&'a str),
}

fn valid_identifier(s: &str) -> bool {
    let mut b = s.bytes();
    matches!(b.next(), Some(c) if c.is_ascii_lowercase() || c == b'_')
        && b.all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == b'_')
        && s.len() <= 63
}

enum Failure {
    /// The statement certainly did not take effect.
    NotApplied(String),
    /// It may have.
    Unknown(String),
    Fatal(String),
}

/// The server's message when there is one; tokio-postgres's own `Display`
/// is just "db error".
fn describe(e: &tokio_postgres::Error) -> String {
    match e.as_db_error() {
        Some(d) => format!("{}: {} ({})", d.severity(), d.message(), d.code().code()),
        None => e.to_string(),
    }
}

/// The outcome of a conditional write that certainly did not apply, given
/// the record read afterwards. `Conflict` promises the condition failed
/// (`Store::cas`), and the core treats a same-fence `Conflict` on a
/// heartbeat as a lost lock. A statement can also fail for other reasons
/// (an OCC abort, 40001, or any other server error) while the record still
/// matches `expect`; reporting that as `Conflict` would end a live session.
/// It is reported as `Unknown` instead, which is always safe: the core reads
/// the record and keeps the lease.
fn not_applied(expect: Option<u64>, cur: Option<StoredRecord>, why: String) -> CasOutcome {
    if lock_core::condition_holds(expect, cur.as_ref().map(|c| c.record)) {
        CasOutcome::Unknown(format!("not applied, though the condition holds: {why}"))
    } else {
        CasOutcome::Conflict(cur)
    }
}

/// An IAM role or user ARN, safe to place in a SQL string literal.
fn valid_iam_arn(s: &str) -> bool {
    s.starts_with("arn:")
        && s.len() <= 2048
        && s.bytes()
            .all(|c| c.is_ascii_alphanumeric() || b":/_+=,.@-".contains(&c))
}

async fn connect(
    sdk: &SdkConfig,
    endpoint: &str,
    region: &str,
    login: Login<'_>,
) -> Result<Client, StoreError> {
    let signer = AuthTokenGenerator::new(
        TokenConfig::builder()
            .hostname(endpoint)
            .region(aws_config::Region::new(region.to_string()))
            .build()
            .map_err(|e| StoreError::Fatal(e.to_string()))?,
    );
    let (token, user) = match login {
        Login::Admin => (signer.db_connect_admin_auth_token(sdk).await, "admin"),
        Login::Role(role) => (signer.db_connect_auth_token(sdk).await, role),
    };
    let token = token.map_err(|e| StoreError::Transient(e.to_string()))?;
    let mut cfg = tokio_postgres::Config::new();
    cfg.host(endpoint)
        .port(5432)
        .user(user)
        .dbname("postgres")
        .password(token.as_str())
        .ssl_mode(tokio_postgres::config::SslMode::Require)
        .connect_timeout(Duration::from_secs(10))
        // A peer that vanished is noticed in about 10 s, not after minutes
        // of TCP retransmission. (A request the caller times out discards
        // the connection at once; see `with_conn`.)
        .keepalives(true)
        .keepalives_idle(Duration::from_secs(5))
        .keepalives_interval(Duration::from_secs(2))
        .keepalives_retries(3);
    let mut roots = rustls::RootCertStore::empty();
    roots.extend(webpki_roots::TLS_SERVER_ROOTS.iter().cloned());
    let tls_cfg = rustls::ClientConfig::builder_with_provider(Arc::new(
        rustls::crypto::ring::default_provider(),
    ))
    .with_safe_default_protocol_versions()
    .map_err(|e| StoreError::Fatal(e.to_string()))?
    .with_root_certificates(roots)
    .with_no_client_auth();
    let tls = tokio_postgres_rustls::MakeRustlsConnect::new(tls_cfg);
    let (client, conn) = cfg.connect(tls).await.map_err(|e| match e.code() {
        Some(code) => startup_failure(code, describe(&e)),
        None => StoreError::Transient(e.to_string()),
    })?;
    tokio::spawn(conn);
    Ok(client)
}

/// A SQLSTATE the server sent while refusing a new connection. A refused
/// login (no such role, no IAM mapping, a bad token, no such database)
/// will not start working on a retry, so it is `Fatal`. A server that is
/// busy or not yet ready (class 53 insufficient resources, such as 53300
/// too many connections; 57P03 cannot connect now; class 08 connection
/// exceptions) may accept the next attempt, so it is `Transient`: a
/// reconnect during a heartbeat is retried inside the hold window instead
/// of ending the lease. Anything else stays `Fatal`, as before.
fn startup_failure(code: &SqlState, m: String) -> StoreError {
    let c = code.code();
    if c.starts_with("53") || c.starts_with("08") || c == "57P03" {
        StoreError::Transient(m)
    } else {
        StoreError::Fatal(m)
    }
}

fn classify(e: &tokio_postgres::Error) -> Failure {
    let m = describe(e);
    match e.code() {
        // OCC conflict at commit: the transaction was aborted.
        Some(c) if *c == SqlState::T_R_SERIALIZATION_FAILURE => Failure::NotApplied(m),
        Some(c)
            if *c == SqlState::UNDEFINED_TABLE
                || *c == SqlState::INSUFFICIENT_PRIVILEGE
                || *c == SqlState::SYNTAX_ERROR
                || *c == SqlState::INVALID_PASSWORD =>
        {
            Failure::Fatal(m)
        }
        // Any other server error was reported before commit completed.
        Some(_) => Failure::NotApplied(m),
        // No SQLSTATE: the connection failed, possibly after sending.
        None => Failure::Unknown(m),
    }
}

/// Where a fenced transaction failed. Before COMMIT nothing can have
/// applied; a failure of the COMMIT itself may come after the server
/// committed.
enum Fenced {
    BeforeCommit(tokio_postgres::Error),
    AtCommit(tokio_postgres::Error),
}

impl From<tokio_postgres::Error> for Fenced {
    fn from(e: tokio_postgres::Error) -> Self {
        Fenced::BeforeCommit(e)
    }
}

/// The outcome of a fenced transaction whose COMMIT returned an error.
/// Only an OCC abort (40001) or an error that the transaction could never
/// commit (`classify`'s fatal set) says the writes did not apply. Any other
/// SQLSTATE at COMMIT (40003 statement completion unknown, a connection or
/// operator failure) can arrive after the server committed, so it is
/// `Unknown`, not `Retry`: a caller that retried on `Retry` could apply its
/// writes twice.
fn commit_failure(e: &tokio_postgres::Error) -> FencedOutcome {
    match classify(e) {
        Failure::NotApplied(m) if e.code() == Some(&SqlState::T_R_SERIALIZATION_FAILURE) => {
            FencedOutcome::Retry(m)
        }
        Failure::NotApplied(m) | Failure::Unknown(m) => FencedOutcome::Unknown(m),
        Failure::Fatal(m) => FencedOutcome::Fatal(m),
    }
}

impl DsqlStore {
    /// `endpoint` is the cluster endpoint, `<id>.dsql.<region>.on.aws`.
    /// `role` is the custom database role to log in as (not `admin`); the
    /// caller's IAM identity needs `dsql:DbConnect` and an `AWS IAM GRANT`
    /// mapping to it. `table` is the lock table. Both must be plain
    /// lowercase SQL identifiers. See [`DsqlAdmin`] for setting them up.
    pub fn new(
        sdk: SdkConfig,
        endpoint: impl Into<String>,
        region: impl Into<String>,
        role: impl Into<String>,
        table: impl Into<String>,
    ) -> Result<Self, String> {
        let (role, table) = (role.into(), table.into());
        if !valid_identifier(&role) {
            return Err(format!("invalid role name {role:?}"));
        }
        if role == "admin" {
            return Err(
                "lock clients must not connect as admin; create a role with DsqlAdmin".into(),
            );
        }
        if !valid_identifier(&table) {
            return Err(format!("invalid table name {table:?}"));
        }
        Ok(DsqlStore {
            endpoint: endpoint.into(),
            region: region.into(),
            sdk,
            role,
            table,
            conn: Mutex::new(Slot::Empty),
            fenced_wait: Duration::from_secs(5),
            reconnect: std::sync::Mutex::default(),
            #[cfg(test)]
            connector: None,
        })
    }

    /// Starts a connect in its own task. It is bounded by the connect
    /// timeout, not by any one request's `rpc_timeout`.
    fn spawn_connect(&self) -> tokio::task::JoinHandle<Result<Client, StoreError>> {
        #[cfg(test)]
        if let Some(f) = &self.connector {
            return tokio::spawn(f());
        }
        let (sdk, endpoint, region, role) = (
            self.sdk.clone(),
            self.endpoint.clone(),
            self.region.clone(),
            self.role.clone(),
        );
        tokio::spawn(async move { connect(&sdk, &endpoint, &region, Login::Role(&role)).await })
    }

    #[cfg(distributed_lock_test_hooks)]
    async fn connect(&self) -> Result<Client, StoreError> {
        connect(
            &self.sdk,
            &self.endpoint,
            &self.region,
            Login::Role(&self.role),
        )
        .await
    }

    /// Runs `f` on a live connection, reconnecting if the old one closed.
    ///
    /// If this future is dropped before `f` finishes (the driver's
    /// `rpc_timeout`, or a caller's), the connection is discarded: it may be
    /// half-open, or still carry the unfinished request, and `is_closed()`
    /// would not say so until TCP gives up. The next call reconnects. A
    /// request abandoned this way is one the driver already treats as
    /// `Unknown`.
    ///
    /// A reconnect runs in its own task. If the request waiting for it is
    /// cancelled, the connect goes on, and the next request waits for the
    /// same connect instead of starting a new one, so a connect slower than
    /// `rpc_timeout` still completes and fills the slot.
    ///
    /// `wait` bounds the wait for the connection mutex (`None`: unbounded,
    /// for callers the driver already times out). A request that gives up
    /// there has sent nothing.
    async fn with_conn<T>(
        &self,
        wait: Option<Duration>,
        f: impl AsyncFnOnce(&mut Client) -> T,
    ) -> Result<T, StoreError> {
        let mut guard = match wait {
            // await-audit: bounded: only `read` and `cas` pass `None`, and the driver wraps both in rpc_timeout; `fenced` passes Some(fenced_wait) and is bounded below.
            None => self.conn.lock().await,
            Some(d) => tokio::time::timeout(d, self.conn.lock())
                .await
                .map_err(|_| {
                    StoreError::Transient("timed out waiting for the connection".into())
                })?,
        };
        if matches!(&*guard, Slot::Ready(c) if c.is_closed()) {
            *guard = Slot::Empty;
        }
        if matches!(*guard, Slot::Empty) {
            let held = self
                .reconnect
                .lock()
                .unwrap()
                .holding_off(tokio::time::Instant::now());
            if let Some(e) = held {
                return Err(e);
            }
            *guard = Slot::Connecting(self.spawn_connect());
        }
        let connected = match &mut *guard {
            // Awaited by reference: dropping this future leaves the task
            // and its handle in the slot.
            // await-audit: task: the connect runs in its own spawned task, bounded by the 10 s connect timeout; this waits on its handle by reference.
            Slot::Connecting(h) => Some(h.await),
            _ => None,
        };
        match connected {
            Some(Ok(Ok(c))) => {
                self.reconnect.lock().unwrap().succeeded();
                *guard = Slot::Ready(c);
            }
            Some(Ok(Err(e))) => {
                *guard = Slot::Empty;
                self.reconnect
                    .lock()
                    .unwrap()
                    .failed(tokio::time::Instant::now(), &e);
                return Err(e);
            }
            Some(Err(e)) => {
                *guard = Slot::Empty;
                return Err(StoreError::Transient(format!("connect task failed: {e}")));
            }
            None => {}
        }
        let mut slot = Discard {
            conn: &mut guard,
            done: false,
        };
        let Slot::Ready(client) = &mut *slot.conn else {
            unreachable!("connected above");
        };
        let out = f(client).await;
        slot.done = true;
        Ok(out)
    }

    async fn read_on(
        client: &Client,
        table: &str,
        key: &str,
    ) -> Result<Option<StoredRecord>, StoreError> {
        let sql = format!(
            "SELECT owner, fence, version, released, writer, lease_ms FROM {table} WHERE key = $1"
        );
        let rows = client
            .query(&sql, &[&key])
            .await
            .map_err(|e| match classify(&e) {
                Failure::Fatal(m) => StoreError::Fatal(m),
                Failure::NotApplied(m) | Failure::Unknown(m) => StoreError::Transient(m),
            })?;
        let Some(row) = rows.first() else {
            return Ok(None);
        };
        let get = |i: usize| -> Raw {
            match row.try_get::<_, i64>(i) {
                Ok(v) => Raw::Int(v),
                Err(_) => match row.try_get::<_, bool>(i) {
                    Ok(b) => Raw::Bool(b),
                    Err(_) => Raw::Other("an unexpected SQL type"),
                },
            }
        };
        let cols = [
            codec::OWNER,
            codec::FENCE,
            codec::VERSION,
            codec::RELEASED,
            codec::WRITER,
            codec::LEASE_MS,
        ];
        codec::decode(|f| cols.iter().position(|c| *c == f).map(get))
            .map(Some)
            .map_err(|e| StoreError::Fatal(e.to_string()))
    }

    /// Applies `statements` in one transaction that first writes the lock row
    /// conditional on it still naming `guard`'s session (spec 3.5, P3).
    ///
    /// Writing the lock row, not just reading it, is what makes this safe
    /// under snapshot isolation (A6): a takeover that commits while this
    /// transaction is open writes the same row, so DSQL aborts whichever
    /// commits second. A transaction that only read the lock row could commit
    /// a stale fence after a newer holder's write (Veil mutation 8).
    ///
    /// `statements` must not write to the lock table: only the lock client
    /// may write lock records. This is not checked (the statements are SQL
    /// text), but the role [`DsqlAdmin::grant_lock_table`] creates cannot
    /// delete them.
    ///
    /// How long [`DsqlStore::fenced`] waits for the store's one connection
    /// when another request holds it, before returning
    /// [`FencedOutcome::Retry`] with nothing applied. The default is 5 s.
    /// Without a bound, a `fenced` call in the same task as an unpolled
    /// request that holds the connection would wait forever (futurelock).
    pub fn with_fenced_wait(mut self, wait: Duration) -> Self {
        self.fenced_wait = wait;
        self
    }

    /// Keep fenced transactions short: well under `rpc_timeout`, and so well
    /// under the heartbeat period. The store has one connection, so this
    /// transaction holds up the holder's heartbeats and reads while it runs,
    /// and a transaction that outlasts the lease loses the lock (its commit
    /// then aborts as `Retry`). Moving it to its own connection would not
    /// help: it writes the lock row and so does every heartbeat, so a long
    /// transaction would conflict with the next heartbeat and abort instead.
    pub async fn fenced(
        &self,
        guard: &FenceGuard,
        statements: &[(&str, &[&(dyn ToSql + Sync)])],
    ) -> FencedOutcome {
        self.fenced_inner(guard, statements, None).await
    }

    /// Test hook, not part of the API: `fenced` with a pause after the
    /// lock-row write and before the statements and commit, so a test can
    /// race a takeover against an open fenced transaction. It holds the
    /// store's connection until `resume` fires. Only built with the
    /// `distributed_lock_test_hooks` cfg, which production builds must
    /// not enable.
    #[cfg(distributed_lock_test_hooks)]
    pub async fn fenced_with_pause(
        &self,
        guard: &FenceGuard,
        statements: &[(&str, &[&(dyn ToSql + Sync)])],
        reached: tokio::sync::oneshot::Sender<()>,
        resume: tokio::sync::oneshot::Receiver<()>,
    ) -> FencedOutcome {
        self.fenced_inner(guard, statements, Some((reached, resume)))
            .await
    }

    /// Test hook, not part of the API: a fresh connection outside the
    /// store's own, for tests that run SQL the store would never issue (such
    /// as the read-only lock check that A6 rules out). Only built with the
    /// `distributed_lock_test_hooks` cfg.
    #[cfg(distributed_lock_test_hooks)]
    pub async fn connect_for_tests(&self) -> Result<Client, StoreError> {
        self.connect().await
    }

    #[cfg(distributed_lock_test_hooks)]
    async fn pause(p: Option<Pause>) {
        if let Some((reached, resume)) = p {
            let _ = reached.send(());
            let _ = resume.await;
        }
    }

    #[cfg(not(distributed_lock_test_hooks))]
    async fn pause(_: Option<Pause>) {}

    async fn fenced_inner(
        &self,
        guard: &FenceGuard,
        statements: &[(&str, &[&(dyn ToSql + Sync)])],
        pause: Option<Pause>,
    ) -> FencedOutcome {
        let table = self.table.clone();
        let r = self
            .with_conn(Some(self.fenced_wait), async |c| {
                let tx = c.transaction().await?;
                // A no-op update, so the lock row joins this transaction's
                // write set (A6).
                let lock_sql = format!(
                    "UPDATE {table} SET writer = writer \
                     WHERE key = $1 AND owner = $2 AND fence = $3 AND released = false"
                );
                let params: [&(dyn ToSql + Sync); 3] =
                    [&guard.key, &(guard.owner as i64), &(guard.fence as i64)];
                if tx.execute(&lock_sql, &params).await? != 1 {
                    tx.rollback().await?;
                    return Ok::<_, Fenced>(false);
                }
                Self::pause(pause).await;
                for (sql, params) in statements {
                    tx.execute(*sql, params).await?;
                }
                tx.commit().await.map_err(Fenced::AtCommit)?;
                Ok(true)
            })
            .await;
        match r {
            Err(StoreError::Fatal(m)) => FencedOutcome::Fatal(m),
            Err(StoreError::Transient(m)) => FencedOutcome::Retry(m),
            Ok(Ok(true)) => FencedOutcome::Applied,
            Ok(Ok(false)) => FencedOutcome::Rejected,
            Ok(Err(Fenced::BeforeCommit(e))) => match classify(&e) {
                Failure::NotApplied(m) => FencedOutcome::Retry(m),
                Failure::Unknown(m) => FencedOutcome::Unknown(m),
                Failure::Fatal(m) => FencedOutcome::Fatal(m),
            },
            Ok(Err(Fenced::AtCommit(e))) => commit_failure(&e),
        }
    }
}

/// One-time setup of a cluster for lock clients, connected as `admin`. The
/// caller needs `dsql:DbConnectAdmin`. Run it from a deployment or migration
/// step, not from the lock clients themselves.
pub struct DsqlAdmin {
    client: Client,
}

impl DsqlAdmin {
    pub async fn connect(
        sdk: &SdkConfig,
        endpoint: &str,
        region: &str,
    ) -> Result<DsqlAdmin, StoreError> {
        Ok(DsqlAdmin {
            client: connect(sdk, endpoint, region, Login::Admin).await?,
        })
    }

    /// Runs `sql` (one or more statements, no parameters). DSQL runs each
    /// DDL statement in its own transaction and does not mix DDL with DML,
    /// so pass one DDL statement per call. Use it to create and grant the
    /// tables that fenced writes touch.
    pub async fn batch_execute(&self, sql: &str) -> Result<(), StoreError> {
        self.client
            .batch_execute(sql)
            .await
            .map_err(|e| StoreError::Fatal(describe(&e)))
    }

    /// Creates the lock table `table` if it does not exist.
    pub async fn create_lock_table(&self, table: &str) -> Result<(), StoreError> {
        if !valid_identifier(table) {
            return Err(StoreError::Fatal(format!("invalid table name {table:?}")));
        }
        self.batch_execute(&format!(
            "CREATE TABLE IF NOT EXISTS {table} (key text PRIMARY KEY, owner bigint NOT NULL, \
             fence bigint NOT NULL, version bigint NOT NULL, released boolean NOT NULL, \
             writer bigint NOT NULL, lease_ms bigint NOT NULL)"
        ))
        .await
    }

    /// Creates the login role `role` if it does not exist, and maps the IAM
    /// role or user `iam_arn` to it if that mapping does not exist.
    pub async fn create_role(&self, role: &str, iam_arn: &str) -> Result<(), StoreError> {
        if !valid_identifier(role) || role == "admin" {
            return Err(StoreError::Fatal(format!("invalid role name {role:?}")));
        }
        if !valid_iam_arn(iam_arn) {
            return Err(StoreError::Fatal(format!("invalid IAM ARN {iam_arn:?}")));
        }
        let fatal = |e: tokio_postgres::Error| StoreError::Fatal(describe(&e));
        let exists = !self
            .client
            .query("SELECT 1 FROM pg_roles WHERE rolname = $1", &[&role])
            .await
            .map_err(fatal)?
            .is_empty();
        if !exists {
            self.batch_execute(&format!("CREATE ROLE {role} WITH LOGIN"))
                .await?;
        }
        let mapped = !self
            .client
            .query(
                "SELECT 1 FROM sys.iam_pg_role_mappings WHERE pg_role_name = $1 AND arn = $2",
                &[&role, &iam_arn],
            )
            .await
            .map_err(fatal)?
            .is_empty();
        if !mapped {
            self.batch_execute(&format!("AWS IAM GRANT {role} TO '{iam_arn}'"))
                .await?;
        }
        Ok(())
    }

    /// Grants `role` what a lock client needs on the lock table `table`:
    /// `SELECT`, `INSERT` and `UPDATE`. Records are never deleted (A7), so
    /// not `DELETE`.
    pub async fn grant_lock_table(&self, role: &str, table: &str) -> Result<(), StoreError> {
        if !valid_identifier(role) || !valid_identifier(table) {
            return Err(StoreError::Fatal(format!(
                "invalid role or table name {role:?}, {table:?}"
            )));
        }
        self.batch_execute(&format!(
            "GRANT SELECT, INSERT, UPDATE ON {table} TO {role}"
        ))
        .await
    }
}

impl Store for DsqlStore {
    async fn read(&self, key: &str) -> Result<Option<StoredRecord>, StoreError> {
        let table = self.table.clone();
        self.with_conn(None, async |c| Self::read_on(c, &table, key).await)
            .await?
    }

    async fn cas(&self, key: &str, expect: Option<u64>, new: StoredRecord) -> CasOutcome {
        if let Err(e) = codec::check(&new) {
            return CasOutcome::Fatal(e.to_string());
        }
        let table = self.table.clone();
        let r = new.record;
        let vals: [i64; 5] = [
            r.owner as i64,
            r.fence as i64,
            r.version as i64,
            r.writer as i64,
            new.lease_ms as i64,
        ];
        let res = self
            .with_conn(None, async |c| {
                let applied = match expect {
                    None => {
                        let sql = format!(
                            "INSERT INTO {table} (key, owner, fence, version, released, writer, lease_ms) \
                             VALUES ($1, $2, $3, $4, $5, $6, $7) ON CONFLICT (key) DO NOTHING"
                        );
                        c.execute(&sql, &[&key, &vals[0], &vals[1], &vals[2], &r.released, &vals[3], &vals[4]])
                            .await
                    }
                    Some(v) => {
                        let sql = format!(
                            "UPDATE {table} SET owner = $2, fence = $3, version = $4, released = $5, \
                             writer = $6, lease_ms = $7 WHERE key = $1 AND version = $8"
                        );
                        c.execute(
                            &sql,
                            &[&key, &vals[0], &vals[1], &vals[2], &r.released, &vals[3], &vals[4], &(v as i64)],
                        )
                        .await
                    }
                };
                let why = match applied {
                    Ok(1) => return CasOutcome::Ok,
                    Ok(_) => "the condition failed".to_string(),
                    Err(e) => match classify(&e) {
                        Failure::NotApplied(m) => m,
                        Failure::Unknown(m) => return CasOutcome::Unknown(m),
                        Failure::Fatal(m) => return CasOutcome::Fatal(m),
                    },
                };
                match Self::read_on(c, &table, key).await {
                    Ok(cur) => not_applied(expect, cur, why),
                    // The write certainly failed, but without the current
                    // record the core must resolve it as Unknown.
                    Err(StoreError::Transient(m)) => CasOutcome::Unknown(m),
                    Err(StoreError::Fatal(m)) => CasOutcome::Fatal(m),
                }
            })
            .await;
        match res {
            Ok(o) => o,
            // Could not connect: the write was never sent.
            Err(StoreError::Transient(m)) => CasOutcome::Unknown(m),
            Err(StoreError::Fatal(m)) => CasOutcome::Fatal(m),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn new(role: &str, table: &str) -> Result<DsqlStore, String> {
        let sdk = SdkConfig::builder().build();
        DsqlStore::new(sdk, "x.dsql.us-west-2.on.aws", "us-west-2", role, table)
    }

    #[test]
    fn lock_clients_cannot_connect_as_admin() {
        assert!(new("admin", "locks").is_err());
        assert!(new("lock_client", "locks").is_ok());
        assert!(new("Lock-Client", "locks").is_err());
        assert!(new("lock_client", "locks; drop").is_err());
    }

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
    fn a_failed_write_is_a_conflict_only_if_the_condition_failed() {
        let why = || "40001".to_string();
        // The heartbeat expected version 3 and the record is still at 3: the
        // UPDATE failed for another reason. Not a lost lock.
        assert!(matches!(
            not_applied(Some(3), Some(rec(3)), why()),
            CasOutcome::Unknown(_)
        ));
        assert!(matches!(
            not_applied(None, None, why()),
            CasOutcome::Unknown(_)
        ));
        // The record moved on, or exists when absence was expected.
        assert_eq!(
            not_applied(Some(3), Some(rec(4)), why()),
            CasOutcome::Conflict(Some(rec(4)))
        );
        assert_eq!(
            not_applied(None, Some(rec(1)), why()),
            CasOutcome::Conflict(Some(rec(1)))
        );
        assert_eq!(
            not_applied(Some(3), None, why()),
            CasOutcome::Conflict(None)
        );
    }

    /// A local server that completes the Postgres startup handshake and then
    /// never answers, which is how a half-open connection looks to the
    /// client. Counts connections and the queries it receives.
    async fn silent_server(
        listener: tokio::net::TcpListener,
        conns: Arc<std::sync::atomic::AtomicUsize>,
        queries: Arc<std::sync::atomic::AtomicUsize>,
    ) {
        use std::sync::atomic::Ordering;
        use tokio::io::{AsyncReadExt, AsyncWriteExt};
        while let Ok((mut sock, _)) = listener.accept().await {
            conns.fetch_add(1, Ordering::SeqCst);
            let queries = queries.clone();
            tokio::spawn(async move {
                let len = sock.read_i32().await.unwrap() as usize;
                let mut body = vec![0u8; len - 4];
                sock.read_exact(&mut body).await.unwrap();
                // AuthenticationOk, then ReadyForQuery (idle).
                sock.write_all(&[b'R', 0, 0, 0, 8, 0, 0, 0, 0])
                    .await
                    .unwrap();
                sock.write_all(&[b'Z', 0, 0, 0, 5, b'I']).await.unwrap();
                let mut buf = [0u8; 4096];
                while let Ok(n) = sock.read(&mut buf).await {
                    if n == 0 {
                        return;
                    }
                    // A Parse message starts every extended-protocol query.
                    if buf[..n].contains(&b'P') {
                        queries.fetch_add(1, Ordering::SeqCst);
                    }
                }
            });
        }
    }

    #[tokio::test]
    async fn a_timed_out_request_discards_its_connection() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let port = listener.local_addr().unwrap().port();
        let conns = Arc::new(AtomicUsize::new(0));
        let queries = Arc::new(AtomicUsize::new(0));
        tokio::spawn(silent_server(listener, conns.clone(), queries.clone()));

        // No credentials, so a reconnect fails fast and locally.
        let sdk = SdkConfig::builder()
            .behavior_version(aws_config::BehaviorVersion::latest())
            .build();
        let store = DsqlStore::new(sdk, "127.0.0.1", "us-east-1", "lock_client", "locks").unwrap();
        let mut cfg = tokio_postgres::Config::new();
        cfg.host("127.0.0.1")
            .port(port)
            .user("lock_client")
            .dbname("postgres")
            .ssl_mode(tokio_postgres::config::SslMode::Disable);
        let (client, conn) = cfg.connect(tokio_postgres::NoTls).await.unwrap();
        tokio::spawn(conn);
        *store.conn.lock().await = Slot::Ready(client);

        // The driver bounds every request with rpc_timeout.
        let first = tokio::time::timeout(Duration::from_millis(300), store.read("k")).await;
        assert!(first.is_err(), "the silent server should not answer");
        assert!(
            matches!(*store.conn.lock().await, Slot::Empty),
            "the timed-out connection was kept"
        );
        // The next request reconnects (and fails at once, with no
        // credentials) instead of queueing on the dead socket.
        let second = tokio::time::timeout(Duration::from_secs(2), store.read("k"))
            .await
            .expect("the second read hung on the old connection");
        assert!(second.is_err());
        tokio::time::sleep(Duration::from_millis(50)).await;
        assert_eq!(conns.load(Ordering::SeqCst), 1);
        assert_eq!(
            queries.load(Ordering::SeqCst),
            1,
            "a request reused the dead socket"
        );
    }

    /// Futurelock on the store's one connection. A task polls a `fenced`
    /// call until it holds the connection mutex (waiting on a server that
    /// never answers), stops polling it, and awaits a second `fenced` call.
    /// The second waits on the mutex with no timeout of its own: `read` and
    /// `cas` are bounded by the driver's `rpc_timeout`, but `fenced` is
    /// called directly by the user and is not. Neither call can finish.
    ///
    /// `fenced` bounds that wait (`with_fenced_wait`), so the second call
    /// returns `Retry` with nothing applied.
    #[tokio::test]
    async fn fenced_does_not_futurelock_behind_an_unpolled_fenced() {
        use std::sync::atomic::AtomicUsize;
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let port = listener.local_addr().unwrap().port();
        tokio::spawn(silent_server(
            listener,
            Arc::new(AtomicUsize::new(0)),
            Arc::new(AtomicUsize::new(0)),
        ));
        let sdk = SdkConfig::builder()
            .behavior_version(aws_config::BehaviorVersion::latest())
            .build();
        let store = DsqlStore::new(sdk, "127.0.0.1", "us-east-1", "lock_client", "locks")
            .unwrap()
            .with_fenced_wait(Duration::from_secs(1));
        let mut cfg = tokio_postgres::Config::new();
        cfg.host("127.0.0.1")
            .port(port)
            .user("lock_client")
            .dbname("postgres")
            .ssl_mode(tokio_postgres::config::SslMode::Disable);
        let (client, conn) = cfg.connect(tokio_postgres::NoTls).await.unwrap();
        tokio::spawn(conn);
        *store.conn.lock().await = Slot::Ready(client);

        let guard = FenceGuard {
            key: "k".into(),
            owner: 1,
            fence: 1,
        };
        let stuck = tokio::time::timeout(Duration::from_secs(5), async {
            let first = store.fenced(&guard, &[]);
            let mut first = std::pin::pin!(first);
            // One poll: `first` now holds the connection mutex.
            std::future::poll_fn(|cx| {
                let _ = std::future::Future::poll(first.as_mut(), cx);
                std::task::Poll::Ready(())
            })
            .await;
            // `first` stays alive and unpolled while we wait for the mutex.
            store.fenced(&guard, &[]).await
        })
        .await;
        let second = stuck.expect("second fenced call never returned");
        assert!(
            matches!(second, FencedOutcome::Retry(_)),
            "unexpected outcome {second:?}"
        );
    }

    #[test]
    fn iam_arns_are_checked_before_they_reach_sql() {
        assert!(valid_iam_arn("arn:aws:iam::123456789012:role/Console"));
        assert!(valid_iam_arn(
            "arn:aws:iam::123456789012:role/path/svc-role_1"
        ));
        assert!(!valid_iam_arn("arn:aws:iam::1:role/x'; DROP TABLE t; --"));
        assert!(!valid_iam_arn("role/Console"));
    }
}

#[cfg(test)]
#[path = "dsql_fake_pg.rs"]
mod fake_pg;

/// `DsqlStore`'s error handling, against a scripted Postgres server
/// (`dsql_fake_pg.rs`). Each test injects a connection to the fake into the
/// store, the way `connect()` would have produced one, so the real `cas`,
/// `read` and `fenced` code runs, down to tokio-postgres and SQLSTATE
/// classification.
#[cfg(test)]
mod faults {
    use super::fake_pg::{start, Answer, Log, Val};
    use super::*;
    use crate::Record;

    const ME: u64 = 1;

    fn stored(owner: u64, fence: u64, version: u64, released: bool) -> StoredRecord {
        StoredRecord {
            record: Record {
                owner,
                fence,
                version,
                released,
                writer: 42,
            },
            lease_ms: 10_000,
        }
    }

    fn row(r: StoredRecord) -> Answer {
        Answer::Rows(vec![vec![
            ("owner", Val::Int(r.record.owner as i64)),
            ("fence", Val::Int(r.record.fence as i64)),
            ("version", Val::Int(r.record.version as i64)),
            ("released", Val::Bool(r.record.released)),
            ("writer", Val::Int(r.record.writer as i64)),
            ("lease_ms", Val::Int(r.lease_ms as i64)),
        ]])
    }

    /// A store connected to a fake server that answers with `script`.
    async fn store(
        script: impl Fn(&str, bool) -> Answer + Send + Sync + 'static,
    ) -> (DsqlStore, Log) {
        let (port, log) = start(Arc::new(script)).await;
        // No credentials, so a reconnect fails fast and locally.
        let sdk = SdkConfig::builder()
            .behavior_version(aws_config::BehaviorVersion::latest())
            .build();
        let s = DsqlStore::new(sdk, "127.0.0.1", "us-east-1", "lock_client", "locks").unwrap();
        let mut cfg = tokio_postgres::Config::new();
        cfg.host("127.0.0.1")
            .port(port)
            .user("lock_client")
            .dbname("postgres")
            .ssl_mode(tokio_postgres::config::SslMode::Disable);
        let (client, conn) = cfg.connect(tokio_postgres::NoTls).await.unwrap();
        tokio::spawn(conn);
        *s.conn.lock().await = Slot::Ready(client);
        (s, log)
    }

    /// Answers by statement kind; anything else succeeds with no rows.
    fn by_kind(
        update: Answer,
        select: Answer,
    ) -> impl Fn(&str, bool) -> Answer + Send + Sync + 'static {
        move |sql, _| {
            if sql.starts_with("UPDATE") || sql.starts_with("INSERT") {
                update.clone()
            } else if sql.starts_with("SELECT") {
                select.clone()
            } else {
                Answer::Count(0)
            }
        }
    }

    fn heartbeat() -> StoredRecord {
        stored(ME, 3, 8, false)
    }

    #[tokio::test]
    async fn an_occ_abort_with_the_record_unchanged_is_unknown_not_a_conflict() {
        // The heartbeat expected version 7; the record is still at 7.
        let (s, _) = store(by_kind(
            Answer::Error("40001"),
            row(stored(ME, 3, 7, false)),
        ))
        .await;
        assert!(matches!(
            s.cas("k", Some(7), heartbeat()).await,
            CasOutcome::Unknown(_)
        ));
    }

    #[tokio::test]
    async fn an_occ_abort_after_the_record_moved_on_is_a_conflict() {
        let newer = stored(2, 4, 8, false);
        let (s, _) = store(by_kind(Answer::Error("40001"), row(newer))).await;
        assert_eq!(
            s.cas("k", Some(7), heartbeat()).await,
            CasOutcome::Conflict(Some(newer))
        );
    }

    #[tokio::test]
    async fn any_other_server_error_with_the_record_unchanged_is_unknown() {
        // 53300: too many connections; 57014: statement cancelled.
        for code in ["53300", "57014", "XX000"] {
            let (s, _) = store(by_kind(Answer::Error(code), row(stored(ME, 3, 7, false)))).await;
            assert!(
                matches!(
                    s.cas("k", Some(7), heartbeat()).await,
                    CasOutcome::Unknown(_)
                ),
                "{code}"
            );
        }
    }

    #[tokio::test]
    async fn zero_rows_updated_is_a_conflict_with_the_current_record() {
        let newer = stored(2, 4, 8, false);
        let (s, _) = store(by_kind(Answer::Count(0), row(newer))).await;
        assert_eq!(
            s.cas("k", Some(7), heartbeat()).await,
            CasOutcome::Conflict(Some(newer))
        );
        // An insert that found the row already there.
        let (s, _) = store(by_kind(Answer::Count(0), row(newer))).await;
        assert_eq!(
            s.cas("k", None, stored(ME, 1, 1, false)).await,
            CasOutcome::Conflict(Some(newer))
        );
        // An update of a row that is gone: absent.
        let (s, _) = store(by_kind(Answer::Count(0), Answer::Rows(vec![]))).await;
        assert_eq!(
            s.cas("k", Some(7), heartbeat()).await,
            CasOutcome::Conflict(None)
        );
    }

    #[tokio::test]
    async fn a_write_whose_connection_drops_is_unknown() {
        let (s, _) = store(by_kind(Answer::Drop, Answer::Rows(vec![]))).await;
        assert!(matches!(
            s.cas("k", Some(7), heartbeat()).await,
            CasOutcome::Unknown(_)
        ));
    }

    #[tokio::test]
    async fn a_failed_write_whose_re_read_fails_is_unknown() {
        let (s, _) = store(by_kind(Answer::Error("40001"), Answer::Error("53300"))).await;
        assert!(matches!(
            s.cas("k", Some(7), heartbeat()).await,
            CasOutcome::Unknown(_)
        ));
    }

    #[tokio::test]
    async fn a_missing_table_or_missing_privilege_is_fatal() {
        for code in ["42P01", "42501"] {
            let (s, _) = store(by_kind(Answer::Error(code), Answer::Error(code))).await;
            assert!(
                matches!(s.cas("k", Some(7), heartbeat()).await, CasOutcome::Fatal(_)),
                "{code}"
            );
            assert!(
                matches!(s.read("k").await, Err(StoreError::Fatal(_))),
                "{code}"
            );
        }
    }

    /// A store connected to the fake server whose reconnects also go to the
    /// fake server, so a dropped request (which discards the connection)
    /// is followed by a working one.
    async fn reconnecting_store(
        script: impl Fn(&str, bool) -> Answer + Send + Sync + 'static,
    ) -> (DsqlStore, Log) {
        let (port, log) = start(Arc::new(script)).await;
        let sdk = SdkConfig::builder()
            .behavior_version(aws_config::BehaviorVersion::latest())
            .build();
        let mut s = DsqlStore::new(sdk, "127.0.0.1", "us-east-1", "lock_client", "locks").unwrap();
        let connect = move || async move {
            let mut cfg = tokio_postgres::Config::new();
            cfg.host("127.0.0.1")
                .port(port)
                .user("lock_client")
                .dbname("postgres")
                .ssl_mode(tokio_postgres::config::SslMode::Disable);
            let (client, conn) = cfg
                .connect(tokio_postgres::NoTls)
                .await
                .map_err(|e| StoreError::Transient(e.to_string()))?;
            tokio::spawn(conn);
            Ok(client)
        };
        s.connector = Some(Arc::new(move || Box::pin(connect())));
        *s.conn.lock().await = Slot::Ready(connect().await.unwrap());
        (s, log)
    }

    /// Polls `fut` until it completes (`Some`) or has returned `Pending` `k`
    /// times (`None`), leaving it where it stopped.
    async fn advance<F: std::future::Future>(
        mut fut: std::pin::Pin<&mut F>,
        k: usize,
    ) -> Option<F::Output> {
        let mut pendings = 0;
        std::future::poll_fn(|cx| match fut.as_mut().poll(cx) {
            std::task::Poll::Ready(out) => std::task::Poll::Ready(Some(out)),
            std::task::Poll::Pending => {
                pendings += 1;
                if pendings >= k {
                    std::task::Poll::Ready(None)
                } else {
                    std::task::Poll::Pending
                }
            }
        })
        .await
    }

    /// `cas`, `read` and `fenced` dropped at every await they have (the
    /// connection mutex, the connect, the transaction's round trips, the
    /// commit): the connection mutex is free, the next requests complete
    /// on a fresh connection, and no more transactions commit than were
    /// started.
    #[tokio::test]
    async fn dropped_at_every_await_leaves_the_store_usable() {
        let guard = FenceGuard {
            key: "k".into(),
            owner: ME,
            fence: 3,
        };
        for op in ["cas", "read", "fenced"] {
            let mut completed = false;
            for k in 1..300 {
                let (s, log) =
                    reconnecting_store(by_kind(Answer::Count(1), row(stored(ME, 3, 7, false))))
                        .await;
                let done = {
                    let fut = async {
                        match op {
                            "cas" => drop(s.cas("k", Some(7), heartbeat()).await),
                            "read" => drop(s.read("k").await),
                            _ => drop(s.fenced(&guard, &[]).await),
                        }
                    };
                    advance(std::pin::pin!(fut), k).await.is_some()
                };
                if done {
                    completed = true;
                    break;
                }
                let ctx = format!("{op} dropped at await {k}");
                assert!(
                    s.conn.try_lock().is_ok(),
                    "{ctx}: the connection mutex is held"
                );
                let read = tokio::time::timeout(Duration::from_secs(5), s.read("k"))
                    .await
                    .unwrap_or_else(|_| panic!("{ctx}: the next read hung"));
                assert!(matches!(read, Ok(Some(_))), "{ctx}: next read {read:?}");
                let next = tokio::time::timeout(Duration::from_secs(5), s.fenced(&guard, &[]))
                    .await
                    .unwrap_or_else(|_| panic!("{ctx}: the next fenced call hung"));
                assert_eq!(next, FencedOutcome::Applied, "{ctx}");
                let commits = log
                    .lock()
                    .unwrap()
                    .iter()
                    .filter(|q| q.to_uppercase().starts_with("COMMIT"))
                    .count();
                let started = 1 + usize::from(op == "fenced");
                assert!(
                    commits <= started,
                    "{ctx}: {commits} commits for {started} fenced calls"
                );
            }
            assert!(completed, "{op} never completed within 300 awaits");
        }
    }

    #[tokio::test]
    async fn a_connect_slower_than_rpc_timeout_still_completes() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        let (port, _log) = start(Arc::new(by_kind(Answer::Count(0), Answer::Rows(vec![])))).await;
        let sdk = SdkConfig::builder()
            .behavior_version(aws_config::BehaviorVersion::latest())
            .build();
        let mut s = DsqlStore::new(sdk, "127.0.0.1", "us-east-1", "lock_client", "locks").unwrap();
        let connects = Arc::new(AtomicUsize::new(0));
        let n = connects.clone();
        // Each connect takes over a second, as TLS and an IAM token can on a
        // slow network; every request is bounded at 300 ms.
        s.connector = Some(Arc::new(move || {
            n.fetch_add(1, Ordering::SeqCst);
            Box::pin(async move {
                tokio::time::sleep(Duration::from_millis(1000)).await;
                let mut cfg = tokio_postgres::Config::new();
                cfg.host("127.0.0.1")
                    .port(port)
                    .user("lock_client")
                    .dbname("postgres")
                    .ssl_mode(tokio_postgres::config::SslMode::Disable);
                let (client, conn) = cfg
                    .connect(tokio_postgres::NoTls)
                    .await
                    .map_err(|e| StoreError::Transient(e.to_string()))?;
                tokio::spawn(conn);
                Ok(client)
            })
        }));
        let mut ok = false;
        for _ in 0..10 {
            if let Ok(r) = tokio::time::timeout(Duration::from_millis(300), s.read("k")).await {
                assert_eq!(r, Ok(None));
                ok = true;
                break;
            }
        }
        assert!(ok, "no request completed: each one restarted the connect");
        assert_eq!(
            connects.load(Ordering::SeqCst),
            1,
            "the connect was restarted"
        );
    }

    /// A server refusing connections (53300 too many connections, say) is
    /// not sent a new connect on every request: after a failed connect,
    /// requests fail at once until a doubling, jittered delay has passed.
    #[tokio::test(start_paused = true)]
    async fn failed_connects_back_off() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        let sdk = SdkConfig::builder()
            .behavior_version(aws_config::BehaviorVersion::latest())
            .build();
        let mut s = DsqlStore::new(sdk, "127.0.0.1", "us-east-1", "lock_client", "locks").unwrap();
        let connects = Arc::new(AtomicUsize::new(0));
        let n = connects.clone();
        s.connector = Some(Arc::new(move || {
            n.fetch_add(1, Ordering::SeqCst);
            Box::pin(async { Err(StoreError::Transient("53300 too many connections".into())) })
        }));
        // A request every 10 ms for 10 s: 1,000 requests.
        let start = tokio::time::Instant::now();
        let mut errors = 0;
        while start.elapsed() < Duration::from_secs(10) {
            if let Err(StoreError::Transient(_)) = s.read("k").await {
                errors += 1;
            }
            tokio::time::sleep(Duration::from_millis(10)).await;
        }
        assert_eq!(errors, 1_000, "every request fails, and stays transient");
        // Delays of 100, 200, ..., 3200 ms and then 5 s, each at least half
        // that: at most 8 connects in 10 s.
        let made = connects.load(Ordering::SeqCst);
        assert!((3..=8).contains(&made), "{made} connects in 10 s");
    }

    #[test]
    fn the_reconnect_delay_doubles_and_a_success_resets_it() {
        let now = tokio::time::Instant::now();
        let e = StoreError::Transient("57P03 cannot connect now".into());
        let mut r = Reconnect::default();
        let mut delays = vec![];
        for _ in 0..8 {
            r.failed(now, &e);
            delays.push((r.not_before.unwrap() - now).as_millis());
        }
        // Equal jitter: between half and all of 100, 200, ..., 5000 ms.
        for (d, full) in delays
            .iter()
            .zip([100, 200, 400, 800, 1_600, 3_200, 5_000, 5_000])
        {
            assert!((full / 2..=full).contains(d), "{delays:?}");
        }
        assert!(r.holding_off(now).is_some());
        assert!(r.holding_off(now + Duration::from_secs(5)).is_none());
        // A fatal connect error stays fatal while holding off.
        r.failed(now, &StoreError::Fatal("28P01 bad password".into()));
        assert!(matches!(r.holding_off(now), Some(StoreError::Fatal(_))));
        r.succeeded();
        assert!(r.holding_off(now).is_none());
        r.failed(now, &e);
        assert!((r.not_before.unwrap() - now).as_millis() <= 100);
    }

    #[test]
    fn a_busy_server_refusing_a_connection_is_transient() {
        let transient = |c: &str| {
            matches!(
                startup_failure(&SqlState::from_code(c), c.into()),
                StoreError::Transient(_)
            )
        };
        // Busy or not ready: the next attempt may succeed.
        for c in ["53300", "53000", "53200", "57P03", "08006", "08004"] {
            assert!(transient(c), "{c}");
        }
        // A refused login, or no such database, will not.
        for c in ["28000", "28P01", "3D000", "42501", "XX000"] {
            assert!(!transient(c), "{c}");
        }
    }

    #[tokio::test]
    async fn read_outcomes() {
        let r = stored(2, 4, 8, true);
        let (s, _) = store(by_kind(Answer::Count(0), row(r))).await;
        assert_eq!(s.read("k").await, Ok(Some(r)));
        let (s, _) = store(by_kind(Answer::Count(0), Answer::Rows(vec![]))).await;
        assert_eq!(s.read("k").await, Ok(None));
        let (s, _) = store(by_kind(Answer::Count(0), Answer::Error("40001"))).await;
        assert!(matches!(s.read("k").await, Err(StoreError::Transient(_))));
        let (s, _) = store(by_kind(Answer::Count(0), Answer::Drop)).await;
        assert!(matches!(s.read("k").await, Err(StoreError::Transient(_))));
        // A fence stored as text: refused, not misread (P10).
        let bad = Answer::Rows(vec![vec![
            ("owner", Val::Int(2)),
            ("fence", Val::Text("4".into())),
            ("version", Val::Int(8)),
            ("released", Val::Bool(false)),
            ("writer", Val::Int(42)),
            ("lease_ms", Val::Int(10_000)),
        ]]);
        let (s, _) = store(by_kind(Answer::Count(0), bad)).await;
        assert!(matches!(s.read("k").await, Err(StoreError::Fatal(_))));
    }

    fn guard() -> FenceGuard {
        FenceGuard {
            key: "k".into(),
            owner: ME,
            fence: 3,
        }
    }

    /// A fenced transaction: the lock-row update, then one insert, then
    /// COMMIT, each answered as given.
    async fn fenced(lock_row: Answer, insert: Answer, commit: Answer) -> (FencedOutcome, Log) {
        let (s, log) = store(move |sql, _| {
            if sql.starts_with("UPDATE") {
                lock_row.clone()
            } else if sql.starts_with("INSERT") {
                insert.clone()
            } else if sql.starts_with("COMMIT") {
                commit.clone()
            } else {
                Answer::Count(0)
            }
        })
        .await;
        let v: i64 = 5;
        let out = s
            .fenced(
                &guard(),
                &[("INSERT INTO resource (id, v) VALUES ($1, $2)", &[&"r", &v])],
            )
            .await;
        (out, log)
    }

    #[tokio::test]
    async fn fenced_transaction_outcomes() {
        use Answer::*;
        let (out, log) = fenced(Count(1), Count(1), Count(0)).await;
        assert_eq!(out, FencedOutcome::Applied);
        let ran = log.lock().unwrap().clone();
        assert!(
            ran[0] == "START TRANSACTION" && ran[1].starts_with("UPDATE locks SET writer = writer"),
            "{ran:?}"
        );
        assert!(
            ran[2].starts_with("INSERT") && ran[3].starts_with("COMMIT"),
            "{ran:?}"
        );

        // The lock row no longer names the session: nothing else runs.
        let (out, log) = fenced(Count(0), Count(1), Count(0)).await;
        assert_eq!(out, FencedOutcome::Rejected);
        assert!(!log.lock().unwrap().iter().any(|q| q.starts_with("INSERT")));

        // A takeover committed first (A6): the commit aborts, nothing applied.
        assert!(matches!(
            fenced(Count(1), Count(1), Error("40001")).await.0,
            FencedOutcome::Retry(_)
        ));
        // The caller's own statement failed (a unique violation).
        assert!(matches!(
            fenced(Count(1), Error("23505"), Count(0)).await.0,
            FencedOutcome::Retry(_)
        ));
        // The connection drops during COMMIT: it may have committed.
        assert!(matches!(
            fenced(Count(1), Count(1), Drop).await.0,
            FencedOutcome::Unknown(_)
        ));
        // Any other SQLSTATE answering COMMIT may come after the server
        // committed (40003 statement completion unknown, 08006 connection
        // failure, 57014 cancelled), so it is not a Retry.
        for code in ["40003", "08006", "57014", "XX000"] {
            let out = fenced(Count(1), Count(1), Error(code)).await.0;
            assert!(matches!(out, FencedOutcome::Unknown(_)), "{code}: {out:?}");
        }
        // The same codes before COMMIT: nothing applied, a retry is safe.
        for code in ["40003", "57014"] {
            let out = fenced(Count(1), Error(code), Count(0)).await.0;
            assert!(matches!(out, FencedOutcome::Retry(_)), "{code}: {out:?}");
        }
        // The lock table is gone.
        assert!(matches!(
            fenced(Error("42P01"), Count(1), Count(0)).await.0,
            FencedOutcome::Fatal(_)
        ));
    }
}
