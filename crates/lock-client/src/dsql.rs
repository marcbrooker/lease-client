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
use tokio::sync::oneshot;

/// Where the test-hooks pause (`cfg(distributed_lock_test_hooks)`) stops a fenced transaction: it signals
/// the first channel and waits on the second. Without that feature nothing
/// can construct one, so production fenced transactions never pause.
type Pause = (oneshot::Sender<()>, oneshot::Receiver<()>);
use tokio_postgres::error::SqlState;
use tokio_postgres::types::ToSql;
use tokio_postgres::Client;

use crate::codec::{self, Raw};
use crate::conn_slot::{Conn, ConnSlot};
use crate::store::{settle_cas, CasOutcome, FencedOutcome, Store, StoreError, StoredRecord};
use crate::FenceGuard;
use lock_core::WriteAnswer;

/// The limit on one connect, from fetching the credentials that sign the
/// login token to the end of authentication.
const CONNECT_TIMEOUT: Duration = Duration::from_secs(10);

/// The limit on the TCP connect to one of the endpoint's addresses.
/// tokio-postgres tries the addresses in turn, each with this limit, so it
/// must leave time inside `CONNECT_TIMEOUT` to reach the next one: an
/// endpoint has IPv4 and IPv6 addresses, and one may drop packets (issue
/// #32). An address that accepts and then stays silent still takes the
/// whole `CONNECT_TIMEOUT`.
const ADDRESS_TIMEOUT: Duration = Duration::from_secs(3);

/// A lock store on one DSQL table, connected as a custom database role.
pub struct DsqlStore {
    endpoint: String,
    region: String,
    sdk: SdkConfig,
    role: String,
    table: String,
    /// The one connection, and the IAM-and-TLS connect that replaces it.
    conn: ConnSlot<PgConn>,
    /// How long `fenced` waits for the connection before giving up.
    fenced_wait: Duration,
    /// How long `fenced`'s transaction may hold the connection.
    fenced_timeout: Duration,
    /// How long a `read` or `cas` may hold the connection.
    request_timeout: Duration,
}

/// One SQL statement for [`DsqlStore::fenced`], with its parameters, owned:
/// the transaction runs in its own task (see `fenced`).
///
/// ```ignore
/// let st = Statement::new("UPDATE acct SET v = $2 WHERE id = $1")
///     .bind("a".to_string())
///     .bind(90i64);
/// ```
pub struct Statement {
    sql: String,
    params: Vec<Box<dyn ToSql + Send + Sync>>,
}

impl Statement {
    pub fn new(sql: impl Into<String>) -> Self {
        Statement {
            sql: sql.into(),
            params: vec![],
        }
    }

    /// Adds the next parameter (`$1`, `$2`, ... in order).
    pub fn bind(mut self, v: impl ToSql + Send + Sync + 'static) -> Self {
        self.params.push(Box::new(v));
        self
    }
}

impl std::fmt::Debug for Statement {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Statement({:?}, {} params)", self.sql, self.params.len())
    }
}

/// A connection: the client and the task that drives its socket.
/// Dropping it aborts the task, which closes the socket. Dropping only the
/// `Client` would leave the socket open until the server answered what was
/// sent on it, so every request that timed out on a silent server left one
/// more connection open (issue #17).
pub(crate) struct PgConn {
    client: Client,
    task: AbortOnDrop,
    /// Set by `close`, which the socket task may not have seen yet.
    closed: bool,
}

/// Aborts the socket task when dropped, unless detached.
struct AbortOnDrop(Option<tokio::task::JoinHandle<()>>);

impl Drop for AbortOnDrop {
    fn drop(&mut self) {
        if let Some(t) = self.0.take() {
            t.abort();
        }
    }
}

impl PgConn {
    /// Wraps `client`, spawning `conn`, the future that drives its socket.
    pub(crate) fn spawn<F>(client: Client, conn: F) -> PgConn
    where
        F: std::future::Future<Output = Result<(), tokio_postgres::Error>> + Send + 'static,
    {
        let task = tokio::spawn(async move {
            // await-audit: task: drives this connection's socket for as long as it is open; it is its own task, aborted when its PgConn is dropped (issue #17).
            let _ = conn.await;
        });
        PgConn {
            client,
            task: AbortOnDrop(Some(task)),
            closed: false,
        }
    }

    /// Closes the connection: its socket task is stopped, so `is_closed`
    /// is true and the slot connects afresh for the next request.
    fn close(&mut self) {
        self.closed = true;
        if let Some(t) = self.task.0.take() {
            t.abort();
        }
    }

    /// The client alone, its socket task left running (for a connection
    /// that is not in the store's slot).
    fn detach(self) -> Client {
        let PgConn {
            client, mut task, ..
        } = self;
        task.0 = None;
        client
    }
}

impl std::ops::Deref for PgConn {
    type Target = Client;
    fn deref(&self) -> &Client {
        &self.client
    }
}

impl std::ops::DerefMut for PgConn {
    fn deref_mut(&mut self) -> &mut Client {
        &mut self.client
    }
}

impl Conn for PgConn {
    fn is_closed(&self) -> bool {
        self.closed || self.client.is_closed()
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
#[cfg(test)]
fn not_applied(expect: Option<u64>, cur: Option<StoredRecord>, why: String) -> CasOutcome {
    settle_cas(
        expect,
        WriteAnswer::NotApplied { certain: true },
        Some(Ok(cur)),
        &why,
    )
}

/// An IAM role or user ARN, safe to place in a SQL string literal.
fn valid_iam_arn(s: &str) -> bool {
    s.starts_with("arn:")
        && s.len() <= 2048
        && s.bytes()
            .all(|c| c.is_ascii_alphanumeric() || b":/_+=,.@-".contains(&c))
}

/// Opens a connection, within `CONNECT_TIMEOUT` from first to last: the
/// credentials fetch that signs the login token, the TCP connect, TLS,
/// startup and authentication. Each can stall: a credentials endpoint that
/// takes the request and never answers (issue #33), or a peer that accepts
/// the connection and then stays silent (issue #3). Unbounded, a stall
/// would hold the slot in `Connecting` and block every request on the
/// store. A timeout is `Transient`, so the slot empties and the reconnect
/// hold-off applies.
async fn connect(
    sdk: &SdkConfig,
    endpoint: &str,
    region: &str,
    login: Login<'_>,
) -> Result<PgConn, StoreError> {
    match tokio::time::timeout(
        CONNECT_TIMEOUT,
        connect_unbounded(sdk, endpoint, region, login),
    )
    .await
    {
        Ok(r) => r,
        Err(_) => Err(StoreError::Transient(format!(
            "connect did not finish within {CONNECT_TIMEOUT:?}"
        ))),
    }
}

async fn connect_unbounded(
    sdk: &SdkConfig,
    endpoint: &str,
    region: &str,
    login: Login<'_>,
) -> Result<PgConn, StoreError> {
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
        // The TCP connect to each address; `connect` bounds the whole.
        .connect_timeout(ADDRESS_TIMEOUT)
        // An idle peer that vanished is noticed in about 10 s, not after
        // minutes of TCP retransmission. (A request the caller times out
        // discards and closes the connection at once; see `with_conn`.)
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
    Ok(PgConn::spawn(client, conn))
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
                // A lock table without a column the client needs (issue #31).
                || *c == SqlState::UNDEFINED_COLUMN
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
/// applied, so nothing there is `Unknown` (issue #38); a failure of the
/// COMMIT itself may come after the server committed.
enum Fenced {
    BeforeCommit(tokio_postgres::Error),
    /// A caller's statement that cannot run as written: the wrong number of
    /// parameters, or a parameter of the wrong type. Found in the client,
    /// before the statement is sent, and the same on every retry.
    Malformed(String),
    AtCommit(tokio_postgres::Error),
}

/// A parameter whose Rust type does not match the statement's (`Fenced::Malformed`).
fn wrong_type(e: &tokio_postgres::Error) -> bool {
    std::error::Error::source(e).is_some_and(|s| {
        s.downcast_ref::<tokio_postgres::types::WrongType>()
            .is_some()
    })
}

/// The outcome of a fenced transaction that failed before COMMIT was sent.
/// It cannot have applied, so an error that `classify` calls `Unknown` (one
/// without a SQLSTATE: a dropped connection) is `Retry` here (issue #38).
/// `classify` stays as it is for `cas`, an autocommit write, where such an
/// error may come after the write applied.
fn before_commit_failure(e: &tokio_postgres::Error) -> FencedOutcome {
    match classify(e) {
        Failure::NotApplied(m) | Failure::Unknown(m) => FencedOutcome::Retry(m),
        Failure::Fatal(m) => FencedOutcome::Fatal(m),
    }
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
        let (endpoint, region) = (endpoint.into(), region.into());
        let (sdk_c, endpoint_c, region_c, role_c) =
            (sdk.clone(), endpoint.clone(), region.clone(), role.clone());
        Ok(DsqlStore {
            endpoint,
            region,
            sdk,
            role,
            table,
            conn: ConnSlot::new(
                Arc::new(move || {
                    let (sdk, endpoint, region, role) = (
                        sdk_c.clone(),
                        endpoint_c.clone(),
                        region_c.clone(),
                        role_c.clone(),
                    );
                    // Bounded by the connect timeout, not by any one
                    // request's `rpc_timeout`: the slot runs it in its own
                    // task, under `CONNECT_TIMEOUT` (as `connect` itself is).
                    Box::pin(
                        async move { connect(&sdk, &endpoint, &region, Login::Role(&role)).await },
                    )
                }),
                CONNECT_TIMEOUT,
            ),
            fenced_wait: Duration::from_secs(5),
            fenced_timeout: Duration::from_secs(5),
            request_timeout: Duration::from_secs(5),
        })
    }

    #[cfg(distributed_lock_test_hooks)]
    async fn connect_role(&self) -> Result<PgConn, StoreError> {
        connect(
            &self.sdk,
            &self.endpoint,
            &self.region,
            Login::Role(&self.role),
        )
        .await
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

    /// How long [`DsqlStore::fenced`] waits for the store's one connection
    /// when another request holds it, before returning
    /// [`FencedOutcome::Retry`] with nothing applied. The default is 5 s.
    /// Without a bound, a `fenced` call in the same task as an unpolled
    /// request that holds the connection would wait forever (futurelock).
    /// A reconnect, if one is needed once the connection is free, adds up to
    /// the 10 s connect limit; it ends in `Retry` too.
    pub fn with_fenced_wait(mut self, wait: Duration) -> Self {
        self.fenced_wait = wait;
        self
    }

    /// How long [`DsqlStore::fenced`]'s transaction may hold the store's
    /// one connection, from `START TRANSACTION` to the answer to `COMMIT`.
    /// The default is 5 s. A transaction that runs out of time is dropped
    /// and its connection discarded, so the server rolls it back unless
    /// `COMMIT` was already sent: the outcome is `Retry` before `COMMIT`,
    /// `Unknown` after. Without a bound, a server or path that went silent
    /// mid-transaction would hold the connection, and with it every
    /// heartbeat and read on the store, until TCP gave up (issue #8).
    pub fn with_fenced_timeout(mut self, limit: Duration) -> Self {
        self.fenced_timeout = limit;
        self
    }

    /// How long a `read` or `cas` may hold the store's one connection once
    /// it has it. The default is 5 s. The driver's `rpc_timeout` ends its
    /// own wait sooner, but the request runs in its own task (see
    /// `ConnSlot::with_conn`), and this bounds that task, so the connection
    /// is free again within it however the caller polls.
    pub fn with_request_timeout(mut self, limit: Duration) -> Self {
        self.request_timeout = limit;
        self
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
    /// Keep fenced transactions short: well under `rpc_timeout`, and so well
    /// under the heartbeat period. The store has one connection, so this
    /// transaction holds up the holder's heartbeats and reads while it runs,
    /// and a transaction that outlasts the lease loses the lock (its commit
    /// then aborts as `Retry`). Moving it to its own connection would not
    /// help: it writes the lock row and so does every heartbeat, so a long
    /// transaction would conflict with the next heartbeat and abort instead.
    ///
    /// The transaction runs in its own task, so `statements` are owned
    /// ([`Statement`]). A caller that polls `fenced` once and then keeps the
    /// future without polling it does not hold the connection: the task
    /// runs to its end, within `fenced_wait` and `fenced_timeout` (issue
    /// #19). Dropping the future aborts the task; nothing is committed
    /// unless `COMMIT` was already sent.
    pub async fn fenced(&self, guard: &FenceGuard, statements: Vec<Statement>) -> FencedOutcome {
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
        statements: Vec<Statement>,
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
        self.connect_role().await.map(PgConn::detach)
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
        statements: Vec<Statement>,
        pause: Option<Pause>,
    ) -> FencedOutcome {
        let table = self.table.clone();
        let guard = guard.clone();
        // Set just before `COMMIT` is sent: a transaction that runs out of
        // time before then cannot have committed.
        let committing = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let sent = committing.clone();
        let r = self
            .conn
            .with_conn(
                Some(self.fenced_wait),
                self.fenced_timeout,
                move |c: &mut PgConn| {
                    Box::pin(async move {
                        let tx = c.transaction().await?;
                        // A no-op update, so the lock row joins this
                        // transaction's write set (A6).
                        let lock_sql = format!(
                            "UPDATE {table} SET writer = writer \
                             WHERE key = $1 AND owner = $2 AND fence = $3 AND released = false"
                        );
                        let (owner, fence) = (guard.owner as i64, guard.fence as i64);
                        let params: [&(dyn ToSql + Sync); 3] = [&guard.key, &owner, &fence];
                        if tx.execute(&lock_sql, &params).await? != 1 {
                            // The lock check failed, whatever ROLLBACK
                            // answers: `Rejected` (issue #38). If ROLLBACK
                            // failed, the connection may still be inside
                            // this transaction; close it, so the slot
                            // connects afresh for the next request.
                            if tx.rollback().await.is_err() {
                                c.close();
                            }
                            return Ok::<_, Fenced>(false);
                        }
                        Self::pause(pause).await;
                        for st in &statements {
                            let prepared = tx.prepare(st.sql.as_str()).await?;
                            let want = prepared.params().len();
                            if want != st.params.len() {
                                return Err(Fenced::Malformed(format!(
                                    "the statement {:?} takes {want} parameters, \
                                     but {} were bound",
                                    st.sql,
                                    st.params.len()
                                )));
                            }
                            let params: Vec<&(dyn ToSql + Sync)> = st
                                .params
                                .iter()
                                .map(|p| &**p as &(dyn ToSql + Sync))
                                .collect();
                            tx.execute(&prepared, &params).await.map_err(|e| {
                                if wrong_type(&e) {
                                    Fenced::Malformed(format!("{:?}: {}", st.sql, describe(&e)))
                                } else {
                                    Fenced::BeforeCommit(e)
                                }
                            })?;
                        }
                        sent.store(true, std::sync::atomic::Ordering::SeqCst);
                        tx.commit().await.map_err(Fenced::AtCommit)?;
                        Ok(true)
                    })
                },
            )
            .await;
        let limit = self.fenced_timeout;
        match r {
            Err(StoreError::Fatal(m)) => FencedOutcome::Fatal(m),
            Err(StoreError::Transient(m)) => FencedOutcome::Retry(m),
            Ok(None) if committing.load(std::sync::atomic::Ordering::SeqCst) => {
                FencedOutcome::Unknown(format!(
                    "no answer to COMMIT within the fenced timeout {limit:?}"
                ))
            }
            Ok(None) => FencedOutcome::Retry(format!(
                "the transaction did not finish within the fenced timeout {limit:?}; \
                 it was not committed"
            )),
            Ok(Some(Ok(true))) => FencedOutcome::Applied,
            Ok(Some(Ok(false))) => FencedOutcome::Rejected,
            Ok(Some(Err(Fenced::BeforeCommit(e)))) => before_commit_failure(&e),
            Ok(Some(Err(Fenced::Malformed(m)))) => FencedOutcome::Fatal(m),
            Ok(Some(Err(Fenced::AtCommit(e)))) => commit_failure(&e),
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
            // await-audit: setup: DsqlAdmin is one-time setup the application runs, not a request the lock client makes.
            client: connect(sdk, endpoint, region, Login::Admin).await?.detach(),
        })
    }

    /// Runs `sql` (one or more statements, no parameters). DSQL runs each
    /// DDL statement in its own transaction and does not mix DDL with DML,
    /// so pass one DDL statement per call. Use it to create and grant the
    /// tables that fenced writes touch.
    pub async fn batch_execute(&self, sql: &str) -> Result<(), StoreError> {
        self.client
            .batch_execute(sql)
            // await-audit: setup: DsqlAdmin is one-time setup the application runs, not a request the lock client makes.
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
        // await-audit: setup: DsqlAdmin is one-time setup the application runs, not a request the lock client makes.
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
            // await-audit: setup: DsqlAdmin is one-time setup the application runs, not a request the lock client makes.
            .await
            .map_err(fatal)?
            .is_empty();
        if !exists {
            self.batch_execute(&format!("CREATE ROLE {role} WITH LOGIN"))
                // await-audit: setup: DsqlAdmin is one-time setup the application runs, not a request the lock client makes.
                .await?;
        }
        let mapped = !self
            .client
            .query(
                "SELECT 1 FROM sys.iam_pg_role_mappings WHERE pg_role_name = $1 AND arn = $2",
                &[&role, &iam_arn],
            )
            // await-audit: setup: DsqlAdmin is one-time setup the application runs, not a request the lock client makes.
            .await
            .map_err(fatal)?
            .is_empty();
        if !mapped {
            self.batch_execute(&format!("AWS IAM GRANT {role} TO '{iam_arn}'"))
                // await-audit: setup: DsqlAdmin is one-time setup the application runs, not a request the lock client makes.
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
        // await-audit: setup: DsqlAdmin is one-time setup the application runs, not a request the lock client makes.
        .await
    }
}

impl Store for DsqlStore {
    async fn read(&self, key: &str) -> Result<Option<StoredRecord>, StoreError> {
        let (table, key) = (self.table.clone(), key.to_string());
        let limit = self.request_timeout;
        let r = self
            .conn
            .with_conn(None, limit, move |c: &mut PgConn| {
                Box::pin(async move { Self::read_on(c, &table, &key).await })
            })
            .await?;
        r.unwrap_or_else(|| {
            Err(StoreError::Transient(format!(
                "no answer within the request timeout {limit:?}"
            )))
        })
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
        let key = key.to_string();
        let limit = self.request_timeout;
        let res = self
            .conn
            .with_conn(None, limit, move |c: &mut PgConn| Box::pin(async move {
                let key = key.as_str();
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
                // `certain`: the write certainly did not apply (no row
                // matched, or an OCC abort). Any other server error on an
                // autocommit statement can come after the commit (40003
                // completion unknown, an internal error), so only the
                // re-read can tell, and without it the outcome is Unknown.
                let (write, why) = match applied {
                    Ok(1) => (WriteAnswer::Applied, String::new()),
                    Ok(_) => (
                        WriteAnswer::NotApplied { certain: true },
                        "the condition failed".to_string(),
                    ),
                    Err(e) => match classify(&e) {
                        Failure::NotApplied(m) => (
                            WriteAnswer::NotApplied {
                                certain: e.code() == Some(&SqlState::T_R_SERIALIZATION_FAILURE),
                            },
                            m,
                        ),
                        Failure::Unknown(m) => (WriteAnswer::Unknown, m),
                        Failure::Fatal(m) => (WriteAnswer::Fatal, m),
                    },
                };
                // Read the record back only after a write that did not
                // apply. Our own write, if it landed anyway, fails the
                // condition, and the Conflict carries it (spec 1.4).
                let read = match write {
                    WriteAnswer::NotApplied { .. } => Some(Self::read_on(c, &table, key).await),
                    _ => None,
                };
                settle_cas(expect, write, read, &why)
            }))
            .await;
        match res {
            Ok(Some(o)) => o,
            // Sent, and no answer in time: it may have been applied.
            Ok(None) => {
                CasOutcome::Unknown(format!("no answer within the request timeout {limit:?}"))
            }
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
        let client = PgConn::spawn(client, conn);
        store.conn.install(client).await;

        // The driver bounds every request with rpc_timeout.
        let first = tokio::time::timeout(Duration::from_millis(300), store.read("k")).await;
        assert!(first.is_err(), "the silent server should not answer");
        assert!(
            store.conn.is_empty().await,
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
        let client = PgConn::spawn(client, conn);
        store.conn.install(client).await;

        let guard = FenceGuard {
            key: "k".into(),
            owner: 1,
            fence: 1,
        };
        let stuck = tokio::time::timeout(Duration::from_secs(5), async {
            let first = store.fenced(&guard, vec![]);
            let mut first = std::pin::pin!(first);
            // One poll: `first` now holds the connection mutex.
            std::future::poll_fn(|cx| {
                let _ = std::future::Future::poll(first.as_mut(), cx);
                std::task::Poll::Ready(())
            })
            .await;
            // `first` stays alive and unpolled while we wait for the mutex.
            store.fenced(&guard, vec![]).await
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

/// The store-adapter contract, over every answer to each statement.
#[cfg(test)]
#[path = "dsql_contract.rs"]
mod contract;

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
        let client = PgConn::spawn(client, conn);
        s.conn.install(client).await;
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
        // 42703: a lock table without a column the client needs (issue #31).
        for code in ["42P01", "42501", "42703"] {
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
            let client = PgConn::spawn(client, conn);
            Ok(client)
        };
        s.conn.set_connector(Arc::new(move || Box::pin(connect())));
        s.conn.install(connect().await.unwrap()).await;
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
                            _ => drop(s.fenced(&guard, vec![]).await),
                        }
                    };
                    advance(std::pin::pin!(fut), k).await.is_some()
                };
                if done {
                    completed = true;
                    break;
                }
                let ctx = format!("{op} dropped at await {k}");
                assert!(s.conn.is_free(), "{ctx}: the connection mutex is held");
                let read = tokio::time::timeout(Duration::from_secs(5), s.read("k"))
                    .await
                    .unwrap_or_else(|_| panic!("{ctx}: the next read hung"));
                assert!(matches!(read, Ok(Some(_))), "{ctx}: next read {read:?}");
                let next = tokio::time::timeout(Duration::from_secs(5), s.fenced(&guard, vec![]))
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
        s.conn.set_connector(Arc::new(move || {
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
                let client = PgConn::spawn(client, conn);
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
        s.conn.set_connector(Arc::new(move || {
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
        // that: connects at the earliest at 0, 50, 150, 350, 750, 1550,
        // 3150, 5650 and 8150 ms, so at most 9 in 10 s.
        let made = connects.load(Ordering::SeqCst);
        assert!((3..=9).contains(&made), "{made} connects in 10 s");
    }

    #[test]
    fn the_reconnect_delay_doubles_and_a_success_resets_it() {
        let now = tokio::time::Instant::now();
        let e = StoreError::Transient("57P03 cannot connect now".into());
        use crate::conn_slot::Reconnect;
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
                vec![
                    Statement::new("INSERT INTO resource (id, v) VALUES ($1, $2)")
                        .bind("r")
                        .bind(v),
                ],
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

    /// Issue #8. A server that stops answering in the middle of a fenced transaction,
    /// with the connection left open, does not keep the store's connection:
    /// `fenced` returns, and the next request on the store is answered.
    #[tokio::test]
    async fn a_fenced_call_the_server_stops_answering_gives_the_connection_back() {
        use std::sync::atomic::{AtomicBool, Ordering::SeqCst};
        use tokio::io::{AsyncReadExt, AsyncWriteExt};
        const APP: &str = "UPDATE resource SET v = v + 1";
        // The scripted server, which notes when it runs the application's
        // statement.
        let silent = Arc::new(AtomicBool::new(false));
        let ran_app = silent.clone();
        let (port, log) = start(Arc::new(move |sql: &str, describe: bool| {
            if sql == APP && !describe {
                ran_app.store(true, SeqCst);
            }
            if sql.starts_with("SELECT") {
                Answer::Rows(vec![])
            } else {
                Answer::Count(1)
            }
        }))
        .await;
        // In front of it, a relay for one connection. It passes bytes both
        // ways until the server has run that statement. From then on it
        // passes nothing from the server and keeps both sockets open.
        let front = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let relay = front.local_addr().unwrap().port();
        tokio::spawn(async move {
            let (mut a, _) = front.accept().await.unwrap();
            let mut b = tokio::net::TcpStream::connect(("127.0.0.1", port))
                .await
                .unwrap();
            let (mut from_store, mut to_store) = a.split();
            let (mut from_server, mut to_server) = b.split();
            let up = tokio::io::copy(&mut from_store, &mut to_server);
            let down = async {
                let mut buf = [0u8; 4096];
                loop {
                    let n = from_server.read(&mut buf).await.unwrap();
                    if silent.load(SeqCst) {
                        std::future::pending::<()>().await;
                    }
                    to_store.write_all(&buf[..n]).await.unwrap();
                }
            };
            let _ = tokio::join!(up, down);
        });
        let sdk = SdkConfig::builder()
            .behavior_version(aws_config::BehaviorVersion::latest())
            .build();
        let mut s = DsqlStore::new(sdk, "127.0.0.1", "us-east-1", "lock_client", "locks").unwrap();
        let connect = move |port: u16| async move {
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
            let client = PgConn::spawn(client, conn);
            Ok(client)
        };
        // The store's connection goes through the relay. A reconnect would
        // go straight to the server, which answers.
        s.conn
            .set_connector(Arc::new(move || Box::pin(connect(port))));
        s.conn.install(connect(relay).await.unwrap()).await;
        let s = Arc::new(s);
        let guard = FenceGuard {
            key: "k".into(),
            owner: ME,
            fence: 3,
        };
        let st = s.clone();
        let fenced =
            tokio::spawn(async move { st.fenced(&guard, vec![Statement::new(APP)]).await });
        tokio::time::sleep(Duration::from_secs(7)).await;
        // A request on the store, given the default `rpc_timeout`.
        let read = tokio::time::timeout(Duration::from_secs(2), s.read("k")).await;
        assert!(
            fenced.is_finished() && matches!(read, Ok(Ok(None))),
            "7 s after the server went silent (fenced timeout 5 s): fenced returned = {}, read = {read:?}, \
             the server ran {:?}",
            fenced.is_finished(),
            log.lock().unwrap()
        );
    }

    // Black-hole tests: for every store call, a server that takes the
    // statement and never answers, keeping the connection open. Every call
    // must return within its bound, and the store must work again once the
    // server answers. Connects that stall are `tests/dsql_connect_stall.rs`.

    /// A lock table that is free, takes every write, and hangs every
    /// statement for which `dark` says so. Reconnects reach the same server.
    async fn black_hole(
        dark: impl Fn(&str) -> bool + Send + Sync + 'static,
    ) -> (DsqlStore, Arc<std::sync::atomic::AtomicBool>) {
        use std::sync::atomic::{AtomicBool, Ordering::SeqCst};
        let on = Arc::new(AtomicBool::new(false));
        let o = on.clone();
        let (port, _) = start(Arc::new(move |sql: &str, describe: bool| {
            if !describe && o.load(SeqCst) && dark(sql) {
                Answer::Hang
            } else if sql.starts_with("SELECT") {
                Answer::Rows(vec![])
            } else {
                Answer::Count(1)
            }
        }))
        .await;
        let sdk = SdkConfig::builder()
            .behavior_version(aws_config::BehaviorVersion::latest())
            .build();
        let mut s = DsqlStore::new(sdk, "127.0.0.1", "us-east-1", "lock_client", "locks").unwrap();
        s.conn.set_connector(Arc::new(move || {
            Box::pin(async move {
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
                let client = PgConn::spawn(client, conn);
                Ok(client)
            })
        }));
        (s, on)
    }

    fn black_hole_cfg() -> crate::Config {
        crate::Config {
            lease: Duration::from_secs(4),
            max_clock_rate_error_ppm: 1_000,
            max_pause: Duration::from_millis(200),
            heartbeat_period: Duration::from_secs(1),
            rpc_timeout: Duration::from_millis(500),
            retry_backoff: Duration::from_millis(50),
        }
    }

    /// Runs `f`, and fails unless it returns within `bound`.
    async fn within<T>(what: &str, bound: Duration, f: impl std::future::Future<Output = T>) -> T {
        let start = tokio::time::Instant::now();
        match tokio::time::timeout(bound, f).await {
            Ok(v) => v,
            Err(_) => panic!(
                "{what} into a black hole had not returned after {:?}",
                start.elapsed()
            ),
        }
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn black_hole_read_and_acquire_return_and_the_store_recovers() {
        use std::sync::atomic::Ordering::SeqCst;
        let (s, dark) = black_hole(|_| true).await;
        let client = crate::LockClient::with_owner(s, black_hole_cfg(), ME).unwrap();
        dark.store(true, SeqCst);
        let r = within("read", Duration::from_secs(2), client.read("k")).await;
        assert!(r.is_err(), "read: {r:?}");
        let wait = Duration::from_secs(1);
        let r = within("acquire", Duration::from_secs(3), client.acquire("k", wait)).await;
        assert!(matches!(r, Ok(None) | Err(_)), "acquire: {r:?}");
        dark.store(false, SeqCst);
        let wait = Duration::from_secs(8);
        let l = within(
            "acquire after",
            Duration::from_secs(10),
            client.acquire("k", wait),
        )
        .await;
        assert!(matches!(l, Ok(Some(_))), "the store did not recover: {l:?}");
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn black_hole_heartbeats_end_the_lease_and_release_returns() {
        use std::sync::atomic::Ordering::SeqCst;
        let (s, dark) = black_hole(|_| true).await;
        let client = crate::LockClient::with_owner(s, black_hole_cfg(), ME).unwrap();
        let wait = Duration::from_secs(1);
        let mut lease = client.acquire("k", wait).await.unwrap().unwrap();
        dark.store(true, SeqCst);
        let st = within("heartbeats", Duration::from_secs(8), lease.wait_lost()).await;
        assert_ne!(st, crate::LeaseStatus::Held);
        assert!(!lease.is_valid() && lease.guard().is_none(), "{st:?}");
        let _ = within("release", Duration::from_secs(2), lease.release()).await;
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn black_hole_release_returns() {
        use std::sync::atomic::Ordering::SeqCst;
        let (s, dark) = black_hole(|_| true).await;
        let client = crate::LockClient::with_owner(s, black_hole_cfg(), ME).unwrap();
        let wait = Duration::from_secs(1);
        let lease = client.acquire("k", wait).await.unwrap().unwrap();
        dark.store(true, SeqCst);
        // Best-effort: times out at rpc_timeout and returns.
        let _ = within("release", Duration::from_secs(2), lease.release()).await;
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn black_hole_fenced_before_commit_is_retry_and_at_commit_unknown() {
        use std::sync::atomic::Ordering::SeqCst;
        let guard = FenceGuard {
            key: "k".into(),
            owner: ME,
            fence: 3,
        };
        // Silent from the start of the transaction: nothing can commit.
        let (s, dark) = black_hole(|_| true).await;
        dark.store(true, SeqCst);
        let out = within("fenced", Duration::from_secs(7), s.fenced(&guard, vec![])).await;
        assert!(
            matches!(out, FencedOutcome::Retry(_)),
            "silent before COMMIT: {out:?}"
        );
        // Silent only at COMMIT: it may have committed.
        let (s, dark) = black_hole(|sql| sql.starts_with("COMMIT")).await;
        dark.store(true, SeqCst);
        let out = within("fenced", Duration::from_secs(7), s.fenced(&guard, vec![])).await;
        assert!(
            matches!(out, FencedOutcome::Unknown(_)),
            "silent at COMMIT: {out:?}"
        );
        // The connection was discarded: the next call works.
        dark.store(false, SeqCst);
        let out = within(
            "fenced after",
            Duration::from_secs(7),
            s.fenced(&guard, vec![]),
        )
        .await;
        assert_eq!(out, FencedOutcome::Applied);
    }

    /// Issue #17. A connection the store discards is closed: after `fenced`
    /// calls that ran out of time on a server that stopped answering, and
    /// after the store is dropped, the server has no connection from this
    /// store. (Reproducer from the issue.)
    #[tokio::test]
    async fn a_discarded_connection_is_closed() {
        use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
        use tokio::net::{TcpListener, TcpStream};
        // The scripted server opens the transaction and never answers the
        // lock-row update.
        let (port, _) = start(Arc::new(by_kind(Answer::Hang, Answer::Rows(vec![])))).await;
        // In front of it, a relay that counts the connections the store has
        // open: one more at each accept, one fewer when either side closes.
        let front = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let relay = front.local_addr().unwrap().port();
        let open = Arc::new(AtomicUsize::new(0));
        let n = open.clone();
        tokio::spawn(async move {
            while let Ok((mut a, _)) = front.accept().await {
                let n = n.clone();
                n.fetch_add(1, SeqCst);
                tokio::spawn(async move {
                    let mut b = TcpStream::connect(("127.0.0.1", port)).await.unwrap();
                    let ((mut from_a, mut to_a), (mut from_b, mut to_b)) = (a.split(), b.split());
                    tokio::select! {
                        _ = tokio::io::copy(&mut from_a, &mut to_b) => {}
                        _ = tokio::io::copy(&mut from_b, &mut to_a) => {}
                    }
                    n.fetch_sub(1, SeqCst);
                });
            }
        });
        let sdk = SdkConfig::builder()
            .behavior_version(aws_config::BehaviorVersion::latest())
            .build();
        let mut s = DsqlStore::new(sdk, "127.0.0.1", "us-east-1", "lock_client", "locks").unwrap();
        s.conn.set_connector(Arc::new(move || {
            Box::pin(async move {
                let to = format!("host=127.0.0.1 port={relay} user=lock_client sslmode=disable");
                let (client, conn) = tokio_postgres::connect(&to, tokio_postgres::NoTls)
                    .await
                    .map_err(|e| StoreError::Transient(e.to_string()))?;
                Ok(PgConn::spawn(client, conn))
            })
        }));
        // The default limits: each call returns at the 5 s fenced timeout.
        let mut open_after = vec![];
        for _ in 0..2 {
            let out = s.fenced(&guard(), vec![]).await;
            assert!(matches!(out, FencedOutcome::Retry(_)), "{out:?}");
            tokio::time::sleep(Duration::from_millis(200)).await;
            open_after.push(open.load(SeqCst));
        }
        drop(s);
        tokio::time::sleep(Duration::from_millis(200)).await;
        open_after.push(open.load(SeqCst));
        assert_eq!(
            open_after,
            [0, 0, 0],
            "connections open after fenced call 1, after call 2, after the store was dropped"
        );
    }

    /// Issue #33. A credentials provider that never answers: the login
    /// token cannot be signed, and the connect gives up at its limit
    /// instead of holding the store's connection slot for ever.
    #[tokio::test]
    async fn a_connect_whose_credentials_stall_is_given_up() {
        #[derive(Debug)]
        struct Stalled;
        impl aws_credential_types::provider::ProvideCredentials for Stalled {
            fn provide_credentials<'a>(
                &'a self,
            ) -> aws_credential_types::provider::future::ProvideCredentials<'a>
            where
                Self: 'a,
            {
                aws_credential_types::provider::future::ProvideCredentials::new(
                    std::future::pending(),
                )
            }
        }
        let sdk = SdkConfig::builder()
            .behavior_version(aws_config::BehaviorVersion::latest())
            .credentials_provider(
                aws_credential_types::provider::SharedCredentialsProvider::new(Stalled),
            )
            .build();
        let s = DsqlStore::new(sdk, "127.0.0.1", "us-east-1", "lock_client", "locks")
            .unwrap()
            .with_fenced_wait(Duration::from_secs(1));
        let start = tokio::time::Instant::now();
        let out = tokio::time::timeout(Duration::from_secs(15), s.fenced(&guard(), vec![])).await;
        assert!(
            matches!(out, Ok(FencedOutcome::Retry(_))),
            "{out:?} after {:?}",
            start.elapsed()
        );
        // The slot is free again: the next call does not wait behind it.
        let out = tokio::time::timeout(Duration::from_secs(15), s.read("k")).await;
        assert!(matches!(out, Ok(Err(_))), "{out:?}");
    }

    /// Issue #12. An `acquire` polled once and then kept without polling
    /// does not hold the store's connection, so the client's lease on
    /// another key is still renewed. (Reproducer from the issue.)
    #[tokio::test]
    async fn an_unpolled_acquire_does_not_cost_another_keys_lease() {
        use std::future::Future;
        use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
        let ms = Duration::from_millis;
        // Writes succeed. The first read finds "b" free; later reads find
        // "a" held by client 2.
        let reads = Arc::new(AtomicUsize::new(0));
        let (s, _) = store(move |sql: &str, describe: bool| {
            if !sql.starts_with("SELECT") {
                return Answer::Count(1);
            }
            if describe {
                reads.fetch_add(1, SeqCst);
            }
            match reads.load(SeqCst) {
                1 => Answer::Rows(vec![]),
                _ => row(stored(2, 1, 1, false)),
            }
        })
        .await;
        let cfg = crate::Config {
            lease: ms(3000),
            max_clock_rate_error_ppm: 0,
            max_pause: ms(0),
            heartbeat_period: ms(500),
            rpc_timeout: ms(500),
            retry_backoff: ms(1),
        };
        let client = crate::LockClient::with_owner(s, cfg, ME).unwrap();
        let lease = client
            .acquire("b", ms(1000))
            .await
            .unwrap()
            .expect("b is free");
        let mut a = Box::pin(client.acquire("a", ms(1000)));
        std::future::poll_fn(|cx| {
            let _ = a.as_mut().poll(cx); // poll once, then keep it alive
            std::task::Poll::Ready(())
        })
        .await;
        tokio::time::sleep(ms(5000)).await;
        assert!(
            lease.is_valid(),
            "the lease on b expired: {:?}",
            lease.status()
        );
        drop(a);
    }

    /// Issue #19. A `fenced` call that queued for the connection and was
    /// then kept without polling does not hold it once it is handed over:
    /// its own task runs, within its limits, and the client's lease on
    /// another key is still renewed. (Reproducer from the issue.)
    #[tokio::test]
    async fn a_queued_fenced_left_unpolled_does_not_cost_another_keys_lease() {
        use std::future::Future;
        let ms = Duration::from_millis;
        let (s, _) = store(by_kind(Answer::Count(1), Answer::Rows(vec![]))).await;
        let s = s.with_fenced_wait(ms(500)).with_fenced_timeout(ms(500));
        let client = crate::LockClient::with_owner(s, black_hole_cfg(), ME).unwrap();
        let lease = client.acquire("b", ms(1000)).await.unwrap().unwrap();
        // A read takes the connection; `fenced` is polled once while the
        // read has it, so it queues, and is then kept alive, not polled.
        let (s, g) = (client.store(), guard());
        let mut read = Box::pin(s.read("x"));
        let mut fenced = Box::pin(s.fenced(&g, vec![]));
        std::future::poll_fn(|cx| {
            let _ = read.as_mut().poll(cx);
            let _ = fenced.as_mut().poll(cx);
            std::task::Poll::Ready(())
        })
        .await;
        assert_eq!(read.await, Ok(None));
        tokio::time::sleep(ms(6000)).await;
        assert_eq!(
            lease.status(),
            crate::LeaseStatus::Held,
            "lease on b (4 s) after 6 s"
        );
        drop(fenced);
    }

    // The stall sweep: for each store call, the server goes silent after
    // its k-th message, for every k from the startup message to the call's
    // last one, with the socket left open. Every call must return within its
    // limits, and the store must answer the same call afterwards. This is
    // the systematic form of the black-hole tests above, which stall one
    // step each.

    /// A store whose connections reach the stalling server, with short
    /// limits so a sweep runs in seconds.
    async fn stalling_store(
        script: impl Fn(&str, bool) -> Answer + Send + Sync + 'static,
    ) -> (DsqlStore, fake_pg::Stall, fake_pg::Stall, fake_pg::Open) {
        let (port, _, (stall, read), open) = fake_pg::start_with_stall(Arc::new(script)).await;
        let sdk = SdkConfig::builder()
            .behavior_version(aws_config::BehaviorVersion::latest())
            .build();
        let mut s = DsqlStore::new(sdk, "127.0.0.1", "us-east-1", "lock_client", "locks")
            .unwrap()
            .with_fenced_wait(Duration::from_millis(300))
            .with_fenced_timeout(Duration::from_millis(500))
            .with_request_timeout(Duration::from_millis(500));
        s.conn.set_connect_limit(Duration::from_millis(500));
        s.conn.set_connector(Arc::new(move || {
            Box::pin(async move {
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
                Ok(PgConn::spawn(client, conn))
            })
        }));
        (s, stall, read, open)
    }

    /// Fails unless the store, once dropped, leaves no connection open at
    /// the server and no task of its own running (issue #17's class).
    async fn assert_nothing_left(s: DsqlStore, open: &fake_pg::Open, tasks: usize, ctx: &str) {
        use std::sync::atomic::Ordering::SeqCst;
        drop(s);
        let metrics = tokio::runtime::Handle::current().metrics();
        for _ in 0..50 {
            if open.load(SeqCst) == 0 && metrics.num_alive_tasks() <= tasks {
                return;
            }
            tokio::time::sleep(Duration::from_millis(20)).await;
        }
        panic!(
            "{ctx}: after the store was dropped, {} connections open at the server, {} tasks \
             alive (before: {tasks})",
            open.load(SeqCst),
            metrics.num_alive_tasks()
        );
    }

    #[derive(Clone, Copy, Debug)]
    enum Call {
        Read,
        Insert,
        Update,
        Fenced,
    }

    async fn call(s: &DsqlStore, c: Call) -> String {
        let g = FenceGuard {
            key: "k".into(),
            owner: ME,
            fence: 3,
        };
        match c {
            Call::Read => format!("{:?}", s.read("k").await),
            Call::Insert => format!("{:?}", s.cas("k", None, stored(ME, 1, 1, false)).await),
            Call::Update => format!("{:?}", s.cas("k", Some(7), stored(ME, 3, 8, false)).await),
            Call::Fenced => format!(
                "{:?}",
                s.fenced(
                    &g,
                    vec![Statement::new("UPDATE resource SET v = $1").bind(1i64)]
                )
                .await
            ),
        }
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn every_call_returns_when_the_server_stalls_at_any_message() {
        use std::sync::atomic::Ordering::SeqCst;
        // Every write applies, and the record read back is absent.
        let script = |sql: &str, _: bool| {
            if sql.starts_with("SELECT") {
                Answer::Rows(vec![])
            } else {
                Answer::Count(1)
            }
        };
        let mut swept = 0;
        for c in [Call::Read, Call::Insert, Call::Update, Call::Fenced] {
            // How many messages the call takes on a fresh connection.
            let (s, _, read, open) = stalling_store(script).await;
            let tasks = tokio::runtime::Handle::current()
                .metrics()
                .num_alive_tasks();
            let ok = call(&s, c).await;
            let messages = read.load(SeqCst);
            assert_nothing_left(s, &open, tasks, &format!("{c:?}")).await;
            assert!(messages > 1, "{c:?}: {messages} messages");
            for k in 0..messages {
                let (s, stall, _, open) = stalling_store(script).await;
                let tasks = tokio::runtime::Handle::current()
                    .metrics()
                    .num_alive_tasks();
                stall.store(k, SeqCst);
                let start = tokio::time::Instant::now();
                // The limits: 300 ms for the slot, 500 ms to connect, 500 ms
                // for the request; 3 s is plenty.
                let out = tokio::time::timeout(Duration::from_secs(3), call(&s, c)).await;
                assert!(
                    out.is_ok(),
                    "{c:?} with the server silent after message {k}: still waiting after {:?}",
                    start.elapsed()
                );
                // The server answers again; the store recovers (after the
                // hold-off of a failed connect, at most 5 s).
                let mut again = String::new();
                for _ in 0..30 {
                    again = call(&s, c).await;
                    if again == ok {
                        break;
                    }
                    tokio::time::sleep(Duration::from_millis(200)).await;
                }
                assert_eq!(
                    again, ok,
                    "{c:?} after a stall at message {k}: the store did not recover"
                );
                assert_nothing_left(s, &open, tasks, &format!("{c:?}, stall at message {k}")).await;
                swept += 1;
            }
        }
        assert!(swept > 20, "only {swept} stall points");
    }

    // The starvation sweep: every public future that uses the store,
    // polled k times and then kept without being polled, for k up to the
    // number of polls it needs. The client's lease on another key must stay
    // `Held` and valid for two leases meanwhile: no future the caller keeps
    // and does not poll may hold up the heartbeats (issues #12, #19). Each
    // case has its own server, store and client, and they run at once.

    #[derive(Clone, Copy, Debug)]
    enum Kept {
        Acquire,
        ClientRead,
        StoreRead,
        StoreCas,
        Fenced,
        Release,
    }

    fn starve_cfg() -> crate::Config {
        crate::Config {
            lease: Duration::from_millis(1_500),
            max_clock_rate_error_ppm: 1_000,
            max_pause: Duration::from_millis(50),
            heartbeat_period: Duration::from_millis(300),
            rpc_timeout: Duration::from_millis(200),
            retry_backoff: Duration::from_millis(10),
        }
    }

    /// Polls `f` `k` times, 10 ms apart, then keeps it unpolled for two
    /// leases while checking `held`. True if `f` was still pending (the case
    /// tested something).
    async fn keep_unpolled<F: std::future::Future>(
        f: F,
        k: usize,
        held: impl Fn() -> Option<String>,
        ctx: &str,
    ) -> bool {
        let mut f = std::pin::pin!(f);
        let mut pending = true;
        for _ in 0..k {
            pending =
                std::future::poll_fn(|cx| std::task::Poll::Ready(f.as_mut().poll(cx).is_pending()))
                    .await;
            if !pending {
                break;
            }
            tokio::time::sleep(Duration::from_millis(10)).await;
        }
        for _ in 0..30 {
            tokio::time::sleep(Duration::from_millis(100)).await;
            if let Some(state) = held() {
                panic!(
                    "{ctx}: the lease on another key was lost while the future was kept: {state}"
                );
            }
        }
        pending
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 4)]
    async fn no_kept_future_starves_the_clients_other_lease() {
        let mut set = tokio::task::JoinSet::new();
        let slots = Arc::new(tokio::sync::Semaphore::new(6));
        for kept in [
            Kept::Acquire,
            Kept::ClientRead,
            Kept::StoreRead,
            Kept::StoreCas,
            Kept::Fenced,
            Kept::Release,
        ] {
            for k in 1..=6 {
                let slots = slots.clone();
                set.spawn(async move {
                    // Six cases at a time, so load does not time requests out.
                    let _slot = slots.acquire_owned().await.unwrap();
                    // Reads find the keys free until the client holds "b"
                    // (and, for `Release`, "d"); from then on they find a
                    // held record, so a kept `acquire` waits.
                    let taken = Arc::new(std::sync::atomic::AtomicBool::new(false));
                    let t = taken.clone();
                    let (s, _, _, _) = stalling_store(move |sql: &str, _| {
                        if !sql.starts_with("SELECT") {
                            Answer::Count(1)
                        } else if t.load(std::sync::atomic::Ordering::SeqCst) {
                            // Named for this client, by a write it does not
                            // track: a kept `acquire` waits it out, and a
                            // heartbeat's resolving read (under load one can
                            // time out) keeps the lock (P5), as it should.
                            let mut r = stored(ME, 1, 1_000, false);
                            r.lease_ms = 1_500;
                            row(r)
                        } else {
                            Answer::Rows(vec![])
                        }
                    })
                    .await;
                    let client = crate::LockClient::with_owner(s, starve_cfg(), ME).unwrap();
                    let b = client
                        .acquire("b", Duration::from_secs(3))
                        .await
                        .unwrap()
                        .unwrap();
                    let d = match kept {
                        Kept::Release => Some(
                            client
                                .acquire("d", Duration::from_secs(3))
                                .await
                                .unwrap()
                                .unwrap(),
                        ),
                        _ => None,
                    };
                    taken.store(true, std::sync::atomic::Ordering::SeqCst);
                    let held = || {
                        (b.status() != crate::LeaseStatus::Held || !b.is_valid())
                            .then(|| format!("{:?}, valid {}", b.status(), b.is_valid()))
                    };
                    let ctx = format!("{kept:?} kept after {k} polls");
                    let g = FenceGuard {
                        key: "c".into(),
                        owner: ME,
                        fence: 1,
                    };
                    match kept {
                        Kept::Acquire => {
                            keep_unpolled(
                                client.acquire("a", Duration::from_secs(5)),
                                k,
                                held,
                                &ctx,
                            )
                            .await
                        }
                        Kept::ClientRead => keep_unpolled(client.read("a"), k, held, &ctx).await,
                        Kept::StoreRead => {
                            keep_unpolled(client.store().read("a"), k, held, &ctx).await
                        }
                        Kept::StoreCas => {
                            keep_unpolled(
                                client.store().cas("a", None, stored(ME, 1, 1, false)),
                                k,
                                held,
                                &ctx,
                            )
                            .await
                        }
                        Kept::Fenced => {
                            keep_unpolled(client.store().fenced(&g, vec![]), k, held, &ctx).await
                        }
                        Kept::Release => keep_unpolled(d.unwrap().release(), k, held, &ctx).await,
                    }
                });
            }
        }
        let mut pending = 0;
        while let Some(r) = set.join_next().await {
            pending += usize::from(r.unwrap());
        }
        // Non-vacuity: most cases kept a future that was still pending.
        assert!(
            pending >= 18,
            "only {pending} of 36 kept futures were still pending"
        );
    }
}

/// Issue #38: the outcome `fenced` reports when it fails before COMMIT.
#[cfg(test)]
#[path = "dsql_fenced_labels.rs"]
mod fenced_labels;
