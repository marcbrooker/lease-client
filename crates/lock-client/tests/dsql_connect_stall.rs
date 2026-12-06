//! A DSQL connect that stalls after the TCP handshake is given up after the
//! connect limit, and the store answers again (issue #3; reproducer from the
//! issue). Needs 127.0.0.1:5432 free, since `connect()` always uses port
//! 5432; skipped otherwise.
#![cfg(feature = "dsql")]

use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
use std::sync::Arc;
use std::time::Duration;

use aws_config::{BehaviorVersion, Region};
use aws_sdk_dsql::config::Credentials;
use distributed_lock_client::dsql::DsqlStore;
use distributed_lock_client::{FenceGuard, FencedOutcome};

#[tokio::test]
async fn a_connect_that_stalls_after_tcp_is_given_up() {
    // A server that accepts the TCP connection and never answers the TLS request.
    let Ok(listener) = tokio::net::TcpListener::bind("127.0.0.1:5432").await else {
        eprintln!("skipped: 127.0.0.1:5432 is in use");
        return;
    };
    let accepted = Arc::new(AtomicUsize::new(0));
    let n = accepted.clone();
    tokio::spawn(async move {
        let mut open = vec![];
        while let Ok((sock, _)) = listener.accept().await {
            n.fetch_add(1, SeqCst);
            open.push(sock);
        }
    });
    // Static credentials, so the IAM token is signed locally.
    let creds = Credentials::new("AKIDEXAMPLE", "not-a-secret", None, None, "test");
    let sdk = aws_config::defaults(BehaviorVersion::latest())
        .region(Region::new("us-east-1"))
        .credentials_provider(creds)
        .load()
        .await;
    let store = DsqlStore::new(sdk, "127.0.0.1", "us-east-1", "lock_client", "locks")
        .unwrap()
        .with_fenced_wait(Duration::from_secs(1));
    let guard = FenceGuard {
        key: "k".into(),
        owner: 1,
        fence: 1,
    };
    let r = tokio::time::timeout(Duration::from_secs(20), store.fenced(&guard, vec![])).await;
    assert_eq!(accepted.load(SeqCst), 1, "connections the server accepted");
    assert!(
        matches!(r, Ok(FencedOutcome::Retry(_))),
        "fenced: {r:?} after 20 s (fenced_wait 1 s, connect timeout 10 s)"
    );
}
