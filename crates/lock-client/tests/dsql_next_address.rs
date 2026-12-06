//! Issue #32: a DSQL connect whose first address does not answer moves on
//! to the next (reproducer from the issue). Needs two addresses for
//! `localhost` and port 5432 free; skipped otherwise.
#![cfg(feature = "dsql")]

use std::time::Duration;

use aws_config::{BehaviorVersion, Region};
use aws_sdk_dsql::config::Credentials;
use distributed_lock_client::{dsql::DsqlStore, Store};
use tokio::io::AsyncReadExt;
use tokio::net::{lookup_host, TcpListener, TcpSocket, TcpStream};
use tokio::time::timeout;

#[tokio::test]
async fn a_connect_tries_the_next_address() {
    let addrs: Vec<_> = lookup_host("localhost:5432").await.unwrap().collect();
    let [first, second, ..] = addrs[..] else {
        return eprintln!("skipped: localhost is only {addrs:?}");
    };
    // The first address drops SYNs: a listener whose accept queue is full.
    let sock = if first.is_ipv4() {
        TcpSocket::new_v4()
    } else {
        TcpSocket::new_v6()
    }
    .unwrap();
    let (Ok(()), Ok(live)) = (sock.bind(first), TcpListener::bind(second).await) else {
        return eprintln!("skipped: port 5432 is in use");
    };
    let _full = sock.listen(1).unwrap();
    let mut fill = vec![];
    while let Ok(s) = timeout(Duration::from_millis(500), TcpStream::connect(first)).await {
        if s.is_err() || fill.len() == 64 {
            return eprintln!("skipped: {first} does not drop SYNs");
        }
        fill.push(s);
    }
    // The second address waits for the 8-byte TLS request.
    let wait = async move { while live.accept().await.unwrap().0.read_u64().await.is_err() {} };
    let asked = tokio::spawn(wait);
    let sdk = aws_config::defaults(BehaviorVersion::latest())
        .region(Region::new("us-east-1"))
        .credentials_provider(Credentials::new("AKID", "secret", None, None, "test"))
        .load()
        .await;
    let store = DsqlStore::new(sdk, "localhost", "us-east-1", "lock_client", "locks").unwrap();
    let r = timeout(Duration::from_secs(25), store.read("k")).await;
    assert!(asked.is_finished(), "{second} got no TLS request: {r:?}");
}
