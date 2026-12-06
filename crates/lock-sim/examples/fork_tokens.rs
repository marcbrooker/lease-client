//! Two workers forked by a parent that has built a `DynamoStore`. Each
//! worker builds its own store and `LockClient` after the fork and holds its
//! own key, and the endpoint answers every request, so every `fenced` call
//! must be `Applied` (issue #34; reproducer from the issue). Unix only:
//! `cargo run -p lock-sim --example fork_tokens --features lock-client/dynamodb`.
#![cfg_attr(not(unix), allow(dead_code, unused_imports))]
use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::sync::Mutex;
use std::time::Duration;

use lock_client::dynamodb::DynamoStore;
use lock_client::{Config, FencedOutcome, LockClient};

#[cfg(unix)]
extern "C" {
    fn fork() -> i32;
    fn wait(status: *mut i32) -> i32;
}

/// For each `ClientRequestToken`, the requests that carried it.
static SEEN: Mutex<BTreeMap<String, Vec<String>>> = Mutex::new(BTreeMap::new());

/// A stand-in for DynamoDB, on one connection. Every `GetItem` finds nothing
/// and every `PutItem` succeeds, which is right for a worker alone on its
/// key. `TransactWriteItems` follows the API reference: "If you submit a
/// request with the same client token but a change in other parameters
/// within the 10-minute idempotency window, DynamoDB returns an
/// IdempotentParameterMismatch exception".
fn serve(mut sock: TcpStream) -> std::io::Result<()> {
    let mut reader = BufReader::new(sock.try_clone()?);
    loop {
        let (mut len, mut line) = (0, String::new());
        while line != "\r\n" {
            line.clear();
            if reader.read_line(&mut line)? == 0 {
                return Ok(());
            }
            if let Some(n) = line.to_lowercase().strip_prefix("content-length:") {
                len = n.trim().parse().unwrap();
            }
        }
        let mut body = vec![0; len];
        reader.read_exact(&mut body)?;
        let body = String::from_utf8(body).unwrap();
        let (mut status, mut reply) = (200, "{}");
        if let Some(token) = body.split("\"ClientRequestToken\":\"").nth(1) {
            let token = &token[..token.find('"').unwrap()];
            let mut seen = SEEN.lock().unwrap();
            let uses = seen.entry(token.to_string()).or_default();
            uses.push(body.replace(token, ""));
            if uses[0] != uses[uses.len() - 1] {
                status = 400;
                reply = r#"{"__type":"IdempotentParameterMismatchException"}"#;
            }
        }
        let len = reply.len();
        let reply = format!("HTTP/1.1 {status} -\r\ncontent-length: {len}\r\n\r\n{reply}");
        sock.write_all(reply.as_bytes())?;
    }
}

/// Returns how many of its five fenced calls were not `Applied`.
async fn worker(id: u32) -> i32 {
    let store = DynamoStore::from_env("locks").await;
    let client = LockClient::new(store, Config::default()).unwrap();
    let key = format!("k{id}");
    let lease = client.acquire(&key, Duration::from_secs(10)).await;
    let lease = lease.unwrap().unwrap();
    let guard = lease.guard().unwrap();
    let mut other = Vec::new();
    for _ in 0..5 {
        // The lock check alone: the smallest fenced transaction.
        let out = client.store().fenced(&guard, vec![]).await;
        if !matches!(out, FencedOutcome::Applied) {
            other.push(out);
        }
    }
    let (owner, status, first) = (client.owner(), lease.status(), other.first());
    let n = other.len();
    println!("worker {id}: owner {owner}, lease {status:?}, {n} of 5 not Applied: {first:?}");
    n as i32
}

#[cfg(not(unix))]
fn main() {
    eprintln!("this example needs fork (Unix)");
}

#[cfg(unix)]
fn main() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    std::env::set_var("AWS_ENDPOINT_URL", format!("http://127.0.0.1:{port}"));
    std::env::set_var("AWS_REGION", "us-east-1");
    std::env::set_var("AWS_ACCESS_KEY_ID", "fake");
    std::env::set_var("AWS_SECRET_ACCESS_KEY", "fake");
    let current = || {
        let mut rt = tokio::runtime::Builder::new_current_thread();
        rt.enable_all().build().unwrap()
    };
    // The parent builds a store before it forks, as a server that checks its
    // configuration at startup would. It sends nothing.
    let _parent = current().block_on(DynamoStore::from_env("locks"));
    for id in 0..2 {
        if unsafe { fork() } == 0 {
            std::process::exit(current().block_on(worker(id)));
        }
    }
    std::thread::spawn(move || {
        for sock in listener.incoming() {
            std::thread::spawn(|| serve(sock.unwrap()));
        }
    });
    let mut not_applied = 0;
    for _ in 0..2 {
        let mut status = 0;
        unsafe { wait(&mut status) };
        not_applied += (status >> 8) & 0xff;
    }
    let seen = SEEN.lock().unwrap();
    let sent: usize = seen.values().map(Vec::len).sum();
    let tokens = seen.len();
    println!("the endpoint saw {sent} transactions with {tokens} different ClientRequestTokens");
    assert_eq!(not_applied, 0, "fenced calls that were not Applied");
}
