//! A scripted Postgres server for testing `DsqlStore`'s error handling.
//!
//! It speaks just enough of the wire protocol for tokio-postgres: startup
//! (no authentication), the extended query protocol (Parse, Describe, Bind,
//! Execute, Close, Sync) with binary results, and simple queries for
//! BEGIN, COMMIT and ROLLBACK. Each statement is answered by a test's
//! script: rows, a row count, an error with a SQLSTATE, or a dropped
//! connection.

use std::sync::{Arc, Mutex};

use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::{TcpListener, TcpStream};

const INT8: u32 = 20;
const BOOL: u32 = 16;
const TEXT: u32 = 25;

/// A column value, sent in binary.
#[derive(Clone, Debug)]
pub enum Val {
    Int(i64),
    Bool(bool),
    Text(String),
}

impl Val {
    fn oid(&self) -> u32 {
        match self {
            Val::Int(_) => INT8,
            Val::Bool(_) => BOOL,
            Val::Text(_) => TEXT,
        }
    }

    fn bytes(&self) -> Vec<u8> {
        match self {
            Val::Int(i) => i.to_be_bytes().to_vec(),
            Val::Bool(b) => vec![*b as u8],
            Val::Text(s) => s.as_bytes().to_vec(),
        }
    }
}

/// The answer to one statement.
#[derive(Clone, Debug)]
pub enum Answer {
    /// Command complete, with this many rows affected.
    Count(u64),
    /// These rows (all with the same columns); empty for no rows.
    Rows(Vec<Vec<(&'static str, Val)>>),
    /// An error with this SQLSTATE.
    Error(&'static str),
    /// Close the connection without answering.
    Drop,
    /// Keep the connection open and never answer again (a black hole).
    Hang,
}

/// Decides the answer to each statement, from its SQL text. Called once
/// when the statement is described (with `describe = true`, to learn its
/// columns) and once when it runs.
pub type Script = Arc<dyn Fn(&str, bool) -> Answer + Send + Sync>;

/// Every statement the server ran, in order.
pub type Log = Arc<Mutex<Vec<String>>>;

pub async fn start(script: Script) -> (u16, Log) {
    let (port, log, _, _) = start_with_stall(script).await;
    (port, log)
}

/// Connections the server has open: accepted and not yet closed by the
/// client. A silent server keeps reading, and discarding, until the client
/// closes, so this counts what the client leaves open.
pub type Open = Arc<std::sync::atomic::AtomicUsize>;

/// Reads and discards until the client closes the connection.
async fn silent_until_closed(sock: &mut TcpStream) {
    let mut buf = [0u8; 4096];
    while let Ok(n) = sock.read(&mut buf).await {
        if n == 0 {
            return;
        }
    }
}

/// How many more messages the server reads, over all its connections,
/// before it stops answering: `usize::MAX` for never. When it reaches 0 the
/// connection that read the last one goes silent, with its socket left
/// open, and the count goes back to never. The startup message counts.
pub type Stall = Arc<std::sync::atomic::AtomicUsize>;

/// `start`, with a `Stall` the test sets to make the server go silent
/// after a given number of messages, and a count of the messages it read.
pub async fn start_with_stall(script: Script) -> (u16, Log, (Stall, Stall), Open) {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let port = listener.local_addr().unwrap().port();
    let log: Log = Arc::default();
    let stall: Stall = Arc::new(std::sync::atomic::AtomicUsize::new(usize::MAX));
    let read: Stall = Arc::default();
    let open: Open = Arc::default();
    let (l, st, rd, op) = (log.clone(), stall.clone(), read.clone(), open.clone());
    tokio::spawn(async move {
        while let Ok((sock, _)) = listener.accept().await {
            op.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
            let (script, l, st, rd, op) = (
                script.clone(),
                l.clone(),
                st.clone(),
                rd.clone(),
                op.clone(),
            );
            tokio::spawn(async move {
                conn(sock, script, l, (st, rd)).await;
                op.fetch_sub(1, std::sync::atomic::Ordering::SeqCst);
            });
        }
    });
    (port, log, (stall, read), open)
}

/// Counts one message read; true if the server must go silent now.
fn stalls((stall, read): &(Stall, Stall)) -> bool {
    use std::sync::atomic::Ordering::SeqCst;
    read.fetch_add(1, SeqCst);
    let left = stall.load(SeqCst);
    if left == usize::MAX {
        return false;
    }
    if left == 0 {
        stall.store(usize::MAX, SeqCst);
        return true;
    }
    stall.store(left - 1, SeqCst);
    false
}

fn msg(kind: u8, body: &[u8]) -> Vec<u8> {
    let mut m = vec![kind];
    m.extend_from_slice(&((body.len() + 4) as i32).to_be_bytes());
    m.extend_from_slice(body);
    m
}

fn cstr(b: &mut Vec<u8>, s: &str) {
    b.extend_from_slice(s.as_bytes());
    b.push(0);
}

fn error(code: &str) -> Vec<u8> {
    let mut b = vec![b'S'];
    cstr(&mut b, "ERROR");
    b.push(b'C');
    cstr(&mut b, code);
    b.push(b'M');
    cstr(&mut b, &format!("injected {code}"));
    b.push(0);
    msg(b'E', &b)
}

fn complete(tag: &str) -> Vec<u8> {
    let mut b = vec![];
    cstr(&mut b, tag);
    msg(b'C', &b)
}

fn row_description(cols: &[(&str, Val)]) -> Vec<u8> {
    let mut b = (cols.len() as i16).to_be_bytes().to_vec();
    for (name, v) in cols {
        cstr(&mut b, name);
        b.extend_from_slice(&0i32.to_be_bytes()); // table
        b.extend_from_slice(&0i16.to_be_bytes()); // column
        b.extend_from_slice(&v.oid().to_be_bytes());
        b.extend_from_slice(&(-1i16).to_be_bytes()); // size
        b.extend_from_slice(&(-1i32).to_be_bytes()); // modifier
        b.extend_from_slice(&0i16.to_be_bytes()); // format
    }
    msg(b'T', &b)
}

fn data_row(cols: &[(&str, Val)]) -> Vec<u8> {
    let mut b = (cols.len() as i16).to_be_bytes().to_vec();
    for (_, v) in cols {
        let bytes = v.bytes();
        b.extend_from_slice(&(bytes.len() as i32).to_be_bytes());
        b.extend_from_slice(&bytes);
    }
    msg(b'D', &b)
}

/// The parameter types of the store's statements, by column name: `key`
/// and `id` are text, `released` is bool, everything else bigint.
fn param_types(sql: &str) -> Vec<u32> {
    let n = (1..=16)
        .take_while(|i| sql.contains(&format!("${i}")))
        .count();
    let lower = sql.to_lowercase();
    // INSERT ... (cols) VALUES ($1, ...): the n-th column.
    let insert_cols: Option<Vec<String>> = lower.find(" values").and_then(|v| {
        let open = lower[..v].rfind('(')?;
        Some(
            lower[open + 1..v]
                .trim_end_matches(')')
                .split(',')
                .map(|c| c.trim().trim_end_matches(')').to_string())
                .collect(),
        )
    });
    (1..=n)
        .map(|i| {
            let col = match &insert_cols {
                Some(cols) => cols.get(i - 1).cloned().unwrap_or_default(),
                None => {
                    // `col = $i`
                    let at = lower.find(&format!("= ${i}")).unwrap_or(0);
                    lower[..at]
                        .split_whitespace()
                        .last()
                        .unwrap_or("")
                        .to_string()
                }
            };
            match col.as_str() {
                "key" | "id" => TEXT,
                "released" => BOOL,
                _ => INT8,
            }
        })
        .collect()
}

async fn conn(mut sock: TcpStream, script: Script, log: Log, stall: (Stall, Stall)) {
    // Startup message: length, then protocol and parameters.
    let Ok(len) = sock.read_i32().await else {
        return;
    };
    let mut startup = vec![0u8; len as usize - 4];
    if sock.read_exact(&mut startup).await.is_err() {
        return;
    }
    if stalls(&stall) {
        return silent_until_closed(&mut sock).await;
    }
    let mut out = msg(b'R', &0i32.to_be_bytes());
    out.extend(msg(b'Z', b"I"));
    if sock.write_all(&out).await.is_err() {
        return;
    }
    let mut in_tx = false;
    let mut failed = false; // an error: ignore messages until Sync
    let mut sql = String::new();
    loop {
        let Ok(kind) = sock.read_u8().await else {
            return;
        };
        let Ok(len) = sock.read_i32().await else {
            return;
        };
        let mut body = vec![0u8; len as usize - 4];
        if sock.read_exact(&mut body).await.is_err() {
            return;
        }
        if stalls(&stall) {
            return silent_until_closed(&mut sock).await;
        }
        let mut out = vec![];
        match kind {
            b'P' if !failed => {
                // name\0 query\0 ...
                let mut parts = body.split(|b| *b == 0);
                parts.next();
                sql = String::from_utf8_lossy(parts.next().unwrap_or(&[])).to_string();
                out.extend(msg(b'1', &[]));
            }
            b'D' if !failed => {
                let types = param_types(&sql);
                let mut b = (types.len() as i16).to_be_bytes().to_vec();
                for t in types {
                    b.extend_from_slice(&t.to_be_bytes());
                }
                out.extend(msg(b't', &b));
                match script(&sql, true) {
                    Answer::Rows(rows) if !rows.is_empty() => out.extend(row_description(&rows[0])),
                    _ => out.extend(msg(b'n', &[])),
                }
            }
            b'B' if !failed => out.extend(msg(b'2', &[])),
            b'E' if !failed => {
                log.lock().unwrap().push(sql.clone());
                match script(&sql, false) {
                    Answer::Count(n) => {
                        let verb = sql.split_whitespace().next().unwrap_or("").to_uppercase();
                        let tag = if verb == "INSERT" {
                            format!("INSERT 0 {n}")
                        } else {
                            format!("{verb} {n}")
                        };
                        out.extend(complete(&tag));
                    }
                    Answer::Rows(rows) => {
                        for r in &rows {
                            out.extend(data_row(r));
                        }
                        out.extend(complete(&format!("SELECT {}", rows.len())));
                    }
                    Answer::Error(code) => {
                        out.extend(error(code));
                        failed = true;
                    }
                    Answer::Drop => return,
                    Answer::Hang => return silent_until_closed(&mut sock).await,
                }
            }
            b'C' if !failed => out.extend(msg(b'3', &[])),
            b'H' => {}
            b'S' => {
                failed = false;
                out.extend(msg(b'Z', if in_tx { b"T" } else { b"I" }));
            }
            b'Q' => {
                let q = String::from_utf8_lossy(&body)
                    .trim_end_matches('\0')
                    .trim()
                    .to_string();
                log.lock().unwrap().push(q.clone());
                match script(&q, false) {
                    Answer::Drop => return,
                    Answer::Hang => return silent_until_closed(&mut sock).await,
                    Answer::Error(code) => {
                        out.extend(error(code));
                        in_tx = false;
                    }
                    _ => {
                        let verb = q.split_whitespace().next().unwrap_or("").to_uppercase();
                        let begins = verb == "BEGIN" || verb == "START";
                        in_tx = begins;
                        out.extend(complete(if begins { "BEGIN" } else { &verb }));
                    }
                }
                out.extend(msg(b'Z', if in_tx { b"T" } else { b"I" }));
            }
            b'X' => return,
            _ => {} // ignored while failed
        }
        if !out.is_empty() && sock.write_all(&out).await.is_err() {
            return;
        }
    }
}
