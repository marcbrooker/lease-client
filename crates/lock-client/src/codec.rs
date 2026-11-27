//! Strict encoding of lock records (spec P10).
//!
//! Both backends store the same six fields. Decoding fails closed: a missing
//! field, a field of the wrong type, or a number that is not a canonical
//! non-negative integer no larger than `i64::MAX` is an error, never a
//! default. (The dynamodb-lock-rs bug confirmed on 2026-11-22 was a decoder
//! that read `leaseDuration` only as a String and silently ignored the Number
//! DynamoDB returned.)
//!
//! The `i64::MAX` bound lets every value fit a SQL `bigint`. Owner ids and
//! nonces are drawn below it, and versions start at 1 and grow by one per
//! write.

use crate::store::StoredRecord;
use lock_core::Record;

pub const OWNER: &str = "owner";
pub const FENCE: &str = "fence";
pub const VERSION: &str = "version";
pub const RELEASED: &str = "released";
pub const WRITER: &str = "writer";
pub const LEASE_MS: &str = "lease_ms";

/// Every field of a stored lock record.
pub const FIELDS: [&str; 6] = [OWNER, FENCE, VERSION, RELEASED, WRITER, LEASE_MS];

/// A field value as a backend returns it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Raw {
    /// A number in decimal text (DynamoDB `N`).
    Num(String),
    /// A signed integer (SQL `bigint`).
    Int(i64),
    Bool(bool),
    /// Any other type, named for the error message.
    Other(&'static str),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DecodeError {
    pub field: &'static str,
    pub problem: String,
}

impl std::fmt::Display for DecodeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "lock record field `{}`: {}", self.field, self.problem)
    }
}

fn err(field: &'static str, problem: impl Into<String>) -> DecodeError {
    DecodeError {
        field,
        problem: problem.into(),
    }
}

/// Parses a canonical decimal integer in `0..=i64::MAX`: digits only, no
/// sign, no leading zeros, no exponent or fraction.
pub fn parse_canonical(field: &'static str, s: &str) -> Result<u64, DecodeError> {
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
        return Err(err(field, format!("not a non-negative integer: {s:?}")));
    }
    if s.len() > 1 && s.starts_with('0') {
        return Err(err(field, format!("not canonical: {s:?}")));
    }
    let v: u64 = s
        .parse()
        .map_err(|_| err(field, format!("out of range: {s:?}")))?;
    if v > i64::MAX as u64 {
        return Err(err(field, format!("larger than i64::MAX: {s:?}")));
    }
    Ok(v)
}

fn num(field: &'static str, raw: Option<Raw>) -> Result<u64, DecodeError> {
    match raw {
        None => Err(err(field, "missing")),
        Some(Raw::Num(s)) => parse_canonical(field, &s),
        Some(Raw::Int(i)) => u64::try_from(i).map_err(|_| err(field, format!("negative: {i}"))),
        Some(Raw::Bool(_)) => Err(err(field, "expected a number, found a boolean")),
        Some(Raw::Other(t)) => Err(err(field, format!("expected a number, found {t}"))),
    }
}

fn boolean(field: &'static str, raw: Option<Raw>) -> Result<bool, DecodeError> {
    match raw {
        None => Err(err(field, "missing")),
        Some(Raw::Bool(b)) => Ok(b),
        Some(Raw::Num(_)) | Some(Raw::Int(_)) => {
            Err(err(field, "expected a boolean, found a number"))
        }
        Some(Raw::Other(t)) => Err(err(field, format!("expected a boolean, found {t}"))),
    }
}

/// Decodes a record from a field lookup. Fails closed.
pub fn decode(
    mut get: impl FnMut(&'static str) -> Option<Raw>,
) -> Result<StoredRecord, DecodeError> {
    let record = Record {
        owner: num(OWNER, get(OWNER))?,
        fence: num(FENCE, get(FENCE))?,
        version: num(VERSION, get(VERSION))?,
        released: boolean(RELEASED, get(RELEASED))?,
        writer: num(WRITER, get(WRITER))?,
    };
    let lease_ms = num(LEASE_MS, get(LEASE_MS))?;
    if record.fence > record.version {
        return Err(err(FENCE, "fence is larger than version"));
    }
    if record.version == 0 {
        return Err(err(VERSION, "version 0 is never written"));
    }
    Ok(StoredRecord { record, lease_ms })
}

/// Checks that every value fits the storage bound before writing.
pub fn check(r: &StoredRecord) -> Result<(), DecodeError> {
    for (field, v) in [
        (OWNER, r.record.owner),
        (FENCE, r.record.fence),
        (VERSION, r.record.version),
        (WRITER, r.record.writer),
        (LEASE_MS, r.lease_ms),
    ] {
        if v > i64::MAX as u64 {
            return Err(err(field, format!("{v} is larger than i64::MAX")));
        }
    }
    Ok(())
}

/// The fields of a record, as decimal numbers and a boolean.
pub fn encode(r: &StoredRecord) -> [(&'static str, Raw); 6] {
    [
        (OWNER, Raw::Num(r.record.owner.to_string())),
        (FENCE, Raw::Num(r.record.fence.to_string())),
        (VERSION, Raw::Num(r.record.version.to_string())),
        (RELEASED, Raw::Bool(r.record.released)),
        (WRITER, Raw::Num(r.record.writer.to_string())),
        (LEASE_MS, Raw::Num(r.lease_ms.to_string())),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;
    use std::collections::HashMap;

    fn arb_record() -> impl Strategy<Value = StoredRecord> {
        let n = 0..=i64::MAX as u64;
        (
            n.clone(),
            0..=i64::MAX as u64 - 1,
            n.clone(),
            any::<bool>(),
            n.clone(),
            n,
        )
            .prop_flat_map(|(owner, fence, extra, released, writer, lease_ms)| {
                let version = fence
                    .saturating_add(extra % 1000)
                    .max(1)
                    .min(i64::MAX as u64);
                Just(StoredRecord {
                    record: Record {
                        owner,
                        fence: fence.min(version),
                        version,
                        released,
                        writer,
                    },
                    lease_ms,
                })
            })
    }

    fn as_map(r: &StoredRecord) -> HashMap<&'static str, Raw> {
        encode(r).into_iter().collect()
    }

    proptest! {
        #[test]
        fn round_trip(r in arb_record()) {
            prop_assert!(check(&r).is_ok());
            let m = as_map(&r);
            prop_assert_eq!(decode(|f| m.get(f).cloned()), Ok(r));
        }

        #[test]
        fn int_form_round_trips(r in arb_record()) {
            let m: HashMap<_, _> = encode(&r).into_iter().map(|(k, v)| match v {
                Raw::Num(s) => (k, Raw::Int(s.parse().unwrap())),
                other => (k, other),
            }).collect();
            prop_assert_eq!(decode(|f| m.get(f).cloned()), Ok(r));
        }

        #[test]
        fn any_missing_field_fails_closed(r in arb_record(), i in 0usize..6) {
            let mut m = as_map(&r);
            let field = encode(&r)[i].0;
            m.remove(field);
            prop_assert_eq!(decode(|f| m.get(f).cloned()).unwrap_err().field, field);
        }

        #[test]
        fn number_as_string_fails_closed(r in arb_record(), i in 0usize..6) {
            let mut m = as_map(&r);
            let field = encode(&r)[i].0;
            m.insert(field, Raw::Other("string"));
            prop_assert_eq!(decode(|f| m.get(f).cloned()).unwrap_err().field, field);
        }
    }

    #[test]
    fn non_canonical_numbers_are_rejected() {
        for s in [
            "",
            "-1",
            "+1",
            "01",
            "1.0",
            "1e3",
            " 1",
            "18446744073709551615",
            "9223372036854775808",
        ] {
            assert!(parse_canonical(VERSION, s).is_err(), "{s:?} accepted");
        }
        assert_eq!(parse_canonical(VERSION, "0"), Ok(0));
        assert_eq!(
            parse_canonical(VERSION, "9223372036854775807"),
            Ok(i64::MAX as u64)
        );
    }
}
