use lock_core::*;

const CFG: Config = Config {
    lease: 100,
    hold: 80,
    // No shorter than the lease: these tests wait without polling.
    poll: 100,
};
const ME: u64 = 7;

fn rec(owner: u64, fence: u64, version: u64, released: bool, writer: Nonce) -> Record {
    Record {
        owner,
        fence,
        version,
        released,
        writer,
    }
}

fn held(version: u64, lease_start: Millis) -> State {
    State::Holding {
        fence: 3,
        version,
        lease_start,
        pending: None,
    }
}

#[test]
fn heartbeat_renews_from_send_time() {
    let (s, c) = step(CFG, ME, held(3, 0), Event::Renew, 50, 11);
    assert_eq!(
        c,
        Command::Cas {
            expect: Some(3),
            new: rec(ME, 3, 4, false, 11)
        }
    );
    // While the heartbeat is outstanding the old lease start applies.
    assert!(is_valid(CFG, s, 80));
    assert!(!is_valid(CFG, s, 81));
    let (s, c) = step(CFG, ME, s, Event::CasOk, 60, 0);
    assert_eq!(c, Command::Nothing);
    assert_eq!(s, held(4, 50));
    assert!(is_valid(CFG, s, 130));
}

#[test]
fn heartbeat_conflict_against_own_retried_write_is_success() {
    let (s, _) = step(CFG, ME, held(3, 0), Event::Renew, 50, 11);
    let (s, c) = step(
        CFG,
        ME,
        s,
        Event::CasConflict(Some(rec(ME, 3, 4, false, 11))),
        60,
        0,
    );
    assert_eq!(c, Command::Nothing);
    assert_eq!(s, held(4, 50));
}

#[test]
fn heartbeat_conflict_with_another_owner_loses_the_lock() {
    let (s, _) = step(CFG, ME, held(3, 0), Event::Renew, 50, 11);
    let (s, c) = step(
        CFG,
        ME,
        s,
        Event::CasConflict(Some(rec(9, 4, 4, false, 77))),
        60,
        0,
    );
    assert_eq!(c, Command::Lost);
    assert_eq!(s, State::Idle);
    assert!(!is_valid(CFG, s, 60));
}

#[test]
fn unknown_heartbeat_that_has_not_landed_is_tracked() {
    let (s, _) = step(CFG, ME, held(3, 0), Event::Renew, 50, 11);
    let (s, c) = step(CFG, ME, s, Event::CasUnknown, 70, 0);
    assert_eq!(c, Command::Read);
    let (s, _) = step(
        CFG,
        ME,
        s,
        Event::ReadDone(Some(rec(ME, 3, 3, false, 10))),
        75,
        0,
    );
    assert_eq!(
        s,
        State::Holding {
            fence: 3,
            version: 3,
            lease_start: 0,
            pending: Some(Sent { nonce: 11, at: 50 })
        }
    );
    // Next heartbeat; meanwhile the earlier one lands and this one conflicts.
    let (s, _) = step(CFG, ME, s, Event::Renew, 76, 12);
    let (s, _) = step(
        CFG,
        ME,
        s,
        Event::CasConflict(Some(rec(ME, 3, 4, false, 11))),
        80,
        0,
    );
    // The lease runs from the send time of the heartbeat that landed (50).
    assert_eq!(s, held(4, 50));
}

#[test]
fn heartbeat_conflict_with_an_untracked_write_of_this_session_keeps_the_lock() {
    // Two heartbeats time out and both resolve as not landed; the second
    // takes the only pending slot, so the first is forgotten.
    let (s, _) = step(CFG, ME, held(3, 0), Event::Renew, 20, 11);
    let (s, _) = step(CFG, ME, s, Event::CasUnknown, 30, 0);
    let (s, _) = step(
        CFG,
        ME,
        s,
        Event::ReadDone(Some(rec(ME, 3, 3, false, 10))),
        31,
        0,
    );
    let (s, _) = step(CFG, ME, s, Event::Renew, 40, 12);
    let (s, _) = step(CFG, ME, s, Event::CasUnknown, 50, 0);
    let (s, _) = step(
        CFG,
        ME,
        s,
        Event::ReadDone(Some(rec(ME, 3, 3, false, 10))),
        51,
        0,
    );
    let pending = Some(Sent { nonce: 12, at: 40 });
    assert_eq!(
        s,
        State::Holding {
            fence: 3,
            version: 3,
            lease_start: 0,
            pending
        }
    );
    // The forgotten first heartbeat (nonce 11) lands late; the next
    // heartbeat conflicts with it. The record still names this session.
    let (s, _) = step(CFG, ME, s, Event::Renew, 60, 13);
    let (s, c) = step(
        CFG,
        ME,
        s,
        Event::CasConflict(Some(rec(ME, 3, 4, false, 11))),
        65,
        0,
    );
    assert_eq!(c, Command::Nothing, "a live lock was reported lost");
    // Held at the new version, with the old (conservative) lease start.
    assert_eq!(
        s,
        State::Holding {
            fence: 3,
            version: 4,
            lease_start: 0,
            pending
        }
    );
    // A released record of this session is still a loss.
    let (s, _) = step(CFG, ME, held(3, 0), Event::Renew, 20, 11);
    let (_, c) = step(
        CFG,
        ME,
        s,
        Event::CasConflict(Some(rec(ME, 3, 4, true, 99))),
        25,
        0,
    );
    assert_eq!(c, Command::Lost);
}

#[test]
fn unknown_heartbeat_that_landed_is_recognised_by_read() {
    let (s, _) = step(CFG, ME, held(3, 0), Event::Renew, 50, 11);
    let (s, _) = step(CFG, ME, s, Event::CasUnknown, 70, 0);
    let (s, _) = step(
        CFG,
        ME,
        s,
        Event::ReadDone(Some(rec(ME, 3, 4, false, 11))),
        75,
        0,
    );
    assert_eq!(s, held(4, 50));
}

#[test]
fn release_stops_holding_before_the_write() {
    let (s, c) = step(CFG, ME, held(3, 0), Event::Release, 10, 13);
    assert_eq!(
        c,
        Command::Cas {
            expect: Some(3),
            new: rec(ME, 3, 4, true, 13)
        }
    );
    assert_eq!(s, State::Releasing);
    assert!(!is_valid(CFG, s, 10));
    assert_eq!(fence(s), None);
    let (s, c) = step(CFG, ME, s, Event::CasUnknown, 20, 0);
    assert_eq!((s, c), (State::Idle, Command::Released));
}

#[test]
fn fence_is_available_while_holding() {
    assert_eq!(fence(held(3, 0)), Some(3));
    let (s, _) = step(CFG, ME, held(3, 0), Event::Renew, 50, 11);
    assert_eq!(fence(s), Some(3));
}

/// Renew at 50, get `Unknown` at 60, and ask to release at 65.
fn release_during_unknown_heartbeat() -> State {
    let (s, _) = step(CFG, ME, held(3, 0), Event::Renew, 50, 11);
    let (s, c) = step(CFG, ME, s, Event::CasUnknown, 60, 0);
    assert_eq!(c, Command::Read);
    let (s, c) = step(CFG, ME, s, Event::Release, 65, 0);
    // The resolution read is still outstanding; nothing new goes out.
    assert_eq!(c, Command::Nothing);
    s
}

#[test]
fn release_during_a_heartbeat_reads_only_while_the_lease_is_valid() {
    let s = release_during_unknown_heartbeat();
    // The lease started at 0 and is valid through 80 (hold).
    let (s, c) = step(CFG, ME, s, Event::ReadFailed, 80, 0);
    assert_eq!(c, Command::Read);
    let (s, c) = step(CFG, ME, s, Event::ReadFailed, 81, 0);
    assert_eq!((s, c), (State::Idle, Command::NotReleased));
}

#[test]
fn release_during_a_heartbeat_goes_out_once_it_resolves() {
    let s = release_during_unknown_heartbeat();
    // The heartbeat did not land: release at the old version.
    let (s, c) = step(
        CFG,
        ME,
        s,
        Event::ReadDone(Some(rec(ME, 3, 3, false, 5))),
        70,
        12,
    );
    assert_eq!(s, State::Releasing);
    assert_eq!(
        c,
        Command::Cas {
            expect: Some(3),
            new: rec(ME, 3, 4, true, 12)
        }
    );
}

#[test]
fn release_during_an_outstanding_heartbeat_write() {
    let (s, _) = step(CFG, ME, held(3, 0), Event::Renew, 50, 11);
    let (s, c) = step(CFG, ME, s, Event::Release, 55, 0);
    assert_eq!(c, Command::Nothing);
    // The heartbeat lands: release at the new version.
    let (s2, c) = step(CFG, ME, s, Event::CasOk, 60, 12);
    assert_eq!(s2, State::Releasing);
    assert_eq!(
        c,
        Command::Cas {
            expect: Some(4),
            new: rec(ME, 3, 5, true, 12)
        }
    );
    // It times out after the lease ran out: give up rather than resolve.
    let (s3, c) = step(CFG, ME, s, Event::CasUnknown, 90, 0);
    assert_eq!((s3, c), (State::Idle, Command::NotReleased));
}

#[test]
fn an_unresolved_heartbeat_reads_only_while_the_lease_is_valid() {
    let (s, _) = step(CFG, ME, held(3, 0), Event::Renew, 50, 11);
    let (s, _) = step(CFG, ME, s, Event::CasUnknown, 60, 0);
    let (s, c) = step(CFG, ME, s, Event::ReadFailed, 80, 0);
    assert_eq!(c, Command::Read);
    let (s, c) = step(CFG, ME, s, Event::ReadFailed, 81, 0);
    assert_eq!((s, c), (State::Idle, Command::Expired));
    assert!(!is_valid(CFG, s, 81));
    // The same once the heartbeat write itself times out after the lease.
    let (s, _) = step(CFG, ME, held(3, 0), Event::Renew, 70, 12);
    let (s, c) = step(CFG, ME, s, Event::CasUnknown, 90, 0);
    assert_eq!((s, c), (State::Idle, Command::Expired));
}
