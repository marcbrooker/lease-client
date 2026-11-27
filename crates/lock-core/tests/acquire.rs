use lock_core::*;

const CFG: Config = Config {
    lease: 100,
    hold: 80,
    // No shorter than the lease: these tests wait without polling.
    poll: 100,
};
const ME: u64 = 7;

fn rec(owner: u64, version: u64, released: bool, writer: Nonce) -> Record {
    Record {
        owner,
        fence: version,
        version,
        released,
        writer,
    }
}

#[test]
fn absent_record_is_acquired_immediately() {
    let (s, c) = step(
        CFG,
        ME,
        State::Idle,
        Event::Acquire { deadline: 1000 },
        0,
        0,
    );
    assert_eq!(c, Command::Read);
    let (s, c) = step(CFG, ME, s, Event::ReadDone(None), 5, 42);
    assert_eq!(
        c,
        Command::Cas {
            expect: None,
            new: rec(ME, 1, false, 42)
        }
    );
    let (s, c) = step(CFG, ME, s, Event::CasOk, 9, 0);
    assert_eq!(c, Command::Acquired { fence: 1 });
    // The lease runs from the send time (5), not the response time (9).
    assert_eq!(
        s,
        State::Holding {
            fence: 1,
            version: 1,
            lease_start: 5,
            pending: None
        }
    );
    assert!(is_valid(CFG, s, 85));
    assert!(!is_valid(CFG, s, 86));
}

#[test]
fn held_record_is_stolen_only_after_the_lease() {
    let (s, _) = step(
        CFG,
        ME,
        State::Idle,
        Event::Acquire { deadline: 1000 },
        0,
        0,
    );
    let (s, c) = step(
        CFG,
        ME,
        s,
        Event::ReadDone(Some(rec(1, 3, false, 9))),
        10,
        0,
    );
    // Timer runs from the read response at 10.
    assert_eq!(c, Command::SleepUntil(110));
    // Woken early: poll instead of writing.
    let (s, c) = step(CFG, ME, s, Event::Wake, 50, 0);
    assert_eq!(c, Command::Read);
    // Same version: the timer is not restarted.
    let (s, c) = step(
        CFG,
        ME,
        s,
        Event::ReadDone(Some(rec(1, 3, false, 9))),
        60,
        0,
    );
    assert_eq!(c, Command::SleepUntil(110));
    let (_, c) = step(CFG, ME, s, Event::Wake, 110, 77);
    assert_eq!(
        c,
        Command::Cas {
            expect: Some(3),
            new: rec(ME, 4, false, 77)
        }
    );
}

#[test]
fn changed_version_restarts_the_timer() {
    let (s, _) = step(
        CFG,
        ME,
        State::Idle,
        Event::Acquire { deadline: 1000 },
        0,
        0,
    );
    let (s, _) = step(
        CFG,
        ME,
        s,
        Event::ReadDone(Some(rec(1, 3, false, 9))),
        10,
        0,
    );
    let (s, _) = step(CFG, ME, s, Event::Wake, 50, 0);
    let (_, c) = step(
        CFG,
        ME,
        s,
        Event::ReadDone(Some(rec(1, 4, false, 9))),
        60,
        0,
    );
    assert_eq!(c, Command::SleepUntil(160));
}

#[test]
fn conflict_against_own_retried_write_is_success() {
    let (s, _) = step(
        CFG,
        ME,
        State::Idle,
        Event::Acquire { deadline: 1000 },
        0,
        0,
    );
    let (s, _) = step(CFG, ME, s, Event::ReadDone(None), 5, 42);
    // The SDK retried after the first attempt landed.
    let (s, c) = step(
        CFG,
        ME,
        s,
        Event::CasConflict(Some(rec(ME, 1, false, 42))),
        30,
        0,
    );
    assert_eq!(c, Command::Acquired { fence: 1 });
    assert_eq!(
        s,
        State::Holding {
            fence: 1,
            version: 1,
            lease_start: 5,
            pending: None
        }
    );
}

#[test]
fn unknown_then_late_landing_uses_the_writer_send_time() {
    let (s, _) = step(
        CFG,
        ME,
        State::Idle,
        Event::Acquire { deadline: 1000 },
        0,
        0,
    );
    let (s, _) = step(CFG, ME, s, Event::ReadDone(None), 5, 42);
    let (s, c) = step(CFG, ME, s, Event::CasUnknown, 20, 0);
    assert_eq!(c, Command::Read);
    // Not landed yet: try again with a new nonce at 25.
    let (s, c) = step(CFG, ME, s, Event::ReadDone(None), 25, 43);
    assert_eq!(
        c,
        Command::Cas {
            expect: None,
            new: rec(ME, 1, false, 43)
        }
    );
    // The first write (nonce 42, sent at 5) landed in the meantime.
    let (s, c) = step(
        CFG,
        ME,
        s,
        Event::CasConflict(Some(rec(ME, 1, false, 42))),
        30,
        0,
    );
    assert_eq!(c, Command::Acquired { fence: 1 });
    assert_eq!(
        s,
        State::Holding {
            fence: 1,
            version: 1,
            lease_start: 5,
            pending: None
        }
    );
}

#[test]
fn gives_up_after_the_deadline() {
    let (s, _) = step(CFG, ME, State::Idle, Event::Acquire { deadline: 50 }, 0, 0);
    let (s, c) = step(
        CFG,
        ME,
        s,
        Event::ReadDone(Some(rec(1, 3, false, 9))),
        10,
        0,
    );
    assert_eq!(c, Command::SleepUntil(50));
    let (s, c) = step(CFG, ME, s, Event::Wake, 50, 0);
    assert_eq!(c, Command::Read);
    let (_, c) = step(
        CFG,
        ME,
        s,
        Event::ReadDone(Some(rec(1, 3, false, 9))),
        51,
        0,
    );
    assert_eq!(c, Command::NotAcquired);
}

#[test]
fn a_waiter_polls_and_sees_a_heartbeat_before_its_timer_ends() {
    let cfg = Config { poll: 20, ..CFG };
    let (s, _) = step(
        cfg,
        ME,
        State::Idle,
        Event::Acquire { deadline: 1000 },
        0,
        0,
    );
    // Another client holds version 1.
    let (s, c) = step(cfg, ME, s, Event::ReadDone(Some(rec(9, 1, false, 3))), 0, 0);
    // It wakes after one poll interval, not at the end of the lease (100).
    assert_eq!(c, Command::SleepUntil(20));
    let (s, c) = step(cfg, ME, s, Event::Wake, 20, 0);
    assert_eq!(c, Command::Read);
    // The holder heartbeated: version 2. The timer restarts from this read.
    let (s, c) = step(
        cfg,
        ME,
        s,
        Event::ReadDone(Some(rec(9, 2, false, 4))),
        21,
        0,
    );
    assert_eq!(c, Command::SleepUntil(41));
    // The holder then crashes. Polls see version 2 unchanged; the last
    // sleep ends exactly a lease after the read that first saw it.
    let mut s = s;
    let mut now = 41;
    loop {
        let (s2, c) = step(cfg, ME, s, Event::Wake, now, 0);
        if c != Command::Read {
            // A write once the lease has passed since version 2 was seen.
            assert_eq!(now, 121);
            assert!(matches!(
                c,
                Command::Cas {
                    expect: Some(2),
                    ..
                }
            ));
            break;
        }
        let (s3, c) = step(
            cfg,
            ME,
            s2,
            Event::ReadDone(Some(rec(9, 2, false, 4))),
            now,
            0,
        );
        match c {
            Command::SleepUntil(t) => {
                assert!(t <= 121 && t > now, "{t}");
                now = t;
            }
            other => panic!("{other:?}"),
        }
        s = s3;
    }
}

#[test]
fn a_poll_recognises_the_attempts_own_pending_write() {
    let cfg = Config { poll: 20, ..CFG };
    let (s, _) = step(
        cfg,
        ME,
        State::Idle,
        Event::Acquire { deadline: 1000 },
        0,
        0,
    );
    let (s, _) = step(cfg, ME, s, Event::ReadDone(Some(rec(9, 1, false, 3))), 0, 0);
    // Past the lease, write at 100; the outcome is Unknown.
    let (s, c) = step(cfg, ME, s, Event::Wake, 100, 55);
    assert!(matches!(
        c,
        Command::Cas {
            expect: Some(1),
            ..
        }
    ));
    let (s, c) = step(cfg, ME, s, Event::CasUnknown, 110, 0);
    assert_eq!(c, Command::Read);
    // The resolving read does not show it yet: it stays pending.
    let (s, _) = step(
        cfg,
        ME,
        s,
        Event::ReadDone(Some(rec(9, 1, false, 3))),
        111,
        0,
    );
    let (s, c) = step(cfg, ME, s, Event::Wake, 131, 0);
    assert_eq!(c, Command::Read);
    // It landed meanwhile; the poll sees it. The lock is ours, dated from
    // the write's send time.
    let (s, c) = step(
        cfg,
        ME,
        s,
        Event::ReadDone(Some(rec(ME, 2, false, 55))),
        132,
        0,
    );
    assert_eq!(c, Command::Acquired { fence: 2 });
    assert_eq!(
        s,
        State::Holding {
            fence: 2,
            version: 2,
            lease_start: 100,
            pending: None
        }
    );
}
