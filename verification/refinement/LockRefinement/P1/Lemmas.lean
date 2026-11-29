/-
Hand-proved facts for the preservation proofs that `p1_auto` does not find
by itself. Each takes the invariant and the base clauses of one state, so
`p1_auto` can use it like a clause (`p1_auto … with c [lemma]`).
-/
import LockRefinement.P1.Defs

open Veil LockProtocol

namespace LockRefinement

variable {th : VT} {s : VS}

/-- An acquisition by `D` lands on a record that client `X` read as its
own, written by `X`'s tracked request. Then that request was sent a full
wait before now: `D`'s acquisition waited from it (`acq_rq_rq`). `D` is not
`X`: a client with a request in flight has no read outstanding. The read
need not show the current record, except when `X` holds the lock and the
read shows its own version, and that case cannot arise: the record `X`'s
heartbeat wrote is one past the version `X` holds. -/
theorem read_own_gone_rq_acq (hp : P1Inv th s) (hb : Base th s) (D X : Client)
    (hset : th.holdMax < th.waitMin ∧ th.stampAtSend = true ∧ th.waitFromReceive = true ∧
      th.resolveByWriter = true)
    (hrq : s.rq D = .inflight) (hk : s.rqKind D = .acq) (hv : s.sVer = s.rqExpect D)
    (hrd : s.rd X = .answered) (hmine : s.rdMine X = true) (hw : s.rdWriter X = s.rqNonce X)
    (hn : s.rqNonce X ≠ 0) (ho : s.sOwner = X) (hf : s.sFence = s.rdFence X)
    (hsr : s.sRel = false) :
    s.rqSend X + th.waitMin ≤ s.now := by
  have hDX : D ≠ X := by
    rintro rfl
    have := hp.rq_rd_exclusive D (by simp [hrq])
    simp_all
  have hver : s.sVer = s.rdVer X := by
    by_cases hh : s.holds X = true ∧ s.rdVer X = s.myVer X
    · exfalso
      have h1 := hp.read_own_is_rq X ⟨hrd, hmine, hw, hn⟩
      have hph := (hb.holds_iff_holding X).1 hh.1
      have h2 := hp.holding_req_kept X ⟨hph, hn⟩
      simp only [LockRefinement.Fam, LockProtocol.FieldAbstractType] at *
      omega
    · exact hp.read_own_latest X ⟨hrd, hmine, ho, hf, Or.inl ⟨hw, hn⟩, hh⟩
  have hwr : s.sWriter = s.rqNonce X := by
    have := (hp.read_view X hrd hver).2.2
    rw [this, hw]
  have h3 := hp.acq_rq_rq D X hset ⟨hrq, hk, hv.symm, by simp [hsr], ho, hwr, hn⟩
  have h4 := hp.rqsend_le_now D
  simp only [LockRefinement.Fam, LockProtocol.FieldAbstractType] at *
  omega

/-- A late write of client `X` cannot land at the fence of a record that
`X`'s answered read shows as written by a request `X` tracks, unless `X`
holds the lock at that record's version. The read shows the current record
(it is no older than the late write's expected version, which the store is
at), so: a late acquisition would write a fence one past that version; a
late session write of an acquiring, reading or waiting client carries an
older fence (`zb_old_lt_rd`); and a holder's late write expects no newer
version than the one it holds, which is the record's. Idle and releasing
clients have no read outstanding. -/
theorem zombie_on_own_read (hp : P1Inv th s) (hb : Base th s) (X : Client)
    (hz : s.zb X = true) (hv : s.sVer = s.zbExpect X) (hrd : s.rd X = .answered)
    (hmine : s.rdMine X = true)
    (htr : (s.rdWriter X = s.rqNonce X ∧ s.rqNonce X ≠ 0) ∨
      (s.pendValid X = true ∧ s.rdWriter X = s.pendNonce X))
    (hf : s.zbFence X = s.rdFence X) (hnh : ¬(s.holds X = true ∧ s.rdVer X = s.myVer X)) :
    False := by
  have r1 := (hb.read_response X hrd).1
  have r2 := hp.zb_le_rd X ⟨hz, hrd⟩
  by_cases hk : s.zbKind X = .acq
  · have h1 := hb.acquire_zombie X ⟨hz, hk⟩
    have h2 := hp.rd_fence_le_ver X hrd
    simp only [LockRefinement.Fam, LockProtocol.FieldAbstractType] at *
    omega
  · have old : s.phase X = .acquiring ∨ s.phase X = .reading ∨ s.phase X = .waiting →
        False := fun hph => by
      have h1 := hp.zb_old_lt_rd X ⟨hz, hk, hph, hrd, hmine, htr⟩
      simp only [LockRefinement.Fam, LockProtocol.FieldAbstractType] at *
      omega
    cases hph : s.phase X
    · have := (hp.idle_quiet X hph).2.2
      simp_all
    · exact old (Or.inr (Or.inl hph))
    · exact old (Or.inr (Or.inr hph))
    · exact old (Or.inl hph)
    · have hh := (hb.holds_iff_holding X).2 hph
      have h1 := hp.zb_le_my X ⟨hz, hh⟩
      have h2 := (hb.holder_view X hh).1
      apply hnh ⟨hh, ?_⟩
      simp only [LockRefinement.Fam, LockProtocol.FieldAbstractType] at *
      omega
    · have h1 := (hp.releasing_req_kept X hph).1
      have := hp.rq_rd_exclusive X h1
      simp_all

/-- While client `X`'s read shows the current record, written by its tracked
current request, `X` does not hold the lock at the read's version: that
record is one past the version `X`'s heartbeat expected, which is `X`'s. -/
theorem read_rq_not_held (hp : P1Inv th s) (hb : Base th s) (X : Client)
    (hrd : s.rd X = .answered) (hmine : s.rdMine X = true) (hw : s.rdWriter X = s.rqNonce X)
    (hn : s.rqNonce X ≠ 0) : ¬(s.holds X = true ∧ s.rdVer X = s.myVer X) := by
  rintro ⟨hh, hv⟩
  have h1 := hp.read_own_is_rq X ⟨hrd, hmine, hw, hn⟩
  have h2 := hp.holding_req_kept X ⟨(hb.holds_iff_holding X).1 hh, hn⟩
  simp only [LockRefinement.Fam, LockProtocol.FieldAbstractType] at *
  omega

/-- The same for a read showing a record written by `X`'s pending request:
a holder's pending heartbeat writes past the version it holds. -/
theorem read_pend_not_held (hp : P1Inv th s) (X : Client)
    (hrd : s.rd X = .answered) (hmine : s.rdMine X = true) (hpv : s.pendValid X = true)
    (hw : s.rdWriter X = s.pendNonce X) : ¬(s.holds X = true ∧ s.rdVer X = s.myVer X) := by
  rintro ⟨hh, hv⟩
  have := hp.holder_pend_newer_rd X ⟨hh, hpv, hrd, hmine, hw⟩
  simp only [LockRefinement.Fam, LockProtocol.FieldAbstractType] at *
  omega

/-- **`read_own_gone_rq` across a late write landing.** Client `C`'s read
shows the current record, `C`'s, written by its current request. A late
write by `D` lands on it and the record stops being `C`'s session record.
Then `C`'s request was sent a full wait ago: the late write is an
acquisition, which waited that long after the record was written
(`acq_zb_rq`). A late session write lands only on its own client's record
at its own fence, and a release by `C` cannot land on it
(`zombie_on_own_read`). -/
theorem zombie_read_own_gone_rq (hp : P1Inv th s) (hb : Base th s) (D C : Client)
    (hset : th.holdMax < th.waitMin ∧ th.stampAtSend = true ∧ th.waitFromReceive = true ∧
      th.resolveByWriter = true)
    (hz : s.zb D = true) (hv : s.sVer = s.zbExpect D) (hrd : s.rd C = .answered)
    (hmine : s.rdMine C = true) (hw : s.rdWriter C = s.rqNonce C) (hn : s.rqNonce C ≠ 0)
    (ho : s.sOwner = C) (hf : s.sFence = s.rdFence C) (hsr : s.sRel = false)
    (hgone : ¬(D = C ∧ s.zbFence D = s.rdFence C ∧ s.zbKind D ≠ .rel)) :
    s.rqSend C + th.waitMin ≤ s.now := by
  have hnh := read_rq_not_held hp hb C hrd hmine hw hn
  have hver := hp.read_own_latest C ⟨hrd, hmine, ho, hf, Or.inl ⟨hw, hn⟩, hnh⟩
  have hwr := (hp.read_view C hrd hver).2.2
  by_cases hk : s.zbKind D = .acq
  · exact hp.acq_zb_rq D C hset ⟨hz, hk, hv.symm, by simp [hsr], ho, hwr.trans hw, hn⟩
  · have hDC : D = C := (hb.session_zombie_owner D ⟨hz, hk, hv⟩).symm.trans ho
    subst hDC
    have hzf := (hb.session_zombie D ⟨hz, hk⟩).2 hv
    by_cases hr : s.zbKind D = .rel
    · exact (zombie_on_own_read hp hb D hz hv hrd hmine (Or.inl ⟨hw, hn⟩)
        (hzf.symm.trans hf) hnh).elim
    · exact (hgone ⟨rfl, hzf.symm.trans hf, hr⟩).elim

/-- **`read_own_gone_pend` across a late write landing**, as
`zombie_read_own_gone_rq` for a record written by `C`'s pending request. -/
theorem zombie_read_own_gone_pend (hp : P1Inv th s) (hb : Base th s) (D C : Client)
    (hset : th.holdMax < th.waitMin ∧ th.stampAtSend = true ∧ th.waitFromReceive = true ∧
      th.resolveByWriter = true)
    (hz : s.zb D = true) (hv : s.sVer = s.zbExpect D) (hrd : s.rd C = .answered)
    (hmine : s.rdMine C = true) (hpv : s.pendValid C = true) (hw : s.rdWriter C = s.pendNonce C)
    (ho : s.sOwner = C) (hf : s.sFence = s.rdFence C) (hsr : s.sRel = false)
    (hgone : ¬(D = C ∧ s.zbFence D = s.rdFence C ∧ s.zbKind D ≠ .rel)) :
    s.pendSend C + th.waitMin ≤ s.now := by
  have hnh := read_pend_not_held hp C hrd hmine hpv hw
  have hver := hp.read_own_latest C ⟨hrd, hmine, ho, hf, Or.inr ⟨hpv, hw⟩, hnh⟩
  have hwr := (hp.read_view C hrd hver).2.2
  by_cases hk : s.zbKind D = .acq
  · exact hp.acq_zb_pend D C hset ⟨hz, hk, hv.symm, by simp [hsr], ho, hpv, hwr.trans hw⟩
  · have hDC : D = C := (hb.session_zombie_owner D ⟨hz, hk, hv⟩).symm.trans ho
    subst hDC
    have hzf := (hb.session_zombie D ⟨hz, hk⟩).2 hv
    by_cases hr : s.zbKind D = .rel
    · exact (zombie_on_own_read hp hb D hz hv hrd hmine (Or.inr ⟨hpv, hw⟩)
        (hzf.symm.trans hf) hnh).elim
    · exact (hgone ⟨rfl, hzf.symm.trans hf, hr⟩).elim

/-- **`read_own_latest` across a late write landing.** If `C`'s late write
lands on the record `C`'s read shows as its own, the new record has `C`'s
read fence only if `zombie_on_own_read` allows it, which it does not. So a
late write by `C` that lands leaves `C`'s read pointing at an older record
with a different fence or owner, or it is not `C`'s. -/
theorem zombie_read_own_latest (hp : P1Inv th s) (hb : Base th s) (C : Client)
    (hz : s.zb C = true) (hv : s.sVer = s.zbExpect C) (hrd : s.rd C = .answered)
    (hmine : s.rdMine C = true)
    (htr : (s.rdWriter C = s.rqNonce C ∧ s.rqNonce C ≠ 0) ∨
      (s.pendValid C = true ∧ s.rdWriter C = s.pendNonce C))
    (hnh : ¬(s.holds C = true ∧ s.rdVer C = s.myVer C)) : s.zbFence C ≠ s.rdFence C :=
  fun hf => zombie_on_own_read hp hb C hz hv hrd hmine htr hf hnh

/-- A holder's heartbeat was applied, and the store's record names it with
its pending (older) write's nonce. Then that record is newer than the one
the heartbeat wrote: the heartbeat's own record carries the heartbeat's
nonce (`applied_view`), and the pending nonce is older (`pend_lt_rq`). -/
theorem applied_hb_pend_newer (hp : P1Inv th s) (hb : Base th s) (X : Client)
    (hrq : s.rq X = .answered) (hok : s.rsOk X = true) (hpv : s.pendValid X = true)
    (hph : s.phase X = .holding) (ho : s.sOwner = X) (hw : s.sWriter = s.pendNonce X) :
    s.myVer X + 1 < s.sVer := by
  have hn := hp.rq_nonce_pos X (by simp [hrq])
  have h1 := (hb.applied_response X ⟨hrq, hok⟩).1
  have h2 := hp.holding_req_kept X ⟨hph, hn⟩
  have h3 := hp.pend_lt_rq X ⟨hpv, hn⟩
  have h4 := hp.applied_view X ⟨hrq, hok⟩
  by_cases he : s.sVer = s.rqExpect X + 1
  · have := (h4 he).2.1
    simp only [LockRefinement.Fam, LockProtocol.FieldAbstractType] at *
    omega
  · simp only [LockRefinement.Fam, LockProtocol.FieldAbstractType] at *
    omega

end LockRefinement
