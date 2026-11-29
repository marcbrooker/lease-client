/-
Tactics for the hand proof of the P1 and P5 invariant.

Each preservation proof splits `P1Inv th s'` into its clauses
(`p1_split`). A clause whose fields the action leaves alone is the same
clause of the old state, up to definitional unfolding of the new state's
record, and `p1_split` closes it with that clause (`exact hp.<clause>`).
The goals it leaves are the clauses the action can affect, each tagged with
its clause name.
-/
import LockRefinement.P1.Lemmas

open Lean Elab Tactic Meta

register_option p1.record : Bool := {
  defValue := false
  descr := "log the pass `p1_auto` used for each goal, as a `plan` string"
}

register_option p1.debug : Bool := {
  defValue := false
  descr := "log why `p1_auto` leaves each goal"
}

namespace LockRefinement

/-- `p1_split hp` splits a goal `P1Inv th s'` (or `Base th s'`) into its
clauses, and closes each clause `c` that `hp.c` proves as it stands. -/
elab "p1_split " hp:ident : tactic => do
  let g ← getMainGoal
  let some sname := (← whnfR (← g.getType)).getAppFn.constName?
    | throwError "p1_split: goal is not a clause structure"
  let fields := getStructureFields (← getEnv) sname
  let goals ← g.constructor
  unless goals.length == fields.size do
    throwError "p1_split: {goals.length} goals for {fields.size} fields"
  let mut rest := []
  for (g, field) in goals.zip fields.toList do
    g.setTag field
    setGoals [g]
    let saved ← saveState
    let ok ← try
        evalTactic (← `(tactic| exact $(mkIdent (hp.getId ++ field))))
        pure true
      catch _ => pure false
    unless ok do
      saved.restore
      rest := rest ++ [g]
  setGoals rest

/-- How many clients a goal quantifies over first: `∀ C D : Client, …` -/
partial def numClientsAux (ty : Expr) (n : Nat) : MetaM Nat := do
  match ← whnfR ty with
  | .forallE nm d b bi =>
    if (← isDefEq d (mkConst ``LockRefinement.Client)) then
      withLocalDecl nm bi d fun x => numClientsAux (b.instantiate1 x) (n + 1)
    else return n
  | _ => return n

def numClients (g : MVarId) : MetaM Nat := g.withContext do numClientsAux (← g.getType) 0

/-- The state fields an expression mentions. -/
def stateFields (e : Expr) : MetaM NameSet := do
  let fields := getStructureFields (← getEnv) ``LockProtocol.State
  let mut out : NameSet := {}
  for c in e.getUsedConstants do
    if c.getPrefix == ``LockProtocol.State && fields.contains (Name.mkSimple c.lastComponentAsString) then
      out := out.insert c
  return out

/-- The clauses of `P1Inv` and `Base`, with the state fields each mentions. -/
def clauseFields : MetaM (Array (Name × Bool × NameSet)) := do
  let env ← getEnv
  let mut out := #[]
  for (sname, inP1) in [(``LockRefinement.P1Inv, true), (``LockRefinement.Base, false)] do
    for f in getStructureFields env sname do
      let some ci := env.find? (sname ++ f) | continue
      out := out.push (f, inP1, ← stateFields ci.type)
  return out

/-- Enum-valued state fields applied to a client (`s.rqKind x`, `s.phase x`,
…) that occur in the goal or its hypotheses, at most `n` of them. -/
def enumAtoms (n : Nat) : TacticM (Array Expr) := withMainContext do
  let enums := [``LockProtocol.ph_IndT, ``LockProtocol.slot_IndT, ``LockProtocol.wk_IndT]
  let mut out : Array Expr := #[]
  let mut tys := #[← instantiateMVars (← getMainTarget)]
  for ld in ← getLCtx do
    unless ld.isImplementationDetail do tys := tys.push (← instantiateMVars ld.type)
  for ty in tys do
    let mut stack := #[ty]
    while h : stack.size > 0 do
      let e := stack.back
      stack := stack.pop
      if e.isApp then
        if let some c := e.getAppFn.constName? then
          if c.getPrefix == ``LockProtocol.State && e.getAppNumArgs == 3 then
            let ety ← whnfR (← inferType e)
            if let some en := ety.getAppFn.constName? then
              if enums.contains en && !(← out.anyM (isDefEq · e)) && !e.hasLooseBVars then
                out := out.push e
      match e with
      | .app f a => stack := stack.push f |>.push a
      | .forallE _ d b _ => stack := stack.push d |>.push b
      | .lam _ d b _ => stack := stack.push d |>.push b
      | .mdata _ b => stack := stack.push b
      | .letE _ t v b _ => stack := stack.push t |>.push v |>.push b
      | _ => pure ()
  return out.extract 0 n

/-- The number of errors in a message log. -/
def errCount (log : MessageLog) : Nat :=
  (log.toList.filter (·.severity == .error)).length

/-- All tuples of length `k` over `xs`. -/
def tuples {α} (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 => xs.flatMap fun x => (tuples xs k).map (x :: ·)

/-- `p1_auto hp` tries to close each remaining clause goal: it introduces
the clause's clients, gives the same clause of the old state at them
(`hold`), reduces the new state's record, splits on each `if` (whether a
client is the acting one), and finishes with `simp_all` and `omega`. Goals
it cannot close are left unchanged; with `set_option p1.debug true` it logs
what is left of each.

`p1_auto hp for d [f, g]` also gives clauses `f` and `g` of the old state
(from `hp`, or else from `hb`, the base clauses), at every choice of the
goal's clients and the acting client `d`. A name that is neither is a lemma
of LockRefinement/P1/Lemmas.lean, used as `f hp hb` at those clients. -/
syntax p1Hint := ident " [" ident,* "]"
syntax "p1_auto " ident (" for " ident)? (" [" ident,* "]")? (" *")? (" with " p1Hint,*)? (" plan " str)? : tactic

elab_rules : tactic
  | `(tactic| p1_auto $hp:ident $[for $d?]? $[[$facts?,*]]? $[*%$star?]? $[with $hints?,*]? $[plan $plan?]?) => do
  let mut hintMap : Std.HashMap Name (Array Ident) := {}
  if let some hs := hints? then
    for h in hs.getElems do
      match h with
      | `(p1Hint| $c:ident [$fs,*]) => hintMap := hintMap.insert c.getId fs.getElems
      | _ => throwUnsupportedSyntax
  let facts : Array Ident := match facts? with | some fs => fs.getElems | none => #[]
  let env ← getEnv
  let allClauses ← clauseFields
  let goals ← getGoals
  -- Each pass: which extra clauses (`none`: only the goal's own; `some k`:
  -- clauses mentioning at most `k` fields the goal does not), and how to
  -- finish: 0 `simp_all` and `omega`, 1 `grind`, 2 split the enum-valued
  -- fields first, then `simp_all` and `omega`.
  let passes : List (Option Nat × Nat) :=
    if star?.isSome then [(none, 0), (some 0, 0), (some 0, 2), (some 0, 1), (some 1, 1), (some 1, 2)]
    else [(none, 0), (none, 1), (none, 2)]
  let planChars := (plan?.map (·.getString.toList)).getD []
  if plan?.isSome && planChars.length != goals.length then
    throwError "p1_auto: plan has {planChars.length} entries for {goals.length} goals"
  let mut rest := []
  let mut record := ""
  for (g, gi) in goals.zipIdx do
   let mut msg? : Option MessageData := none
   let mut used := '-'
   let tried : List (Nat × Option Nat × Nat) :=
     match planChars[gi]? with
     | some c =>
       if c == '-' then []
       else if c == '*' then passes.zipIdx.map fun (p, i) => (i, p)
       else [(c.toNat - '0'.toNat, passes[c.toNat - '0'.toNat]!)]
     | none => passes.zipIdx.map fun (p, i) => (i, p)
   for (pi, slack, mode) in tried do
    let useGrind := mode == 1
    let tag ← g.getTag
    let field := tag.eraseMacroScopes.getString!
    let saved ← saveState
    let ok : Option MessageData ← tryCatchRuntimeEx (do
        setGoals [g]
        let k ← numClients g
        let names := (List.range k).toArray.map fun i => mkIdent (Name.mkSimple s!"x{i}")
        if k > 0 then evalTactic (← `(tactic| intro $names*))
        evalTactic (← `(tactic|
          have $(mkIdent `hold) := $(mkIdent (hp.getId ++ Name.mkSimple field)) $names*))
        evalTactic (← `(tactic| (try dsimp only at *)))
        evalTactic (← `(tactic|
          (try simp only [LockRefinement.Fam, LockProtocol.FieldAbstractType] at *)))
        -- Extra clauses, of the old state, at every choice of the goal's
        -- clients and the acting client.
        let pool := names.toList ++ (match d? with | some d => [d] | none => [])
        let mut chosen : Array (Name × Bool) :=
          (facts ++ (hintMap.getD (Name.mkSimple field) #[])).map fun f =>
            (f.getId, (env.contains (``LockRefinement.P1Inv ++ f.getId)))
        if let some slack := slack then
          -- Every clause whose fields all occur in the goal (after the new
          -- state's record is reduced) or in the action's guards.
          let gf ← withMainContext do
            let g ← getMainGoal
            let mut acc ← stateFields (← instantiateMVars (← g.getType))
            for ld in ← getLCtx do
              unless ld.isImplementationDetail do
                acc := acc.append (← stateFields (← instantiateMVars ld.type))
            pure acc
          for (f, inP1, fs) in allClauses do
            if (fs.toList.filter (!gf.contains ·)).length ≤ slack && !chosen.contains (f, inP1) then
              chosen := chosen.push (f, inP1)
        for (f, inP1) in chosen do
          let inBase := env.contains (``LockRefinement.Base ++ f)
          let term ← if inP1 then `($(mkIdent (hp.getId ++ f)))
            else if inBase then `($(mkIdent (`hb ++ f)))
            else `($(mkIdent (`LockRefinement ++ f)) $hp $(mkIdent `hb))
          let ar ← withMainContext do
            let e ← Tactic.elabTerm term none
            numClientsAux (← instantiateMVars (← inferType e)) 0
          for args in tuples pool ar do
            let args := args.toArray
            evalTactic (← `(tactic| have := ($term) $args*))
        evalTactic (← `(tactic|
          (try simp only [LockRefinement.Fam, LockProtocol.FieldAbstractType] at *)))
        evalTactic (← `(tactic| intros))
        evalTactic (← `(tactic| (try simp only [beq_iff_eq, bne_iff_ne, Bool.not_eq_true, Bool.and_eq_true,
          Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.decide_eq_false, beq_eq_false_iff_ne] at *)))
        if useGrind then
          evalTactic (← `(tactic| (try split_ifs at *) <;> (try subst_vars) <;>
            (try simp only [beq_iff_eq, bne_iff_ne, Bool.not_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.decide_eq_false, beq_eq_false_iff_ne] at *)))
        else
          evalTactic (← `(tactic| (try split_ifs at *) <;> (try subst_vars) <;>
            (try simp only [beq_iff_eq, bne_iff_ne, Bool.not_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.decide_eq_false, beq_eq_false_iff_ne] at *)))
          if mode == 2 then
            let mut gs' := []
            for sg in ← getGoals do
              setGoals [sg]
              for e in ← enumAtoms 3 do
                let stx ← withMainContext do Term.exprToSyntax e
                evalTactic (← `(tactic| all_goals (try cases $(mkIdent `hen):ident : $stx)))
              gs' := gs' ++ (← getGoals)
            setGoals gs'
          evalTactic (← `(tactic| all_goals (try simp_all)))
        let mut left := []
        for sg in ← getGoals do
          setGoals [sg]
          let s0 ← saveState
          let closed ← try
              if useGrind then evalTactic (← `(tactic| grind)) else evalTactic (← `(tactic| omega))
              pure true
            catch _ => pure false
          unless closed do
            s0.restore
            left := left ++ [sg]
        setGoals left
        let gs ← getGoals
        if errCount (← Core.getMessageLog) > errCount saved.term.meta.core.messages then
          pure (some m!"{field}: closed with an error")
        else if gs.isEmpty then pure none else
          pure (some m!"{field}: left {gs.length} goals, first:{indentD (← ppGoal gs.head!)}"))
      (fun e => pure (some m!"{field}: {e.toMessageData}"))
    msg? := ok
    if ok.isSome then saved.restore else
      used := Char.ofNat ('0'.toNat + pi)
      break
   record := record.push used
   if tried.isEmpty then msg? := some m!"no pass planned"
   if let some msg := msg? then
      if (← getOptions).getBool `p1.debug then logInfo msg
      rest := rest ++ [g]
  if (← getOptions).getBool `p1.record then logInfo m!"plan \"{record}\""
  setGoals rest

set_option hygiene false in
/-- `p1_invert D tr` inverts the transition `hl : D … s s'` of an action
whose generated relation is `tr`: it leaves one goal per branch of the
action, with the guards as hypotheses and `s'` replaced by the new state's
record. -/
macro "p1_invert " D:ident tr:ident : tactic => `(tactic| (
  unfold $D:ident $tr:ident at hl
  vsimp
  repeat (obtain ⟨_, hl⟩ := hl)
  all_goals (try split_ifs at hl)
  all_goals (try subst hl)))

end LockRefinement
