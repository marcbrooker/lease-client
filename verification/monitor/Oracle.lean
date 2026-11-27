/-
The Veil oracle: the protocol model's own transitions, as a native program
that a simulation monitor drives over a pipe.

`Models.LockClient.MonitorModel` is verification/veil/LockClient/Protocol.lean
up to `#gen_spec`, followed by `#gen_executable`
(scripts/build-veil-oracle.sh writes it). `#gen_executable` is what
`#model_check compiled` runs: it extracts each action into executable code,
and the transitions below are those, at clients `Fin 3`. This file adds no
semantics of its own. It executes labels on a current state and prints the
state.

Protocol, one line in and one line out:

  init <holdMax> <waitMin>   start from the initial state with sOwner = 0
  run <label>[;<label>...]   execute the labels in order; commit if all succeed
  peek <label>[;<label>...]  the same without committing
  tick <k>                   k `tick` actions
  quit

A label is an action name and, except for `tick`, a client index: `poll 1`.
Answers are `S <state>` (the state after the labels) or `F <i> <why>`, where
`i` is the index of the first label that did not execute and `why` is
`disabled` (no successor: a `require` failed), `assert` (an assertion
failed) or `nondet` (more than one successor; the model has none, so this
would be a bug here). On `F` the current state is unchanged.

The state is printed as space-separated fields: the globals in the order of
`globals` below, then each client's fields in the order of `perClient`.
-/
module

public import Models.LockClient.MonitorModel
meta import Veil

set_option compiler.postponeCompile false

open Veil LockProtocol

namespace LockMonitor

abbrev N : Nat := 3
abbrev Cl := Fin N
abbrev Th := Theory Cl ph_IndT slot_IndT wk_IndT
abbrev St := State (FieldConcreteType Cl ph_IndT slot_IndT wk_IndT)
abbrev Lb := Label Cl ph_IndT slot_IndT wk_IndT

instance : LogSwitch := ⟨false⟩

/-- The theory the Rust core implements (`LockRefinement.Good`): every design
flag on, `waitMin` the lease and `holdMax` the hold window. The bounds are
out of reach of a 60 s simulation. SDK retries are off: the simulation's
store does not retry. -/
def mkTheory (holdMax waitMin : Nat) : Th :=
  { holdMax, waitMin, maxTime := 1000000000000, maxVer := 1000000000000000,
    maxNonce := 1000000000000000, stampAtSend := true, waitFromReceive := true,
    resolveByWriter := true, checkWriterOnConflict := true, fencedLocksRow := true,
    sdkRetries := false, fencing := true, witness := false, checkMutex := true }

def sys (th : Th) := enumerableTransitionSystem Cl ph_IndT slot_IndT wk_IndT th

/-- The transitions of label `l` alone, by the dispatcher the model checker's
`enumerableTransitionSystem` uses for every label. -/
def transOf (th : Th) (s : St) (l : Lb) : Transitions Lb Int St :=
  Veil.Extract.transitionsOfLabelsRev (NextAct.extracted Th St Cl ph_IndT slot_IndT wk_IndT)
    (fun l _ => l) th s [l] ⟨[], []⟩

inductive Why | disabled | assert | nondet

def Why.str : Why → String
  | .disabled => "disabled"
  | .assert => "assert"
  | .nondet => "nondet"

def step1 (th : Th) (s : St) (l : Lb) : Except Why St :=
  let t := transOf th s l
  match t.successes with
  | [(_, s')] => if t.failures.isEmpty then .ok s' else .error .nondet
  | [] => if t.failures.isEmpty then .error .disabled else .error .assert
  | _ => .error .nondet

def stepAll (th : Th) (s : St) : List Lb → Nat → Except (Nat × Why) St
  | [], _ => .ok s
  | l :: ls, i => match step1 th s l with
    | .ok s' => stepAll th s' ls (i + 1)
    | .error w => .error (i, w)

def ticks (th : Th) (s : St) : Nat → Nat → Except (Nat × Why) St
  | 0, _ => .ok s
  | k + 1, i => match step1 th s .tick with
    | .ok s' => ticks th s' k (i + 1)
    | .error w => .error (i, w)

def client? (s : String) : Option Cl :=
  match s.toNat? with
  | some i => if h : i < N then some ⟨i, h⟩ else none
  | none => none

def label? (w : String) : Option Lb :=
  match (w.splitOn " ").filter (· ≠ "") with
  | ["tick"] => some .tick
  | [n, c] => do
    let c ← client? c
    match n with
    | "storeApply" => some (.storeApply c)
    | "sdkRetry" => some (.sdkRetry c)
    | "applyZombie" => some (.applyZombie c)
    | "storeRead" => some (.storeRead c)
    | "startAcquire" => some (.startAcquire c)
    | "recvAcquireRead" => some (.recvAcquireRead c)
    | "retryRead" => some (.retryRead c)
    | "poll" => some (.poll c)
    | "sendAcquire" => some (.sendAcquire c)
    | "recvAcquire" => some (.recvAcquire c)
    | "acquireTimeout" => some (.acquireTimeout c)
    | "recvAcquireResolve" => some (.recvAcquireResolve c)
    | "giveUp" => some (.giveUp c)
    | "sendHeartbeat" => some (.sendHeartbeat c)
    | "recvHeartbeat" => some (.recvHeartbeat c)
    | "heartbeatTimeout" => some (.heartbeatTimeout c)
    | "recvHeartbeatResolve" => some (.recvHeartbeatResolve c)
    | "sendRelease" => some (.sendRelease c)
    | "finishRelease" => some (.finishRelease c)
    | "crash" => some (.crash c)
    | "fencedBegin" => some (.fencedBegin c)
    | "fencedCommit" => some (.fencedCommit c)
    | _ => none
  | _ => none

/-! ## Printing a state -/

def b (x : Bool) : String := if x then "1" else "0"

/-- An enum value by its constructor name. -/
def enumStr {α} [Repr α] (x : α) : String :=
  ((reprStr x).splitOn ".").getLast!

def nat (m : Std.ExtTreeMap Cl Nat compare) (c : Cl) : String := toString (m.getD c 0)
def mem (m : Std.ExtTreeSet Cl compare) (c : Cl) : String := b (m.contains c)
def en {α} [Repr α] [Inhabited α] (m : Std.ExtTreeMap Cl α compare) (c : Cl) : String :=
  enumStr (m.getD c default)

def globals (s : St) : List String :=
  [toString s.now, toString s.sOwner.val, toString s.sFence, toString s.sVer, b s.sRel,
   toString s.sWriter, toString s.nonceCtr, toString s.resFence, b s.resBad,
   b s.fenceDecreased, b s.lostWrongly]

def perClient (s : St) (c : Cl) : List String :=
  [en s.phase c, mem s.holds c, nat s.stamp c, nat s.myFence c, nat s.myVer c,
   mem s.obsValid c, nat s.obsVer c, mem s.obsRel c, nat s.obsTime c,
   mem s.pendValid c, nat s.pendNonce c, nat s.pendSend c,
   en s.rq c, en s.rqKind c, nat s.rqExpect c, nat s.rqFence c, nat s.rqSend c, nat s.rqNonce c,
   mem s.rsOk c, mem s.rsMine c, nat s.rsFence c, nat s.rsVer c, mem s.rsRel c, nat s.rsWriter c,
   mem s.zb c, en s.zbKind c, nat s.zbExpect c, nat s.zbFence c, nat s.zbNonce c,
   en s.rd c, nat s.rdSend c, mem s.rdMine c, nat s.rdFence c, nat s.rdVer c, mem s.rdRel c,
   nat s.rdWriter c, mem s.fb c, nat s.fbFence c]

def ser (s : St) : String :=
  " ".intercalate (globals s ++ (List.finRange N).flatMap (perClient s))

/-! ## The loop -/

def answer (r : Except (Nat × Why) St) : String :=
  match r with
  | .ok s => "S " ++ ser s
  | .error (i, w) => s!"F {i} {w.str}"

partial def loop (stdin stdout : IO.FS.Stream) (th : Th) (cur : St) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let line := line.trimAscii.toString
  let (cmd, rest) := match line.splitOn " " with
    | c :: r => (c, " ".intercalate r)
    | [] => ("", "")
  let reply (s : String) : IO Unit := do stdout.putStrLn s; stdout.flush
  let labels := (rest.splitOn ";").map label?
  match cmd with
  | "quit" => return
  | "init" =>
    match (rest.splitOn " ").map String.toNat? with
    | [some h, some w] =>
      let th := mkTheory h w
      let inits := (sys th).initStates
      match inits.find? (fun s => s.sOwner.val == 0) with
      | some s => reply ("S " ++ ser s); loop stdin stdout th s
      | none => reply "F 0 disabled"; loop stdin stdout th cur
    | _ => reply "E bad init"; loop stdin stdout th cur
  | "tick" =>
    match rest.toNat? with
    | some k =>
      let r := ticks th cur k 0
      reply (answer r)
      loop stdin stdout th (match r with | .ok s => s | .error _ => cur)
    | none => reply "E bad tick"; loop stdin stdout th cur
  | "run" | "peek" =>
    if labels.all Option.isSome then
      let r := stepAll th cur (labels.filterMap id) 0
      reply (answer r)
      let next := if cmd == "run" then (match r with | .ok s => s | .error _ => cur) else cur
      loop stdin stdout th next
    else
      reply s!"E bad label in {rest}"; loop stdin stdout th cur
  | _ => reply s!"E unknown command {cmd}"; loop stdin stdout th cur

def oracleMain (_args : List String) : IO UInt32 := do
  let th := mkTheory 0 0
  let s := ((sys th).initStates.head?).getD default
  loop (← IO.getStdin) (← IO.getStdout) th s
  return 0

end LockMonitor

/-! ## Build the binary

The same steps as Veil's `#model_check compiled` (`generateCCode` and
`compileModel` in Veil/Frontend/DSL/Module/Util/ExecutionWorkflow.lean): emit
C for `main` from this environment, then link it with the native code of the
imported modules by Veil's `veilModelCheckBuild` Lake script. The output
directory comes from `LOCK_MONITOR_BUILD`. -/

open Lean Elab Command Term Meta in
run_cmd do
  let some dir ← IO.getEnv "LOCK_MONITOR_BUILD" | logInfo "LOCK_MONITOR_BUILD unset: not building"
  liftCoreM Veil.ModelChecker.Compilation.compileRuntimeInitializers
  liftTermElabM <| Term.withoutErrToSorry <| withOptions (·.setBool `compiler.postponeCompile false) do
    let e ← Term.elabTerm (← `(fun (args : List String) => LockMonitor.oracleMain args)) none
    Term.synthesizeSyntheticMVarsNoPostponing
    discard <| Veil.addVeilDefinition `main (← instantiateMVars e) (addNamespace := false)
  let c ← liftCoreM <| Veil.ModelChecker.Compilation.emitCWithRuntimeInitializers `main
  let imports ← liftCoreM <| Veil.ModelChecker.Compilation.executionImports (← getEnv)
  let dir : System.FilePath := dir
  Veil.ModelChecker.Compilation.writeBuildInputs dir c imports
  let lake ← Veil.ModelChecker.Compilation.getLakeExecutable
  let src := (← IO.currentDir) / "Models" / "LockClient" / "Oracle.lean"
  let out ← IO.Process.output
    { cmd := lake.toString, args := #["script", "run", "veilModelCheckBuild", src.toString, dir.toString] }
  if out.exitCode != 0 then
    throwError "oracle build failed:\n{out.stdout}\n{out.stderr}"
  logInfo m!"built {dir / "ModelCheckerMain"}"
