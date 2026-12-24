module

public import Std.Tactic.BVDecide.LRAT.Checker
public import Std.Tactic.BVDecide.LRAT.Parser
public import Std.Tactic.BVDecide.LRAT.Internal.Add
public import Std.Tactic.BVDecide.LRAT.Internal.Delete
public import Std.Tactic.BVDecide.LRAT.Internal.Rup
public import Std.Tactic.BVDecide.LRAT.Internal.Empty
public import Std.Tactic.BVDecide.LRAT.Internal.Rat

@[expose] public section

namespace AndNet.StreamingLRAT

open Std.Sat Std.Tactic.BVDecide.LRAT
open Std.Tactic.BVDecide.LRAT.Internal (State)

def clauseOfInts (lits : Array Int) : CNF.Clause Nat :=
  .ofLiterals <| lits.toList.filterMap fun i =>
    if i > 0 then some (i.natAbs - 1, true)
    else if i < 0 then some (i.natAbs - 1, false)
    else none

/-- A checked action either leaves a state whose unsatisfiability implies that
of the previous state, or establishes unsatisfiability directly. -/
inductive StepResult (state : State) where
  | invalid
  | proved (sound : state.toCNF.Unsat)
  | next (newState : State) (sound : newState.toCNF.Unsat → state.toCNF.Unsat)

def step (state : State) (action : IntAction) : StepResult state :=
  match action with
  | .addEmpty _ hints =>
    if h : state.checkEmpty hints then
      .proved (CNF.unsat_of_entails_clause_unsat (c := .empty) (h1 := by simp)
        (State.entails_clause_empty_of_checkEmpty h))
    else .invalid
  | .addRup _ c hints =>
    let clause := clauseOfInts c
    if h : state.checkRup clause hints then
      .next (state.add clause) (fun unsat =>
        CNF.unsat_of_entails_unsat (h1 := unsat)
          (State.entails_add_of_entails_clause (State.entails_clause_of_checkRup h)))
    else .invalid
  | .addRat _ c pivot hints ratHints =>
    let clause := clauseOfInts c
    if h : state.checkRat clause ⟨pivot.1 - 1, pivot.2⟩ hints ratHints then
      .next (state.add clause) (fun unsat => by
        apply CNF.unsat_of_forall_exists
        intro a ha
        apply State.unsat_of_unsat_of_checkRat h ha
        exact unsat)
    else .invalid
  | .del ids =>
    .next (state.deleteMany ids) (fun unsat =>
      CNF.unsat_of_entails_unsat (h1 := unsat) State.entails_deleteMany)

/-- Each successful streaming result carries a proof about the original CNF. -/
inductive Result (formula : CNF Nat) where
  | invalid (actions : Nat)
  | proved (actions : Nat) (sound : formula.Unsat)
  | running (actions : Nat) (state : State) (sound : state.toCNF.Unsat → formula.Unsat)

def initial (formula : CNF Nat) : Result formula :=
  .running 0 (.ofCNF formula) (by simp)

def advance (input : Result formula) (action : IntAction) : Result formula :=
  match input with
  | .running count state sound =>
    match step state action with
    | .invalid => .invalid (count + 1)
    | .proved unsat => .proved (count + 1) (sound unsat)
    | .next nextState nextSound =>
      .running (count + 1) nextState (fun unsat => sound (nextSound unsat))
  | other => other

def checkActions (input : Result formula) (actions : Array IntAction) : Result formula :=
  actions.foldl advance input

/-- Binary LRAT has two zero terminators per add action and one per deletion.
Retain a partial final action for the next input block. -/
def completePrefix (data : ByteArray) : Nat := Id.run do
  let mut remaining := 0
  let mut complete := 0
  for i in [:data.size] do
    let byte := data[i]!
    if remaining == 0 then
      remaining := if byte == 'a'.toUInt8 then 2 else 1
    else if byte == 0 then
      remaining := remaining - 1
      if remaining == 0 then complete := i + 1
  return complete

/-- Parse complete binary action blocks using Lean's own LRAT parser.
The only successful constructor carries an unsatisfiability proof. -/
def checkFile (formula : CNF Nat) (path : System.FilePath) : IO (Result formula) := do
  let file ← IO.FS.Handle.mk path .read
  let mut remainder := ByteArray.empty
  let mut result := initial formula
  repeat
    let block ← file.read (1024 * 1024)
    if block.isEmpty then
      if !remainder.isEmpty then throw (IO.userError "Truncated LRAT action")
      return result
    let data := remainder ++ block
    let endPos := completePrefix data
    if endPos == 0 then
      remainder := data
    else
      let complete := data.extract 0 endPos
      remainder := data.extract endPos data.size
      let actions ← match Parser.Binary.parseActions.run complete with
        | .ok actions => pure actions
        | .error message => throw (IO.userError message)
      result := checkActions result actions
      match result with
      | .running .. => pure ()
      | _ => return result
  return result

/-- Use streaming binary verification and retain support for textual certificates. -/
def checkCertificate (formula : CNF Nat) (path : System.FilePath) : IO (Result formula) := do
  -- An empty input clause already establishes unsatisfiability. Some solvers
  -- emit no LRAT actions when they encounter this during DIMACS parsing.
  if h : (CNF.Clause.empty : CNF.Clause Nat) ∈ formula.clauses then
    return .proved 0 (CNF.unsat_of_mem_unsat (CNF.Internal.mem_iff.mpr h) CNF.Clause.unsat_empty)
  let file ← IO.FS.Handle.mk path .read
  let first ← file.read 1
  if first[0]? == some 'a'.toUInt8 || first[0]? == some 'd'.toUInt8 then
    checkFile formula path
  else
    let proof ← loadLRATProof path
    return checkActions (initial formula) proof

#print axioms step
#print axioms advance

end AndNet.StreamingLRAT
