module

public import StreamingLRAT

@[expose] public section

open Std.Sat

/-- Read line-oriented DIMACS without retaining a second copy of the file. -/
def loadExternalCNF (path : System.FilePath) : IO (CNF Nat) := do
  let handle ← IO.FS.Handle.mk path .read
  let mut clauses : Array (CNF.Clause Nat) := #[]
  let mut expected : Option Nat := none
  let mut variables : Nat := 0
  repeat
    let line ← handle.getLine
    if line.isEmpty then break
    let tokens := (line.trimAscii.toString.splitOn " ").filter (· != "")
    match tokens with
    | [] => pure ()
    | "c" :: _ => pure ()
    | ["p", "cnf", vars, count] =>
      if expected.isSome then throw (IO.userError "Duplicate DIMACS header")
      match vars.toNat?, count.toNat? with
      | some v, some c => variables := v; expected := some c
      | _, _ => throw (IO.userError "Invalid DIMACS header")
    | _ =>
      if expected.isNone then throw (IO.userError "Missing DIMACS header")
      let mut literals : List (Nat × Bool) := []
      let mut ended := false
      for token in tokens do
        let some i := token.toInt? | throw (IO.userError "Invalid DIMACS literal")
        if ended then throw (IO.userError "Literal after terminator")
        if i == 0 then ended := true
        else
          if i.natAbs > variables then throw (IO.userError "Variable exceeds header")
          literals := (i.natAbs - 1, i > 0) :: literals
      if !ended then throw (IO.userError "Missing clause terminator")
      clauses := clauses.push (CNF.Clause.ofLiterals literals.reverse)
  if expected != some clauses.size then throw (IO.userError "Clause count mismatch")
  return ⟨clauses⟩

def main (args : List String) : IO UInt32 := do
  match args with
  | [cnfPath,proofPath] =>
    let formula ← loadExternalCNF cnfPath
    if let .proved actions _ ← AndNet.StreamingLRAT.checkCertificate formula proofPath then
      IO.println s!"LRAT certificate verified ({formula.clauses.size} clauses, {actions} actions)"
      return 0
    IO.eprintln "LRAT verification failed"
    return 1
  | _ =>
    IO.eprintln "Usage: external_lrat DIMACS_FILE LRAT_FILE"
    return 2
