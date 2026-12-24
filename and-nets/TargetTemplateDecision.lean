module

public import TwoTargetTemplates

@[expose] public section

namespace AndNet

def targetTemplateMain (args : List String) : IO UInt32 := do
  let checkOnly := args.head? == some "--check"
  let mapOnly := args.head? == some "--map"
  let rest := if checkOnly || mapOnly then args.drop 1 else args
  match rest with
  | [dimension, firstArg, secondArg, thirdArg, maxCycle, fuel, faces, path] =>
    let some n := dimension.toNat? | throw (IO.userError "Expected dimension")
    let some first := firstArg.toNat? | throw (IO.userError "Expected first template cut")
    let some second := secondArg.toNat? | throw (IO.userError "Expected second template cut")
    let some third := thirdArg.toNat? | throw (IO.userError "Expected third template cut")
    let some k := maxCycle.toNat? | throw (IO.userError "Expected maximum cycle length")
    let some depth := fuel.toNat? | throw (IO.userError "Expected reachability depth")
    let some faceDepth := faces.toNat? | throw (IO.userError "Expected face depth")
    if !(decide (2 ≤ first ∧ first+2 ≤ second ∧ second+2 ≤ third ∧ third ≤ n)) then
      throw (IO.userError "Invalid two-target template cuts")
    let template : TargetTemplate := ⟨first,second,third⟩
    let raw := compileNaryAssertions (targetTemplateAssertions n k depth faceDepth template)
    if mapOnly then
      exportNetworkMap n raw path
      return 0
    let formula := numberFormula raw
    if checkOnly then
      if let .proved count _ ← StreamingLRAT.checkCertificate formula path then
        IO.println s!"Two-target template formal formula LRAT verified ({formula.clauses.size} clauses, {count} actions)"
        return 0
      IO.eprintln "LRAT verification failed"
      return 1
    exportDIMACS formula path
    IO.println s!"{formula.numLiterals} variables, {formula.clauses.size} clauses"
    return 0
  | _ =>
    IO.eprintln "Usage: target_template_decision [--check|--map] DIMENSION FIRST SECOND THIRD MAX_CYCLE REACH_DEPTH FACES FILE"
    return 2

end AndNet

def main (args : List String) : IO UInt32 := AndNet.targetTemplateMain args
