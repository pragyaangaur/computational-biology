module

public import GroupedRootOrdering

@[expose] public section

namespace AndNet

def groupedRootMain (args : List String) : IO UInt32 := do
  let checkOnly := args.head? == some "--check"
  let mapOnly := args.head? == some "--map"
  let rest := if checkOnly || mapOnly then args.drop 1 else args
  match rest with
  | [dimension, rootCount, maxCycle, fuel, faces, path] =>
    let some n := dimension.toNat? | throw (IO.userError "Expected dimension")
    let some roots := rootCount.toNat? | throw (IO.userError "Expected root count")
    let some k := maxCycle.toNat? | throw (IO.userError "Expected maximum cycle length")
    let some depth := fuel.toNat? | throw (IO.userError "Expected reachability depth")
    let some faceDepth := faces.toNat? | throw (IO.userError "Expected face depth")
    let raw := compileNaryAssertions (groupedRootAssertions n roots k depth faceDepth)
    if mapOnly then
      exportNetworkMap n raw path
      return 0
    let formula := numberFormula raw
    if checkOnly then
      if let .proved count _ ← StreamingLRAT.checkCertificate formula path then
        IO.println s!"Grouped root partition formal formula LRAT verified ({formula.clauses.size} clauses, {count} actions)"
        return 0
      IO.eprintln "LRAT verification failed"
      return 1
    exportDIMACS formula path
    IO.println s!"{formula.numLiterals} variables, {formula.clauses.size} clauses"
    return 0
  | _ =>
    IO.eprintln "Usage: grouped_root_decision [--check|--map] DIMENSION ROOTS MAX_CYCLE REACH_DEPTH FACES FILE"
    return 2

end AndNet

def main (args : List String) : IO UInt32 := AndNet.groupedRootMain args
