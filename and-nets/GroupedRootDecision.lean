module

public import GroupedRootOrdering

@[expose] public section

namespace AndNet

def groupedRootMain (args : List String) : IO UInt32 := do
  let checkOnly := args.head? == some "--check"
  let mapOnly := args.head? == some "--map"
  let rest := if checkOnly || mapOnly then args.drop 1 else args
  let activation := rest.head? == some "--activation"
  let rest := if activation then rest.drop 1 else rest
  let sourceMask := rest.head? == some "--source-second-cut-mask"
  let pairMask := rest.head? == some "--pair-second-cut-mask"
  let secondMask := rest.head? == some "--second-cut-mask" || pairMask || sourceMask
  let structuralMask := rest.head? == some "--structural-cut-mask" || secondMask
  let structuralCut := rest.head? == some "--structural-cut" || structuralMask
  let cutSplit := rest.head? == some "--cut" || structuralCut
  let degreeMask := rest.head? == some "--degree-mask" || structuralMask
  let degreeSplit := rest.head? == some "--degree-split" || degreeMask
  let split ← if rest.head? == some "--split" || degreeSplit || cutSplit then do
    let some mask := rest[1]?.bind String.toNat? | throw (IO.userError "Expected root split mask")
    if !degreeSplit && !cutSplit && mask ≥ 4 then throw (IO.userError "Root split mask must be below four")
    pure (some mask)
  else pure none
  let mask ← if degreeMask then do
    let some mask := rest[2]?.bind String.toNat? | throw (IO.userError "Expected root split mask")
    if mask ≥ 4 then throw (IO.userError "Root split mask must be below four")
    pure (some mask)
  else pure none
  if activation && split.isSome then throw (IO.userError "Activation encoding cannot be combined with a split")
  let second ← if secondMask then do
    let some value := rest[3]?.bind String.toNat? | throw (IO.userError "Expected second-target split mask")
    if value ≥ 4 then throw (IO.userError "Second-target split mask must be below four")
    pure (some value)
  else pure none
  let shared ← if pairMask then do
    let some value := rest[4]?.bind String.toNat? | throw (IO.userError "Expected parent-pair binary mask")
    if value ≥ 2 then throw (IO.userError "Parent-pair mask must be zero or one")
    pure (some (value == 1))
  else pure none
  let source ← if sourceMask then do
    let some value := rest[4]?.bind String.toNat? | throw (IO.userError "Expected second-target source")
    pure (some value)
  else pure none
  let rest := if pairMask || sourceMask then rest.drop 5 else if secondMask then rest.drop 4 else if degreeMask then rest.drop 3 else if split.isSome then rest.drop 2 else rest
  match rest with
  | [dimension, rootCount, maxCycle, fuel, faces, path] =>
    let some n := dimension.toNat? | throw (IO.userError "Expected dimension")
    let some roots := rootCount.toNat? | throw (IO.userError "Expected root count")
    let some k := maxCycle.toNat? | throw (IO.userError "Expected maximum cycle length")
    let some depth := fuel.toNat? | throw (IO.userError "Expected reachability depth")
    let some faceDepth := faces.toNat? | throw (IO.userError "Expected face depth")
    if (degreeSplit || cutSplit) && split.any (fun d => decide (roots < d)) then
      throw (IO.userError "First target input degree exceeds root count")
    if sourceMask && (source.any (fun s => decide (roots+1 < s)) || second != some 0) then
      throw (IO.userError "Expected source at most roots+1 and second-target mask zero")
    let assertions := match split with
      | some value => match mask with
        | some m => match second with
          | some sub => match source,shared with
            | some source, _ => groupedRootSecondSourceAssertions n roots k depth faceDepth value m source
            | none, some shared => groupedRootSecondPairAssertions n roots k depth faceDepth value m sub shared
            | none, none => groupedRootSecondMaskAssertions n roots k depth faceDepth value m sub
          | none => if structuralMask then groupedRootStructuralCutMaskAssertions n roots k depth faceDepth value m
            else groupedRootDegreeMaskAssertions n roots k depth faceDepth value m
        | none => if structuralCut then groupedRootStructuralCutAssertions n roots k depth faceDepth value
          else if cutSplit then groupedRootCutAssertions n roots k depth faceDepth value
          else if degreeSplit then groupedRootDegreeSplitAssertions n roots k depth faceDepth value
          else groupedRootSplitAssertions n roots k depth faceDepth value
      | none => if activation then groupedRootActivationAssertions n roots k depth faceDepth
        else groupedRootAssertions n roots k depth faceDepth
    let raw := compileNaryAssertions assertions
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
    IO.eprintln "Usage: grouped_root_decision [--check|--map] [--activation|--split MASK|--degree-split DEGREE|--degree-mask DEGREE MASK|--cut CUT|--structural-cut CUT|--structural-cut-mask CUT MASK|--second-cut-mask CUT MASK SECOND|--pair-second-cut-mask CUT MASK SECOND BIT|--source-second-cut-mask CUT MASK 0 SOURCE] DIMENSION ROOTS MAX_CYCLE REACH_DEPTH FACES FILE"
    return 2

end AndNet

def main (args : List String) : IO UInt32 := AndNet.groupedRootMain args
