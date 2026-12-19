module

public import FiniteDecision
public import MinimalEncoding
public import FaceEncoding

@[expose] public section

namespace AndNet

/-- A Lean-native formula for a minimum counterexample, using cycles up to a
    specified length and a bounded positive-reachability expression. -/
def minimumNumberedFormula (n maxCycle fuel faceDepth : Nat) : Std.Sat.CNF Nat :=
  numberFormula (compileAssertions (minimalAssertions (List.finRange n) (finiteStates n) (boundedCycles n maxCycle) fuel ++
    finiteFaceAssertions n faceDepth))

theorem minimum_lrat_sound (n maxCycle fuel faceDepth : Nat) (proof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (checked : Std.Tactic.BVDecide.LRAT.check proof (minimumNumberedFormula n maxCycle fuel faceDepth) = true)
    (smaller : ∀ m, m < n → ∀ G : Network (Fin m), NoDerivativeNegativeCycle G → ∃ x, fixed G x)
    (G : Network (Fin n)) (noCycle : NoDerivativeNegativeCycle G) : ∃ x, fixed G x := by
  have unsat := Std.Tactic.BVDecide.LRAT.check_sound proof (minimumNumberedFormula n maxCycle fuel faceDepth) checked
  exact minimal_formula_sound_with_extra n (finiteStates n) (boundedCycles n maxCycle) fuel (boundedCycles_valid n maxCycle)
    smaller (finiteFaceAssertions n faceDepth) (fun H noCycle => finite_face_assertions_valid H faceDepth noCycle smaller)
    ((numberFormula_unsat_iff _).mp unsat) G noCycle

def minimumMain (args : List String) : IO UInt32 := do
  let args := match args with
    | ["--check", dimension, maxCycle, fuel, path] => ["--check", dimension, maxCycle, fuel, "0", path]
    | [dimension, maxCycle, fuel, path] => [dimension, maxCycle, fuel, "0", path]
    | rest => rest
  match args with
  | ["--check", dimension, maxCycle, fuel, faceDepth, path] =>
    let some n := dimension.toNat? | throw (IO.userError "Expected dimension")
    let some k := maxCycle.toNat? | throw (IO.userError "Expected maximum cycle length")
    let some depth := fuel.toNat? | throw (IO.userError "Expected positive reachability depth")
    let some faces := faceDepth.toNat? | throw (IO.userError "Expected face depth")
    let formula := minimumNumberedFormula n k depth faces
    let proof ← Std.Tactic.BVDecide.LRAT.loadLRATProof path
    if Std.Tactic.BVDecide.LRAT.check proof formula then
      IO.println s!"Minimum formal formula LRAT verified ({formula.clauses.size} clauses, {proof.size} actions)"
      return 0
    IO.eprintln "LRAT verification failed"
    return 1
  | [dimension, maxCycle, fuel, faceDepth, path] =>
    let some n := dimension.toNat? | throw (IO.userError "Expected dimension")
    let some k := maxCycle.toNat? | throw (IO.userError "Expected maximum cycle length")
    let some depth := fuel.toNat? | throw (IO.userError "Expected positive reachability depth")
    let some faces := faceDepth.toNat? | throw (IO.userError "Expected face depth")
    let formula := minimumNumberedFormula n k depth faces
    exportDIMACS formula path
    IO.println s!"{n}: {formula.numLiterals} variables, {formula.clauses.size} clauses"
    return 0
  | _ =>
    IO.eprintln "Usage: minimum_decision DIMENSION MAX_CYCLE REACH_DEPTH [FACE_DEPTH] OUTPUT.cnf or minimum_decision --check DIMENSION MAX_CYCLE REACH_DEPTH [FACE_DEPTH] PROOF.lrat"
    return 2

#print axioms minimum_lrat_sound

end AndNet

def main (args : List String) : IO UInt32 := AndNet.minimumMain args
