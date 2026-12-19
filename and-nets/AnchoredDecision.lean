module

public import FiniteDecision
public import AnchoredEncoding
public import FaceEncoding

@[expose] public section

namespace AndNet

/-- Concrete numbering of the Lean-native anchored formula. -/
def anchoredNumberedFormula (p : AnchorParameters n) (maxCycle fuel faceDepth : Nat) : Std.Sat.CNF Nat :=
  numberFormula (compileAssertions (anchoredExpressions p (finiteStates n) (boundedCycles n maxCycle) fuel ++
    finiteFaceAssertions n faceDepth))

/-- A complete checked partition of anchored formulas suffices for the
    dimension theorem, given smaller dimensions and the anchor principle. -/
theorem anchored_lrat_sound (n maxCycle fuel faceDepth : Nat)
    (proofs : AnchorParameters n → Array Std.Tactic.BVDecide.LRAT.IntAction)
    (checked : ∀ p, Std.Tactic.BVDecide.LRAT.check (proofs p) (anchoredNumberedFormula p maxCycle fuel faceDepth) = true)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x)
    (anchorPrinciple : InternalAnchorPrinciple n) (G : Network (Fin n))
    (noCycle : NoDerivativeNegativeCycle G) : ∃ x, fixed G x := by
  apply anchored_formula_sound_with_extra n (finiteStates n) (boundedCycles n maxCycle) fuel (boundedCycles_valid n maxCycle)
    smaller anchorPrinciple (finiteFaceAssertions n faceDepth) (fun H noCycle => finite_face_assertions_valid H faceDepth noCycle smaller) _ G noCycle
  intro p
  exact (numberFormula_unsat_iff _).mp (Std.Tactic.BVDecide.LRAT.check_sound (proofs p) _ (checked p))

def parseAnchor (n k d : Nat) : IO (AnchorParameters n) := do
  if h : 2 ≤ k ∧ k < n ∧ 0 < d ∧ d < k then
    return ⟨k,d,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  else throw (IO.userError "Expected 2 <= anchor length < dimension and 0 < distance < length")

def anchoredMain (args : List String) : IO UInt32 := do
  let checkOnly := args.head? == some "--check"
  let rest := if checkOnly then args.drop 1 else args
  let rest := match rest with
    | [dimension, length, distance, maxCycle, fuel, path] => [dimension, length, distance, maxCycle, fuel, "0", path]
    | rest => rest
  match rest with
  | [dimension, length, distance, maxCycle, fuel, faceDepth, path] =>
    let some n := dimension.toNat? | throw (IO.userError "Expected dimension")
    let some k := length.toNat? | throw (IO.userError "Expected anchor length")
    let some d := distance.toNat? | throw (IO.userError "Expected anchor distance")
    let some maxLen := maxCycle.toNat? | throw (IO.userError "Expected maximum cycle length")
    let some depth := fuel.toNat? | throw (IO.userError "Expected positive reachability depth")
    let p ← parseAnchor n k d
    let some faces := faceDepth.toNat? | throw (IO.userError "Expected face depth")
    let formula := anchoredNumberedFormula p maxLen depth faces
    if checkOnly then
      let proof ← Std.Tactic.BVDecide.LRAT.loadLRATProof path
      if Std.Tactic.BVDecide.LRAT.check proof formula then
        IO.println s!"Anchored formal formula LRAT verified ({formula.clauses.size} clauses, {proof.size} actions)"
        return 0
      IO.eprintln "LRAT verification failed"
      return 1
    else
      exportDIMACS formula path
      IO.println s!"{n},{k},{d}: {formula.numLiterals} variables, {formula.clauses.size} clauses"
      return 0
  | _ =>
    IO.eprintln "Usage: anchored_decision [--check] DIMENSION ANCHOR_LENGTH DISTANCE MAX_CYCLE REACH_DEPTH [FACE_DEPTH] OUTPUT_OR_PROOF"
    return 2

#print axioms anchored_lrat_sound

end AndNet

def main (args : List String) : IO UInt32 := AndNet.anchoredMain args
