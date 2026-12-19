module

public import FiniteDecision
public import MinimalEncoding

@[expose] public section

namespace AndNet

/-- A Lean-native formula for a minimum counterexample, using cycles up to a
    specified length and a bounded positive-reachability expression. -/
def minimumNumberedFormula (n maxCycle fuel : Nat) : Std.Sat.CNF Nat :=
  numberFormula (minimalFormula n (finiteStates n) (boundedCycles n maxCycle) fuel)

theorem minimum_lrat_sound (n maxCycle fuel : Nat) (proof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (checked : Std.Tactic.BVDecide.LRAT.check proof (minimumNumberedFormula n maxCycle fuel) = true)
    (smaller : ∀ m, m < n → ∀ G : Network (Fin m), NoDerivativeNegativeCycle G → ∃ x, fixed G x)
    (G : Network (Fin n)) (noCycle : NoDerivativeNegativeCycle G) : ∃ x, fixed G x := by
  have unsat := Std.Tactic.BVDecide.LRAT.check_sound proof (minimumNumberedFormula n maxCycle fuel) checked
  exact minimal_formula_sound n (finiteStates n) (boundedCycles n maxCycle) fuel (boundedCycles_valid n maxCycle)
    smaller ((numberFormula_unsat_iff _).mp unsat) G noCycle

def minimumMain (args : List String) : IO UInt32 := do
  match args with
  | ["--check", dimension, maxCycle, fuel, path] =>
    let some n := dimension.toNat? | throw (IO.userError "Expected dimension")
    let some k := maxCycle.toNat? | throw (IO.userError "Expected maximum cycle length")
    let some depth := fuel.toNat? | throw (IO.userError "Expected positive reachability depth")
    let formula := minimumNumberedFormula n k depth
    let proof ← Std.Tactic.BVDecide.LRAT.loadLRATProof path
    if Std.Tactic.BVDecide.LRAT.check proof formula then
      IO.println s!"Minimum formal formula LRAT verified ({formula.clauses.size} clauses, {proof.size} actions)"
      return 0
    IO.eprintln "LRAT verification failed"
    return 1
  | [dimension, maxCycle, fuel, path] =>
    let some n := dimension.toNat? | throw (IO.userError "Expected dimension")
    let some k := maxCycle.toNat? | throw (IO.userError "Expected maximum cycle length")
    let some depth := fuel.toNat? | throw (IO.userError "Expected positive reachability depth")
    let formula := minimumNumberedFormula n k depth
    exportDIMACS formula path
    IO.println s!"{n}: {formula.numLiterals} variables, {formula.clauses.size} clauses"
    return 0
  | _ =>
    IO.eprintln "Usage: minimum_decision DIMENSION MAX_CYCLE REACH_DEPTH OUTPUT.cnf or minimum_decision --check DIMENSION MAX_CYCLE REACH_DEPTH PROOF.lrat"
    return 2

#print axioms minimum_lrat_sound

end AndNet

def main (args : List String) : IO UInt32 := AndNet.minimumMain args
