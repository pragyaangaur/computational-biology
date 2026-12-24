module

public import CircuitEncoding
public import Std.Data.HashSet.Lemmas

@[expose] public section

namespace AndNet

open Std.Sat

/-- Only the clauses for the current expression gate. -/
def localGateClauses : Expr A → CNF (Expr A)
  | .atom _ => .empty
  | .constant value => clause [(.constant value, value)]
  | .not arg => clause [(.not arg, false), (arg, false)] ++ clause [(.not arg, true), (arg, true)]
  | .or l r => clause [(l, false), (.or l r, true)] ++ clause [(r, false), (.or l r, true)] ++
      clause [(.or l r, false), (l, true), (r, true)]
  | .and l r => clause [(.and l r, false), (l, true)] ++ clause [(.and l r, false), (r, true)] ++
      clause [(.and l r, true), (l, false), (r, false)]
  | .xor l r => clause [(l, true), (r, true), (.xor l r, false)] ++
      clause [(l, true), (r, false), (.xor l r, true)] ++
      clause [(l, false), (r, true), (.xor l r, true)] ++
      clause [(l, false), (r, false), (.xor l r, false)]

theorem local_gate_sat_of_compile (a : Expr A → Bool) (e : Expr A)
    (sat : CNF.Sat a (compileGates e)) : CNF.Sat a (localGateClauses e) := by
  cases e <;> simp_all [compileGates, localGateClauses, CNF.sat_append]

/-- A memoized compiler avoids emitting duplicate definitions of named gates. -/
structure SharedBuild (A : Type) [DecidableEq A] [Hashable A] where
  seen : Std.HashSet (Expr A)
  formula : CNF (Expr A)

def SharedBuild.empty (A : Type) [DecidableEq A] [Hashable A] : SharedBuild A := ⟨∅, .empty⟩

def SharedBuild.addLocal [DecidableEq A] [Hashable A] (state : SharedBuild A) (expression : Expr A) : SharedBuild A :=
  ⟨state.seen.insert expression, state.formula ++ localGateClauses expression⟩

def SharedBuild.visit [DecidableEq A] [Hashable A] (state : SharedBuild A) (expression : Expr A) : SharedBuild A :=
  if state.seen.contains expression then state
  else match expression with
    | .atom _ => state.addLocal expression
    | .constant _ => state.addLocal expression
    | .not arg => (state.visit arg).addLocal expression
    | .or l r => ((state.visit l).visit r).addLocal expression
    | .and l r => ((state.visit l).visit r).addLocal expression
    | .xor l r => ((state.visit l).visit r).addLocal expression

theorem SharedBuild.addLocal_sat [DecidableEq A] [Hashable A] (a : Expr A → Bool) (state : SharedBuild A)
    (e : Expr A) (satState : CNF.Sat a state.formula) (satGate : CNF.Sat a (compileGates e)) :
    CNF.Sat a (state.addLocal e).formula :=
  CNF.sat_append.mpr ⟨satState, local_gate_sat_of_compile a e satGate⟩

/-- The memoized compiler emits only gate constraints of the unshared
    compiler, so its refutation is sound even without trusting the memo table. -/
theorem SharedBuild.visit_sat [DecidableEq A] [Hashable A] (a : Expr A → Bool) (state : SharedBuild A)
    (e : Expr A) (satState : CNF.Sat a state.formula) (satGate : CNF.Sat a (compileGates e)) :
    CNF.Sat a (state.visit e).formula := by
  induction e generalizing state with
  | atom input =>
    unfold SharedBuild.visit
    split
    · exact satState
    · exact SharedBuild.addLocal_sat a state _ satState satGate
  | constant value =>
    unfold SharedBuild.visit
    split
    · exact satState
    · exact SharedBuild.addLocal_sat a state _ satState satGate
  | not arg ih =>
    unfold SharedBuild.visit
    split
    · exact satState
    · have child : CNF.Sat a (compileGates arg) := by simp [compileGates, CNF.sat_append] at satGate; exact satGate.1
      exact SharedBuild.addLocal_sat a _ _ (ih state satState child) satGate
  | or l r ihL ihR =>
    unfold SharedBuild.visit
    split
    · exact satState
    · have children : CNF.Sat a (compileGates l) ∧ CNF.Sat a (compileGates r) := by
        simp [compileGates, CNF.sat_append] at satGate
        exact ⟨satGate.1, satGate.2.1⟩
      exact SharedBuild.addLocal_sat a _ _ (ihR _ (ihL state satState children.1) children.2) satGate
  | and l r ihL ihR =>
    unfold SharedBuild.visit
    split
    · exact satState
    · have children : CNF.Sat a (compileGates l) ∧ CNF.Sat a (compileGates r) := by
        simp [compileGates, CNF.sat_append] at satGate
        exact ⟨satGate.1, satGate.2.1⟩
      exact SharedBuild.addLocal_sat a _ _ (ihR _ (ihL state satState children.1) children.2) satGate
  | xor l r ihL ihR =>
    unfold SharedBuild.visit
    split
    · exact satState
    · have children : CNF.Sat a (compileGates l) ∧ CNF.Sat a (compileGates r) := by
        simp [compileGates, CNF.sat_append] at satGate
        exact ⟨satGate.1, satGate.2.1⟩
      exact SharedBuild.addLocal_sat a _ _ (ihR _ (ihL state satState children.1) children.2) satGate

def SharedBuild.assertOne [DecidableEq A] [Hashable A] (state : SharedBuild A) (e : Expr A) : SharedBuild A :=
  let next := state.visit e
  { next with formula := next.formula ++ clause [(e,true)] }

def compileSharedAssertions [DecidableEq A] [Hashable A] (assertions : List (Expr A)) : CNF (Expr A) :=
  (assertions.foldl SharedBuild.assertOne (SharedBuild.empty A)).formula

theorem shared_assertion_sat [DecidableEq A] [Hashable A] (a : Expr A → Bool) (state : SharedBuild A)
    (assertions : List (Expr A)) (satState : CNF.Sat a state.formula)
    (satAssertions : CNF.Sat a (compileAssertions assertions)) :
    CNF.Sat a (assertions.foldl SharedBuild.assertOne state).formula := by
  induction assertions generalizing state with
  | nil => exact satState
  | cons e rest ih =>
    simp only [compileAssertions, CNF.sat_append] at satAssertions
    obtain ⟨⟨gate,unit⟩,tail⟩ := satAssertions
    have next : CNF.Sat a (state.assertOne e).formula :=
      CNF.sat_append.mpr ⟨SharedBuild.visit_sat a state e satState gate,unit⟩
    exact ih (state.assertOne e) next tail

/-- No refutation is lost by trusting only the shared compiler's subset
    property. In particular a checked shared CNF refutes the unshared CNF. -/
theorem shared_unsat_refutes [DecidableEq A] [Hashable A] (assertions : List (Expr A))
    (unsat : (compileSharedAssertions assertions).Unsat) : (compileAssertions assertions).Unsat := by
  intro a
  cases value : (compileAssertions assertions).eval a
  · rfl
  · exfalso
    have sat := shared_assertion_sat a (SharedBuild.empty A) assertions (by simp [SharedBuild.empty]) value
    change (compileSharedAssertions assertions).eval a = true at sat
    rw [unsat a] at sat
    contradiction

#print axioms shared_unsat_refutes

end AndNet
