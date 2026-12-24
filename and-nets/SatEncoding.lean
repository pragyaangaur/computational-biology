module

public import Std.Sat.CNF.Sat

@[expose] public section

namespace AndNet

open Std.Sat

abbrev Lit := Nat × Bool

def litValue (assignment : Nat → Bool) (literal : Lit) : Bool :=
  assignment literal.1 == literal.2

def negated (literal : Lit) : Lit := (literal.1, !literal.2)

theorem litValue_negated (assignment : Nat → Bool) (literal : Lit) :
    litValue assignment (negated literal) = !litValue assignment literal := by
  rcases literal with ⟨index, polarity⟩
  cases polarity <;> cases h : assignment index <;> simp [litValue, negated, h]

/-- The clauses implementing an auxiliary OR gate, before the generator's
    harmless tautology deletion and literal sorting. -/
def orGate (output : Nat) (inputs : List Lit) : CNF Nat :=
  ⟨((inputs.map fun l => CNF.Clause.ofLiterals [negated l, (output, true)]) ++
    [CNF.Clause.ofLiterals ((output, false) :: inputs)]).toArray⟩

theorem clauseOfLiterals_eval (assignment : Nat → Bool) (literals : List Lit) :
    (CNF.Clause.ofLiterals literals).eval assignment = literals.any (litValue assignment) := by
  induction literals with
  | nil =>
    have empty : CNF.Clause.ofLiterals ([] : List Lit) = CNF.Clause.empty := by
      apply CNF.Clause.ext
      simp
    rw [empty]
    simp
  | cons head tail ih =>
    rcases head with ⟨index, polarity⟩
    rw [show (index, polarity) :: tail = [(index, polarity)] ++ tail by rfl,
      CNF.Clause.ofLiterals_append, CNF.Clause.eval_append, ih]
    have one : CNF.Clause.ofLiterals [(index, polarity)] = CNF.Clause.empty.add index polarity := by
      apply CNF.Clause.ext
      simp
    rw [one]
    simp [litValue]

/-- Sorting or deduplicating a clause does not change its meaning. -/
theorem clause_eval_same_literals (assignment : Nat → Bool) (xs ys : List Lit)
    (same : ∀ l, l ∈ xs ↔ l ∈ ys) :
    (CNF.Clause.ofLiterals xs).eval assignment = (CNF.Clause.ofLiterals ys).eval assignment := by
  rw [clauseOfLiterals_eval, clauseOfLiterals_eval]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨l, member, value⟩
    exact ⟨l, (same l).mp member, value⟩
  · rintro ⟨l, member, value⟩
    exact ⟨l, (same l).mpr member, value⟩

/-- A clause containing both a literal and its complement is always true. -/
theorem clause_eval_tautology (assignment : Nat → Bool) (literals : List Lit) (l : Lit)
    (pos : l ∈ literals) (neg : negated l ∈ literals) :
    (CNF.Clause.ofLiterals literals).eval assignment = true := by
  rw [clauseOfLiterals_eval]
  apply List.any_eq_true.mpr
  cases value : litValue assignment l
  · exact ⟨negated l, neg, by simp [litValue_negated, value]⟩
  · exact ⟨l, pos, value⟩

/-- The negative literal of a designated true atom can be deleted. -/
theorem clause_eval_remove_false (assignment : Nat → Bool) (literals : List Lit) (atom : Nat)
    (trueAtom : assignment atom = true) :
    (CNF.Clause.ofLiterals (literals.filter (· != (atom, false)))).eval assignment =
      (CNF.Clause.ofLiterals literals).eval assignment := by
  rw [clauseOfLiterals_eval, clauseOfLiterals_eval]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_filter]
  constructor
  · rintro ⟨l, ⟨member, _⟩, value⟩
    exact ⟨l, member, value⟩
  · rintro ⟨l, member, value⟩
    refine ⟨l, ⟨member, ?_⟩, value⟩
    apply bne_iff_ne.mpr
    intro eq
    subst l
    simp [litValue, trueAtom] at value

/-- Every satisfying assignment to a gate's clauses gives its output exactly
    the disjunction of its input literal values, and conversely. -/
theorem orGate_sat_iff (assignment : Nat → Bool) (output : Nat) (inputs : List Lit) :
    CNF.Sat assignment (orGate output inputs) ↔
      assignment output = inputs.any (litValue assignment) := by
  have positive : litValue assignment (output, true) = assignment output := by simp [litValue]
  have negative : litValue assignment (output, false) = !assignment output := by simp [litValue]
  simp only [CNF.Sat, CNF.eval, orGate, List.all_toArray, List.all_append,
    List.all_map, List.all_cons, List.all_nil, Bool.and_true, clauseOfLiterals_eval,
    List.any_cons, List.any_nil, Bool.or_false, litValue_negated, positive, negative,
    Bool.and_eq_true, List.all_eq_true, Function.comp_apply]
  cases assignment output <;> simp

/-- When the output atom does not occur in its inputs, any assignment of the
    inputs extends to a satisfying assignment of the gate. -/
theorem orGate_extension (assignment : Nat → Bool) (output : Nat) (inputs : List Lit)
    (fresh : ∀ l ∈ inputs, l.1 ≠ output) :
    ∃ extended : Nat → Bool,
      (∀ i, i ≠ output → extended i = assignment i) ∧
      CNF.Sat extended (orGate output inputs) := by
  let extended : Nat → Bool := fun i => if i = output then inputs.any (litValue assignment) else assignment i
  refine ⟨extended, fun i hi => by simp [extended, hi], (orGate_sat_iff _ _ _).mpr ?_⟩
  have equality : inputs.any (litValue extended) = inputs.any (litValue assignment) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor <;> rintro ⟨l, member, satisfied⟩ <;> refine ⟨l, member, ?_⟩
    · simpa [litValue, extended, fresh l member] using satisfied
    · simpa [litValue, extended, fresh l member] using satisfied
  rw [equality]
  simp [extended]

/-- Appending a fresh OR gate preserves any satisfying assignment of the
    already emitted clauses, apart from the value of its new atom. -/
theorem append_orGate_sat (assignment : Nat → Bool) (formula : CNF Nat)
    (output : Nat) (inputs : List Lit) (sat : CNF.Sat assignment formula)
    (freshFormula : ¬ formula.VarMem output)
    (freshInputs : ∀ l ∈ inputs, l.1 ≠ output) :
    ∃ extended : Nat → Bool,
      (∀ i, i ≠ output → extended i = assignment i) ∧
      CNF.Sat extended (formula ++ orGate output inputs) := by
  obtain ⟨extended, agree, gate⟩ := orGate_extension assignment output inputs freshInputs
  refine ⟨extended, agree, CNF.sat_append.mpr ⟨?_, gate⟩⟩
  unfold CNF.Sat at sat ⊢
  rw [CNF.eval_congr extended assignment formula]
  · exact sat
  · intro i member
    apply agree i
    intro eq
    subst i
    exact freshFormula member

#print axioms clause_eval_same_literals
#print axioms clause_eval_tautology
#print axioms clause_eval_remove_false
#print axioms append_orGate_sat
#print axioms orGate_sat_iff
#print axioms orGate_extension

end AndNet
