module

public import SymbolicFaces
public import SharedCircuit

@[expose] public section

namespace AndNet

def strongAssertions (n maxCycle fuel faces : Nat) : List (Expr (InputAtom (Fin n))) :=
  minimalAssertions (List.finRange n) (finiteStates n) (boundedCycles n maxCycle) fuel ++
    ancestorAssertions n ++ symbolicFaceAssertions n faces ++ zeroFacePropagationAssertions n faces

theorem strong_assertions_valid (G : Network (Fin n)) (maxCycle fuel faces : Nat)
    (conditions : FiniteMinimalConditions G)
    (normalized : ∀ i j s, UnaryRow G i j s → s = false)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    ∀ e ∈ strongAssertions n maxCycle fuel faces, e.evaluate (assignmentOfNetwork G) = true := by
  intro e member
  simp only [strongAssertions,List.mem_append] at member
  rcases member with ((base | ancestor) | symbolic) | zero
  · exact minimal_assertions_valid G (finiteStates n) (boundedCycles n maxCycle) fuel
      (boundedCycles_valid n maxCycle) conditions normalized disjoint noCycle noFixed smaller e base
  · exact ancestor_assertions_valid G conditions disjoint noCycle noFixed e ancestor
  · exact symbolic_face_assertions_valid G faces noCycle noFixed smaller e symbolic
  · exact zero_face_propagation_assertions_valid G faces noCycle smaller e zero

def strongFormula (n maxCycle fuel faces : Nat) : Std.Sat.CNF Nat :=
  numberFormula (compileSharedAssertions (strongAssertions n maxCycle fuel faces))

theorem minimum_assertions_sound (n : Nat) (assertions : List (Expr (InputAtom (Fin n))))
    (unsat : (numberFormula (compileSharedAssertions assertions)).Unsat)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x)
    (valid : ∀ H : Network (Fin n), FiniteMinimalConditions H →
      (∀ i j s, UnaryRow H i j s → s = false) →
      (∀ a b, H.positive a b → ¬ H.negative a b) →
      NoDerivativeNegativeCycle H → (∀ x, ¬ fixed H x) →
      ∀ e ∈ assertions, e.evaluate (assignmentOfNetwork H) = true)
    (G : Network (Fin n)) (noCycle : NoDerivativeNegativeCycle G) : ∃ x, fixed G x := by
  classical
  apply finite_fixed_of_disjoint n smaller _ G noCycle
  intro original disjoint origNoCycle
  by_cases found : ∃ x, fixed original x
  · exact found
  · have origNoFixed : ∀ x, ¬ fixed original x := fun x h => found ⟨x,h⟩
    have conditions := finite_minimal_conditions original disjoint origNoCycle origNoFixed smaller
    obtain ⟨H,hDisjoint,hNoCycle,hNoFixed,normalized⟩ :=
      normalized_minimum_counterexample original conditions disjoint origNoCycle origNoFixed
    have hConditions := finite_minimal_conditions H hDisjoint hNoCycle hNoFixed smaller
    have satisfied := valid H hConditions normalized hDisjoint hNoCycle hNoFixed
    exact False.elim (unsat_compilation_refutes _ (shared_unsat_refutes _
      ((numberFormula_unsat_iff _).mp unsat)) ⟨_,satisfied⟩)

theorem strong_formula_sound (n maxCycle fuel faces : Nat)
    (unsat : (strongFormula n maxCycle fuel faces).Unsat)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x)
    (G : Network (Fin n)) (noCycle : NoDerivativeNegativeCycle G) : ∃ x, fixed G x :=
  minimum_assertions_sound n (strongAssertions n maxCycle fuel faces) unsat smaller
    (fun H conditions normalized disjoint noCycleH noFixed =>
      strong_assertions_valid H maxCycle fuel faces conditions normalized disjoint noCycleH noFixed smaller) G noCycle

#print axioms strong_formula_sound

end AndNet
