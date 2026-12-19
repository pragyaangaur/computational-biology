module

public import StrongEncoding

@[expose] public section

namespace AndNet

def expandedNegative (n : Nat) (source target : Fin n) : Expr (InputAtom (Fin n)) :=
  Expr.any ((List.finRange n).map fun j => .and (ancestorAtom j target) (negativeAtom source j))

theorem expanded_negative_iff (G : Network (Fin n)) (source target : Fin n) :
    (expandedNegative n source target).evaluate (assignmentOfNetwork G) = true ↔
      ∃ j, Reach G.positive j target ∧ G.negative source j := by
  simp [expandedNegative, Expr.any_evaluate, List.any_eq_true, Expr.evaluate,
    ancestor_atom_iff,negative_atom_iff]

def expandedRow (n : Nat) (state : Fin n → Bool) (i : Fin n) : Expr (InputAtom (Fin n)) :=
  Expr.all (((List.finRange n).filter state).map fun j => .not (expandedNegative n j i))

theorem expanded_row_iff (G : Network (Fin n)) (state : Fin n → Bool) (i : Fin n) :
    (expandedRow n state i).evaluate (assignmentOfNetwork G) = true ↔
      expandedOutput G (propState state) i := by
  classical
  unfold expandedRow
  rw [Expr.all_evaluate]
  simp only [List.all_map,List.all_eq_true,Function.comp_apply,Expr.evaluate]
  constructor
  · intro rowMatches j k reach negative present
    have member := List.mem_filter.mpr ⟨List.mem_finRange j,present⟩
    have absent := rowMatches j member
    have found := (expanded_negative_iff G j i).mpr ⟨k,reach,negative⟩
    rw [found] at absent
    contradiction
  · intro out j member
    have present := (List.mem_filter.mp member).2
    have absent : (expandedNegative n j i).evaluate (assignmentOfNetwork G) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨k,reach,negative⟩ := (expanded_negative_iff G j i).mp h
      exact out j k reach negative present
    rw [absent]
    rfl

def expandedMismatch (n : Nat) (state : Fin n → Bool) : Expr (InputAtom (Fin n)) :=
  Expr.any ((List.finRange n).map fun i =>
    if state i then .not (expandedRow n state i) else expandedRow n state i)

theorem expanded_mismatch_valid (G : Network (Fin n)) (state : Fin n → Bool)
    (acyclicG : acyclic G.positive) (noFixed : ∀ x, ¬ fixed G x) :
    (expandedMismatch n state).evaluate (assignmentOfNetwork G) = true := by
  classical
  have noExpanded : ¬ ∀ i, expandedOutput G (propState state) i ↔ propState state i :=
    fun h => noFixed _ ((expanded_fixed_iff G (finite_acyclic_wellFounded G.positive acyclicG) _).mpr h)
  have mismatch : ∃ i, ¬ (expandedOutput G (propState state) i ↔ propState state i) := by
    by_cases h : ∃ i, ¬ (expandedOutput G (propState state) i ↔ propState state i)
    · exact h
    · exact False.elim (noExpanded fun i => by
        by_cases same : expandedOutput G (propState state) i ↔ propState state i
        · exact same
        · exact False.elim (h ⟨i,same⟩))
  obtain ⟨i,bad⟩ := mismatch
  rw [expandedMismatch,Expr.any_evaluate]
  apply List.any_eq_true.mpr
  refine ⟨_,List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩,?_⟩
  cases value : state i
  · change (expandedRow n state i).evaluate (assignmentOfNetwork G) = true
    apply (expanded_row_iff G state i).mpr
    by_cases out : expandedOutput G (propState state) i
    · exact out
    · exact False.elim (bad (by simp [propState,value,out]))
  · change !(expandedRow n state i).evaluate (assignmentOfNetwork G) = true
    have absent : (expandedRow n state i).evaluate (assignmentOfNetwork G) = false := by
      apply Bool.eq_false_iff.mpr
      intro present
      have out := (expanded_row_iff G state i).mp present
      exact bad (by simp [propState,value,out])
    rw [absent]
    rfl

def expandedAssertions (n maxCycle fuel faces : Nat) : List (Expr (InputAtom (Fin n))) :=
  strongAssertions n maxCycle fuel faces ++
    (finiteStates n).map (expandedMismatch n)

theorem expanded_assertions_valid (G : Network (Fin n)) (maxCycle fuel faces : Nat)
    (conditions : FiniteMinimalConditions G)
    (normalized : ∀ i j s, UnaryRow G i j s → s = false)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    ∀ e ∈ expandedAssertions n maxCycle fuel faces, e.evaluate (assignmentOfNetwork G) = true := by
  intro e member
  rcases List.mem_append.mp member with strong | expanded
  · exact strong_assertions_valid G maxCycle fuel faces conditions normalized disjoint noCycle noFixed smaller e strong
  · obtain ⟨state,_,rfl⟩ := List.mem_map.mp expanded
    exact expanded_mismatch_valid G state conditions.positiveAcyclic noFixed

def expandedFormula (n maxCycle fuel faces : Nat) : Std.Sat.CNF Nat :=
  numberFormula (compileSharedAssertions (expandedAssertions n maxCycle fuel faces))

theorem expanded_formula_sound (n maxCycle fuel faces : Nat)
    (unsat : (expandedFormula n maxCycle fuel faces).Unsat)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x)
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
    have satisfied := expanded_assertions_valid H maxCycle fuel faces hConditions normalized hDisjoint hNoCycle hNoFixed smaller
    exact False.elim (unsat_compilation_refutes _ (shared_unsat_refutes _
      ((numberFormula_unsat_iff _).mp unsat)) ⟨_,satisfied⟩)

#print axioms expanded_formula_sound

end AndNet
