module

public import FiniteDecision

@[expose] public section

namespace AndNet

/-- All finite Boolean functions occur in the state list used by the formulas. -/
theorem stateWords_complete (n : Nat) (x : Fin n → Bool) : List.ofFn x ∈ stateWords n := by
  induction n with
  | zero => simp [stateWords]
  | succ n ih =>
    rw [List.ofFn_succ]
    have tail := ih (fun i => x i.succ)
    cases bit : x 0 with
    | false => exact List.mem_append_left _ (List.mem_map.mpr ⟨_, tail, rfl⟩)
    | true => exact List.mem_append_right _ (List.mem_map.mpr ⟨_, tail, rfl⟩)

theorem finiteStates_complete (n : Nat) (x : Fin n → Bool) : x ∈ finiteStates n := by
  refine List.mem_map.mpr ⟨List.ofFn x, stateWords_complete n x, ?_⟩
  funext i
  simp [List.getD_eq_getElem?_getD, i.isLt]

/-- Every proper face of a minimum counterexample has a point satisfying all
    equations of its free coordinates. -/
theorem finite_face_fixed (G : Network (Fin n)) (S values : Fin n → Prop)
    (nonempty : ∃ j, S j) (noCycle : NoDerivativeNegativeCycle G)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    ∃ x : Fin n → Prop, (∀ i, S i → (x i ↔ values i)) ∧
      (∀ i, ¬ S i → (output G x i ↔ x i)) := by
  obtain ⟨x, h⟩ := smaller_dimensions_imply_proper_subtypes n smaller S nonempty
    (restrictNetwork G S values) (restrict_no_negative_cycle G S values noCycle)
  exact ⟨faceState S values x, restrict_fixed_face G S values x h⟩

/-- The equality of the conjunction output to the coordinate at a state. -/
def rowMatchExpression (vertices : List V) (state : V → Bool) (i : V) : Expr (InputAtom V) :=
  if state i then rowExpression vertices state i else .not (rowExpression vertices state i)

theorem row_match_iff (G : Network V) (vertices : List V) (complete : ∀ i, i ∈ vertices)
    (state : V → Bool) (i : V) :
    (rowMatchExpression vertices state i).evaluate (assignmentOfNetwork G) = true ↔
      (output G (propState state) i ↔ propState state i) := by
  classical
  have h := row_expression_iff (assignmentOfNetwork G) vertices complete state i
  rw [assignment_network_inverse] at h
  cases value : state i
  · simp [rowMatchExpression, value, Expr.evaluate, propState, ← h]
  · simp [rowMatchExpression, value, propState, ← h]

/-- Explicitly quantify a finite face witness by a disjunction over the
    available state words. Only the free coordinates must be fixed. -/
def faceExpression [DecidableEq V] (vertices : List V) (states : List (V → Bool))
    (fixedCoordinates : List V) (values : V → Bool) : Expr (InputAtom V) :=
  Expr.any ((states.filter fun state => fixedCoordinates.all (fun i => state i == values i)).map fun state =>
    Expr.all ((vertices.filter (fun i => !fixedCoordinates.contains i)).map (rowMatchExpression vertices state)))

theorem face_expression_valid (G : Network (Fin n)) (fixedCoordinates : List (Fin n)) (values : Fin n → Bool)
    (nonempty : fixedCoordinates ≠ []) (noCycle : NoDerivativeNegativeCycle G)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    (faceExpression (List.finRange n) (finiteStates n) fixedCoordinates values).evaluate (assignmentOfNetwork G) = true := by
  classical
  have subsetNonempty : ∃ i, i ∈ fixedCoordinates := by
    cases fixedCoordinates with
    | nil => contradiction
    | cons a rest => exact ⟨a, List.mem_cons_self ..⟩
  obtain ⟨x, fixed, free⟩ := finite_face_fixed G (fun i => i ∈ fixedCoordinates) (propState values)
    subsetNonempty noCycle smaller
  let state : Fin n → Bool := fun i => decide (x i)
  have stateEq : propState state = x := by
    funext i
    simp [propState, state]
  have stateFit : fixedCoordinates.all (fun i => state i == values i) = true := by
    apply List.all_eq_true.mpr
    intro i member
    apply beq_iff_eq.mpr
    apply Bool.eq_iff_iff.mpr
    change propState state i ↔ propState values i
    rw [stateEq]
    exact fixed i member
  have filtered : state ∈ (finiteStates n).filter (fun s => fixedCoordinates.all (fun i => s i == values i)) :=
    List.mem_filter.mpr ⟨finiteStates_complete n state,stateFit⟩
  unfold faceExpression
  rw [Expr.any_evaluate]
  apply List.any_eq_true.mpr
  refine ⟨_, List.mem_map.mpr ⟨state, filtered, rfl⟩, ?_⟩
  rw [Expr.all_evaluate]
  apply List.all_eq_true.mpr
  intro expr member
  obtain ⟨i, iFree, eq⟩ := List.mem_map.mp member
  subst expr
  have absent := (List.mem_filter.mp iFree).2
  have notMember : i ∉ fixedCoordinates := by
    intro member
    rw [List.contains_iff_mem.mpr member] at absent
    contradiction
  apply (row_match_iff G _ List.mem_finRange state i).mpr
  rw [stateEq]
  exact free i notMember

/-- Every one-coordinate face, and optionally every two-coordinate face. -/
def faceSpecifications (n depth : Nat) : List (List (Fin n) × (Fin n → Bool)) :=
  let vertices := List.finRange n
  let single := if depth ≥ 1 then vertices.flatMap (fun i => [([i],fun _ => false), ([i],fun _ => true)]) else []
  let pairs := if depth ≥ 2 then vertices.flatMap (fun i => (vertices.filter (fun j => i < j)).flatMap fun j =>
    [([i,j],fun _ => false), ([i,j],fun _ => true), ([i,j],fun k => k == i), ([i,j],fun k => k == j)]) else []
  (single ++ pairs).filter (fun f => !f.1.isEmpty)

def finiteFaceAssertions (n depth : Nat) : List (Expr (InputAtom (Fin n))) :=
  (faceSpecifications n depth).map (fun f => faceExpression (List.finRange n) (finiteStates n) f.1 f.2)

theorem finite_face_assertions_valid (G : Network (Fin n)) (depth : Nat)
    (noCycle : NoDerivativeNegativeCycle G)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    ∀ e ∈ finiteFaceAssertions n depth, e.evaluate (assignmentOfNetwork G) = true := by
  intro e member
  obtain ⟨spec, belongs, eq⟩ := List.mem_map.mp member
  subst e
  have notEmpty : spec.1 ≠ [] := by
    have h := (List.mem_filter.mp belongs).2
    intro eq
    simp [eq] at h
  exact face_expression_valid G spec.1 spec.2 notEmpty noCycle smaller

#print axioms finite_face_assertions_valid

end AndNet
