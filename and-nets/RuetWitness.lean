module

public import PositiveClosure
public import RuetLocalCycles

@[expose] public section

namespace AndNet

/-- Interpret a finite list of conjunction rows in the same network type used
by the fixed-point lower-bound proofs. -/
def rowsNetwork (rows : Rows) : Network (Fin rows.length) where
  positive j i := j.val ∈ rows[i.val]!.1
  negative j i := j.val ∈ rows[i.val]!.2

noncomputable def rowsState (rows : Rows) (x : Fin rows.length → Prop) (i : Nat) : Bool := by
  classical
  exact if h : i < rows.length then decide (x ⟨i,h⟩) else false

theorem rows_state_at (rows : Rows) (x : Fin rows.length → Prop) (i : Fin rows.length) :
    rowsState rows x i.val = true ↔ x i := by
  classical
  simp [rowsState,i.isLt]

theorem rows_input_bound (rows : Rows) (inputs : rowInputsInRange rows = true)
    (i : Fin rows.length) (j : Nat) (member : j ∈ rows[i.val]!.1 ++ rows[i.val]!.2) :
    j < rows.length := by
  have rowMem : rows[i.val]! ∈ rows := by
    rw [getElem!_pos rows i.val i.isLt]
    exact List.getElem_mem i.isLt
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp inputs _ rowMem) j member)

theorem rows_output_iff (rows : Rows) (inputs : rowInputsInRange rows = true)
    (x : Fin rows.length → Prop) (i : Fin rows.length) :
    rowValue rows[i.val]! (rowsState rows x) = true ↔ output (rowsNetwork rows) x i := by
  classical
  simp only [rowValue,Bool.and_eq_true,List.all_eq_true,output,rowsNetwork]
  constructor
  · intro out
    constructor
    · intro j positive
      exact (rows_state_at rows x j).mp (out.1 j.val positive)
    · intro j negative trueJ
      have value := (rows_state_at rows x j).mpr trueJ
      have falseJ := out.2 j.val negative
      rw [value] at falseJ
      contradiction
  · intro out
    constructor
    · intro j member
      let k : Fin rows.length := ⟨j,rows_input_bound rows inputs i j (List.mem_append_left _ member)⟩
      exact (rows_state_at rows x k).mpr (out.1 k member)
    · intro j member
      let k : Fin rows.length := ⟨j,rows_input_bound rows inputs i j (List.mem_append_right _ member)⟩
      have notX := out.2 k member
      have falseK := Bool.eq_false_iff.mpr (fun h => notX ((rows_state_at rows x k).mp h))
      change !(rowsState rows x k.val) = true
      rw [falseK]
      rfl

theorem rows_fixed_point_sound (rows : Rows) (inputs : rowInputsInRange rows = true)
    (search : hasFixedPoint rows = false) : ∀ x, ¬ fixed (rowsNetwork rows) x := by
  classical
  intro x fixedX
  apply no_fixed_point_of_search rows inputs search (rowsState rows x)
  intro i hi
  let k : Fin rows.length := ⟨i,hi⟩
  apply Bool.eq_iff_iff.mpr
  exact (rows_output_iff rows inputs x k).trans ((fixedX k).trans (rows_state_at rows x k).symm)

/-- The arc record used by the finite local-walk checker, for a pair of
vertices in the mathematical network. -/
def rowsArc (rows : Rows) (j i : Fin rows.length) (negative : Bool) : Arc :=
  ⟨j.val,i.val,negative,rows[i.val]!.1.filter (· != j.val),rows[i.val]!.2.filter (· != j.val)⟩

theorem rows_arc_member (rows : Rows) (j i : Fin rows.length) (negative : Bool)
    (present : if negative then (rowsNetwork rows).negative j i else (rowsNetwork rows).positive j i) :
    rowsArc rows j i negative ∈ rowArcs rows := by
  unfold rowArcs
  apply List.mem_flatMap.mpr
  refine ⟨i.val,List.mem_range.mpr i.isLt,?_⟩
  cases negative
  · apply List.mem_append_left
    apply List.mem_map.mpr
    exact ⟨j.val,present,rfl⟩
  · apply List.mem_append_right
    apply List.mem_map.mpr
    exact ⟨j.val,present,rfl⟩

theorem rows_arc_active (rows : Rows) (inputs : rowInputsInRange rows = true)
    (x : Fin rows.length → Prop) (j i : Fin rows.length) (negative : Bool)
    (requirements : LocalRequirements (rowsNetwork rows) x j i) :
    Satisfies (rowsState rows x) (rowsArc rows j i negative).positiveRequirements
      (rowsArc rows j i negative).negativeRequirements := by
  classical
  constructor
  · intro k member
    obtain ⟨positive,different⟩ := List.mem_filter.mp member
    let v : Fin rows.length := ⟨k,rows_input_bound rows inputs i k (List.mem_append_left _ positive)⟩
    have ne : v ≠ j := by
      intro eq
      have same : k = j.val := congrArg Fin.val eq
      simp [same] at different
    exact (rows_state_at rows x v).mpr (requirements.1 v ne positive)
  · intro k member
    obtain ⟨negativeEdge,different⟩ := List.mem_filter.mp member
    let v : Fin rows.length := ⟨k,rows_input_bound rows inputs i k (List.mem_append_right _ negativeEdge)⟩
    have ne : v ≠ j := by
      intro eq
      have same : k = j.val := congrArg Fin.val eq
      simp [same] at different
    exact Bool.eq_false_iff.mpr (fun h => requirements.2 v ne negativeEdge ((rows_state_at rows x v).mp h))

theorem marked_derivative_rows_walk (rows : Rows) (inputs : rowInputsInRange rows = true)
    (x : Fin rows.length → Prop) {u v : Fin rows.length} {vertices : List (Fin rows.length)}
    {parity : Bool} (walk : MarkedWalk (DerivativePositive (rowsNetwork rows) x)
      (DerivativeNegative (rowsNetwork rows) x) u v vertices parity) :
    ∀ seen : List (Fin rows.length), vertices.Nodup →
      (∀ j ∈ vertices, j ∉ seen) →
      LocalWalk (rowArcs rows) (rowsState rows x) (seen.map Fin.val) vertices.length u.val v.val parity := by
  induction walk with
  | nil u =>
    intro seen _ _
    exact LocalWalk.nil _ _
  | @pos u j v vertices parity edge tail ih =>
    intro seen distinct separate
    have unique := List.nodup_cons.mp distinct
    have fresh : u.val ∉ seen.map Fin.val := by
      intro member
      obtain ⟨k,inSeen,eq⟩ := List.mem_map.mp member
      have same : k = u := Fin.ext eq
      exact separate u (List.mem_cons_self ..) (same ▸ inSeen)
    have later : ∀ k ∈ vertices, k ∉ u :: seen := by
      intro k member h
      rcases List.mem_cons.mp h with eq | old
      · subst k
        exact unique.1 member
      · exact separate k (List.mem_cons_of_mem u member) old
    have localEdge := derivative_positive_local (rowsNetwork rows) x u j edge
    have next := ih (u :: seen) unique.2 later
    cases parity <;> exact LocalWalk.cons (e := rowsArc rows u j false)
      (rows_arc_member rows u j false localEdge.1.1) fresh (rows_arc_active rows inputs x u j false localEdge.1.2) next
  | @neg u j v vertices parity edge tail ih =>
    intro seen distinct separate
    have unique := List.nodup_cons.mp distinct
    have fresh : u.val ∉ seen.map Fin.val := by
      intro member
      obtain ⟨k,inSeen,eq⟩ := List.mem_map.mp member
      have same : k = u := Fin.ext eq
      exact separate u (List.mem_cons_self ..) (same ▸ inSeen)
    have later : ∀ k ∈ vertices, k ∉ u :: seen := by
      intro k member h
      rcases List.mem_cons.mp h with eq | old
      · subst k
        exact unique.1 member
      · exact separate k (List.mem_cons_of_mem u member) old
    have localEdge := derivative_negative_local (rowsNetwork rows) x u j edge
    have next := ih (u :: seen) unique.2 later
    cases parity <;> exact LocalWalk.cons (e := rowsArc rows u j true)
      (rows_arc_member rows u j true localEdge.1.1) fresh (rows_arc_active rows inputs x u j true localEdge.1.2) next

theorem rows_no_derivative_negative_cycle (rows : Rows) (inputs : rowInputsInRange rows = true)
    (sources : allSourcesInRange rows = true) (search : badWalk rows = false) :
    NoDerivativeNegativeCycle (rowsNetwork rows) := by
  intro x u vertices distinct cycle
  have nonempty := cycle.negative_nonempty
  have positive : 0 < vertices.length := List.length_pos_iff.mpr nonempty
  have walk := marked_derivative_rows_walk rows inputs x cycle [] distinct (by simp)
  exact no_negative_cycle_of_search rows sources search (rowsState rows x) u.val vertices.length positive walk

/-- Ruet's witness expressed in the exact network and derivative predicates
used by the exhaustive lower-bound proof. -/
def ruetNetwork : Network (Fin 12) := rowsNetwork ruetRows

theorem ruet_network_no_fixed : ∀ x, ¬ fixed ruetNetwork x :=
  rows_fixed_point_sound ruetRows ruet_inputs ruet_fixed_search_false

theorem ruet_network_no_negative_cycle : NoDerivativeNegativeCycle ruetNetwork :=
  rows_no_derivative_negative_cycle ruetRows ruet_inputs ruet_sources ruet_search_false

/-- A counterexample to the fixed-point property in dimension n. -/
def FixedPointCounterexample (n : Nat) : Prop :=
  ∃ G : Network (Fin n), NoDerivativeNegativeCycle G ∧ ∀ x, ¬ fixed G x

theorem ruet_counterexample : FixedPointCounterexample 12 :=
  ⟨ruetNetwork,ruet_network_no_negative_cycle,ruet_network_no_fixed⟩

#print axioms rows_fixed_point_sound
#print axioms rows_no_derivative_negative_cycle
#print axioms ruet_counterexample

end AndNet
