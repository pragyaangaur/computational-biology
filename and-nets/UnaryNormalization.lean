module

public import Switching
public import FiniteReduction

@[expose] public section

namespace AndNet

def UnaryEdge (G : Network V) (j i : V) : Prop := ∃ negative, UnaryRow G i j negative

theorem unary_row_unique (G : Network V) (i j k : V) (s t : Bool)
    (first : UnaryRow G i j s) (second : UnaryRow G i k t) : j = k ∧ s = t := by
  cases s
  · have edge := (first.1 j).mpr ⟨rfl, rfl⟩
    have ⟨eq, sign⟩ := (second.1 j).mp edge
    exact ⟨eq, sign.symm⟩
  · have edge := (first.2 j).mpr ⟨rfl, rfl⟩
    have ⟨eq, sign⟩ := (second.2 j).mp edge
    exact ⟨eq, sign.symm⟩

theorem unary_incoming_source (G : Network V) (i j k : V) (s : Bool) (row : UnaryRow G i j s)
    (edge : G.positive k i ∨ G.negative k i) : k = j := by
  rcases edge with positive | negative
  · exact ((row.1 k).mp positive).1
  · exact ((row.2 k).mp negative).1

theorem unary_no_both_signs (G : Network V) (i j k : V) (s : Bool) (row : UnaryRow G i j s)
    (positive : G.positive k i) (negative : G.negative k i) : False := by
  exact Bool.noConfusion (((row.1 k).mp positive).2.symm.trans ((row.2 k).mp negative).2)

/-- A nonempty finite minimal counterexample cannot have every row unary,
    because each vertex requires both a positive and a negative outgoing edge. -/
theorem not_all_unary_minimum (G : Network (Fin n)) (conditions : FiniteMinimalConditions G)
    (nonempty : 0 < n) (noPositiveLoops : ∀ v, ¬ G.positive v v) (noNegativeLoops : ∀ v, ¬ G.negative v v)
    (allUnary : ∀ i, ∃ j s, UnaryRow G i j s) : False := by
  classical
  have posOut : ∀ v, ∃ i, G.positive v i := by
    intro v
    obtain ⟨j, s, row⟩ := allUnary v
    have ne : j ≠ v := by
      intro eq
      subst j
      cases s
      · exact noPositiveLoops v ((row.1 v).mpr ⟨rfl, rfl⟩)
      · exact noNegativeLoops v ((row.2 v).mpr ⟨rfl, rfl⟩)
    exact conditions.unaryPositiveOutgoing v ⟨j, ne⟩ s row.1 row.2
  let posTarget : Fin n → Fin n := fun v => Classical.choose (posOut v)
  let negTarget : Fin n → Fin n := fun v => Classical.choose (conditions.negativeOutgoing v)
  have posEdge : ∀ v, G.positive v (posTarget v) := fun v => Classical.choose_spec (posOut v)
  have negEdge : ∀ v, G.negative v (negTarget v) := fun v => Classical.choose_spec (conditions.negativeOutgoing v)
  have posInjective : ∀ a b, posTarget a = posTarget b → a = b := by
    intro a b eq
    obtain ⟨j, s, row⟩ := allUnary (posTarget a)
    exact (unary_incoming_source G _ _ _ _ row (Or.inl (posEdge a))).trans
      (unary_incoming_source G _ _ _ _ row (Or.inl (eq ▸ posEdge b))).symm
  have negInjective : ∀ a b, negTarget a = negTarget b → a = b := by
    intro a b eq
    obtain ⟨j, s, row⟩ := allUnary (negTarget a)
    exact (unary_incoming_source G _ _ _ _ row (Or.inr (negEdge a))).trans
      (unary_incoming_source G _ _ _ _ row (Or.inr (eq ▸ negEdge b))).symm
  have disjointTargets : ∀ a b, posTarget a ≠ negTarget b := by
    intro a b eq
    obtain ⟨j, s, row⟩ := allUnary (posTarget a)
    have same : a = b := (unary_incoming_source G _ _ _ _ row (Or.inl (posEdge a))).trans
      (unary_incoming_source G _ _ _ _ row (Or.inr (eq ▸ negEdge b))).symm
    subst b
    exact unary_no_both_signs G _ _ _ _ row (posEdge a) (eq ▸ negEdge a)
  let positives := (List.finRange n).map posTarget
  let negatives := (List.finRange n).map negTarget
  have uniquePos : positives.Nodup := by
    unfold positives List.Nodup
    rw [List.pairwise_map]
    exact (List.nodup_finRange n).imp (fun different equal => different (posInjective _ _ equal))
  have uniqueNeg : negatives.Nodup := by
    unfold negatives List.Nodup
    rw [List.pairwise_map]
    exact (List.nodup_finRange n).imp (fun different equal => different (negInjective _ _ equal))
  have unique : (positives ++ negatives).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨uniquePos, uniqueNeg, ?_⟩
    intro a ha b hb
    obtain ⟨a', _, eqA⟩ := List.mem_map.mp ha
    obtain ⟨b', _, eqB⟩ := List.mem_map.mp hb
    intro eq
    exact disjointTargets a' b' (eqA.trans (eq.trans eqB.symm))
  have bound := unique.length_le_of_subset (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
  simp [positives, negatives] at bound
  omega

/-- In a finite minimal counterexample, unary dependency edges form an acyclic
    graph. A cyclic unary component has no incoming edge from elsewhere, so
    strong connectivity would force every vertex to be unary. -/
theorem unary_acyclic_minimum (G : Network (Fin n)) (conditions : FiniteMinimalConditions G) :
    acyclic (UnaryEdge G) := by
  classical
  intro u v edge back
  let S : Fin n → Prop := fun w => Reach (UnaryEdge G) u w ∧ Reach (UnaryEdge G) w u
  have hu : S u := ⟨Reach.refl u, Reach.refl u⟩
  have pred : ∀ i, S i → ∃ j, S j ∧ UnaryEdge G j i := by
    intro i hi
    rcases Reach.last_or_same hi.1 with eq | ⟨j, prefixPath, last⟩
    · subst i
      rcases Reach.last_or_same back with eq | ⟨j, prefixPath, last⟩
      · subst v
        exact ⟨u, hu, edge⟩
      · exact ⟨j, ⟨Reach.cons edge prefixPath, Reach.cons last (Reach.refl u)⟩, last⟩
    · exact ⟨j, ⟨prefixPath, Reach.cons last hi.2⟩, last⟩
  have all : ∀ i, S i := by
    intro i
    by_cases member : S i
    · exact member
    · obtain ⟨j, k, jOutside, kInside, incoming⟩ := conditions.outgoingToComplement (fun w => ¬ S w)
        ⟨i, member⟩ ⟨u, fun absent => absent hu⟩
      obtain ⟨source, inS, neg, row⟩ := pred k (Classical.not_not.mp kInside)
      have eq := unary_incoming_source G k source j neg row incoming
      exact False.elim (jOutside (eq ▸ inS))
  have allUnary : ∀ i, ∃ j s, UnaryRow G i j s := by
    intro i
    obtain ⟨j, _, s, row⟩ := pred i (all i)
    exact ⟨j, s, row⟩
  exact not_all_unary_minimum G conditions (by have h := u.isLt; omega)
    conditions.noPositiveLoop conditions.noNegativeLoop allUnary

/-- All predecessors reachable in a finite relation, used as a decreasing
    measure for an acyclic relation. -/
noncomputable def ancestors (edge : Fin n → Fin n → Prop) (i : Fin n) : List (Fin n) := by
  classical
  exact (List.finRange n).filter (fun j => decide (Reach edge j i))

theorem ancestors_mem (edge : Fin n → Fin n → Prop) (i j : Fin n) :
    j ∈ ancestors edge i ↔ Reach edge j i := by
  classical
  simp [ancestors, List.mem_finRange]

theorem ancestors_nodup (edge : Fin n → Fin n → Prop) (i : Fin n) :
    (ancestors edge i).Nodup := by
  classical
  exact List.Sublist.nodup List.filter_sublist (List.nodup_finRange n)

theorem ancestors_decrease (edge : Fin n → Fin n → Prop) (dag : acyclic edge) (j i : Fin n)
    (arc : edge j i) : (ancestors edge j).length < (ancestors edge i).length := by
  classical
  have iIn : i ∈ ancestors edge i := (ancestors_mem edge i i).mpr (Reach.refl i)
  have subset : ancestors edge j ⊆ (ancestors edge i).erase i := by
    intro a member
    have path := (ancestors_mem edge j a).mp member
    have ne : a ≠ i := fun eq => dag j i arc (eq ▸ path)
    exact (List.mem_erase_of_ne ne).mpr ((ancestors_mem edge i a).mpr (path.trans (Reach.cons arc (Reach.refl i))))
  have shorter := (ancestors_nodup edge j).length_le_of_subset subset
  simp only [List.length_erase, ite_eq_left iIn] at shorter
  have nonempty : 0 < (ancestors edge i).length := List.length_pos_iff_exists_mem.mpr ⟨i, iIn⟩
  omega

theorem finite_acyclic_wellFounded (edge : Fin n → Fin n → Prop) (dag : acyclic edge) : WellFounded edge :=
  Subrelation.wf (fun h => ancestors_decrease edge dag _ _ h) (measure (fun i => (ancestors edge i).length)).wf

/-- Construct the switching bits along the well-founded unary dependency
    relation, assigning false to every non-unary row. -/
noncomputable def normalizeMask (G : Network V) (wf : WellFounded (UnaryEdge G)) : V → Bool := by
  classical
  exact wf.fix fun i recur =>
    if h : ∃ j s, UnaryRow G i j s then
      let j := Classical.choose h
      let s := Classical.choose (Classical.choose_spec h)
      s ^^ recur j ⟨s, Classical.choose_spec (Classical.choose_spec h)⟩
    else false

theorem normalizeMask_nonunary (G : Network V) (wf : WellFounded (UnaryEdge G)) (i : V)
    (notUnary : ¬ ∃ j s, UnaryRow G i j s) : normalizeMask G wf i = false := by
  classical
  unfold normalizeMask
  rw [WellFounded.fix_eq, dite_eq_right notUnary]

theorem normalizeMask_unary (G : Network V) (wf : WellFounded (UnaryEdge G)) (i j : V) (s : Bool)
    (row : UnaryRow G i j s) : normalizeMask G wf i = (s ^^ normalizeMask G wf j) := by
  classical
  have h : ∃ j s, UnaryRow G i j s := ⟨j, s, row⟩
  unfold normalizeMask
  rw [WellFounded.fix_eq]
  simp only [dite_eq_left h]
  have selected := Classical.choose_spec (Classical.choose_spec h)
  obtain ⟨sameVertex, sameSign⟩ := unary_row_unique G i _ j _ s selected row
  rw [sameSign]
  exact congrArg (fun b : Bool => s ^^ b) (congrArg (normalizeMask G wf) sameVertex)

/-- A finite minimal counterexample admits a coordinate switching that
    makes every unary input positive while preserving the and-net class. -/
theorem normalize_minimal_unary_rows (G : Network (Fin n)) (conditions : FiniteMinimalConditions G) :
    ∃ mask : Fin n → Bool,
      (∀ i, mask i = true → ∃ j s, UnaryRow G i j s) ∧
      (∀ i j s, UnaryRow G i j s → UnaryRow (switchNetwork G mask) i j false) := by
  classical
  let wf := finite_acyclic_wellFounded (UnaryEdge G) (unary_acyclic_minimum G conditions)
  let mask := normalizeMask G wf
  refine ⟨mask, ?_, ?_⟩
  · intro i switched
    by_cases unary : ∃ j s, UnaryRow G i j s
    · exact unary
    · have zero := normalizeMask_nonunary G wf i unary
      change normalizeMask G wf i = true at switched
      rw [zero] at switched
      contradiction
  · intro i j s row
    have normalized := switch_unary_row G mask i j s row
    have equation : mask i = (s ^^ mask j) := normalizeMask_unary G wf i j s row
    have zero : ((s ^^ mask j) ^^ mask i) = false := by
      rw [equation]
      cases (s ^^ mask j) <;> rfl
    simpa [zero] using normalized

/-- The normalized network is still a counterexample and all its unary rows
    have positive input literals. -/
theorem normalized_minimum_counterexample (G : Network (Fin n)) (conditions : FiniteMinimalConditions G)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x) :
    ∃ H : Network (Fin n),
      (∀ a b, H.positive a b → ¬ H.negative a b) ∧ NoDerivativeNegativeCycle H ∧
      (∀ x, ¬ fixed H x) ∧ (∀ i j s, UnaryRow H i j s → s = false) := by
  obtain ⟨mask, switchedUnary, normalized⟩ := normalize_minimal_unary_rows G conditions
  refine ⟨switchNetwork G mask, ?_, switch_no_negative_cycle G mask switchedUnary noCycle, ?_, ?_⟩
  · intro a b positive negative
    cases ha : mask a <;> cases hb : mask b
    · exact disjoint a b (by simpa [switchNetwork, ha, hb] using positive)
        (by simpa [switchNetwork, ha, hb] using negative)
    · exact disjoint a b (by simpa [switchNetwork, ha, hb] using negative)
        (by simpa [switchNetwork, ha, hb] using positive)
    · exact disjoint a b (by simpa [switchNetwork, ha, hb] using negative)
        (by simpa [switchNetwork, ha, hb] using positive)
    · exact disjoint a b (by simpa [switchNetwork, ha, hb] using positive)
        (by simpa [switchNetwork, ha, hb] using negative)
  · intro x fixedH
    have switchedFixed : fixed (switchNetwork G mask) (switchState mask (switchState mask x)) := by
      rw [switch_state_involutive]
      exact fixedH
    exact noFixed _ ((switch_fixed_iff G mask switchedUnary (switchState mask x)).mp switchedFixed)
  · intro i j s row
    have original := switch_unary_row (switchNetwork G mask) mask i j s row
    rw [switch_network_involutive G mask] at original
    have positiveRow := normalized i j _ original
    exact (unary_row_unique _ i j j s false row positiveRow).2

theorem relabel_normalized_unary (G : Network (Fin n)) (r : VertexRelabel (Fin n) (Fin n))
    (normalized : ∀ i j s, UnaryRow G i j s → s = false) :
    ∀ i j s, UnaryRow (relabelNetwork G r) i j s → s = false := by
  intro i j s row
  apply normalized (r.forward i) (r.forward j) s
  constructor <;> intro a
  · have eq := row.1 (r.backward a)
    have mappedEq : r.backward a = j ↔ a = r.forward j := by
      constructor
      · intro eq
        exact (r.rightInverse a).symm.trans (congrArg r.forward eq)
      · intro eq
        rw [eq,r.leftInverse]
    simpa [relabelNetwork, r.rightInverse, mappedEq] using eq
  · have eq := row.2 (r.backward a)
    have mappedEq : r.backward a = j ↔ a = r.forward j := by
      constructor
      · intro eq
        exact (r.rightInverse a).symm.trans (congrArg r.forward eq)
      · intro eq
        rw [eq,r.leftInverse]
    simpa [relabelNetwork, r.rightInverse, mappedEq] using eq

#print axioms normalized_minimum_counterexample
#print axioms normalize_minimal_unary_rows
#print axioms unary_acyclic_minimum
#print axioms finite_acyclic_wellFounded

end AndNet
