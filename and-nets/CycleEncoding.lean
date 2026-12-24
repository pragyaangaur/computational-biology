module

public import PositiveClosure

@[expose] public section

namespace AndNet

/-- The consecutive directed edges of a walk, determined by its source list
    and final vertex. -/
def walkEdges : List V → V → List (V × V)
  | [], _ => []
  | a :: rest, final => (a, rest.headD final) :: walkEdges rest final

theorem MarkedWalk.start_eq_head {positive negative : V → V → Prop} {u v : V}
    {vertices : List V} {parity : Bool} (walk : MarkedWalk positive negative u v vertices parity) :
    u = vertices.headD v := by
  cases walk <;> rfl

/-- Every listed edge is present in the underlying signed graph. -/
theorem MarkedWalk.edges_present {positive negative : V → V → Prop} {u v : V}
    {vertices : List V} {parity : Bool} (walk : MarkedWalk positive negative u v vertices parity) :
    ∀ a b, (a,b) ∈ walkEdges vertices v → positive a b ∨ negative a b := by
  induction walk with
  | nil u => simp [walkEdges]
  | @pos s t w rest parity edge tail ih =>
    intro a b member
    simp only [walkEdges, ← tail.start_eq_head, List.mem_cons] at member
    rcases member with eq | member
    · cases eq
      exact Or.inl edge
    · exact ih a b member
  | @neg s t w rest parity edge tail ih =>
    intro a b member
    simp only [walkEdges, ← tail.start_eq_head, List.mem_cons] at member
    rcases member with eq | member
    · cases eq
      exact Or.inr edge
    · exact ih a b member

/-- If every global edge of a signed walk occurs locally at a state, then the
    signed walk also occurs at that state. Disjoint signs ensure the edge
    signs agree between the global and the local graph. -/
theorem MarkedWalk.localize (G : Network V) (x : V → Prop) {u v : V}
    {vertices : List V} {parity : Bool}
    (walk : MarkedWalk G.positive G.negative u v vertices parity)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (active : ∀ a b, (a,b) ∈ walkEdges vertices v → positiveLocal G x a b ∨ negativeLocal G x a b) :
    MarkedWalk (DerivativePositive G x) (DerivativeNegative G x) u v vertices parity := by
  induction walk with
  | nil u => exact MarkedWalk.nil u
  | @pos s t w rest parity edge tail ih =>
    have member : (s,t) ∈ walkEdges (s :: rest) w := by
      change (s,t) ∈ (s, rest.headD w) :: walkEdges rest w
      rw [← tail.start_eq_head]
      exact List.mem_cons_self
    have pos := (active s t member).resolve_right (fun negative => disjoint s t edge negative.1)
    refine MarkedWalk.pos (local_positive_derivative G x s t pos (disjoint s t edge)) (ih ?_)
    intro a b member
    exact active a b (List.mem_cons_of_mem _ member)
  | @neg s t w rest parity edge tail ih =>
    have member : (s,t) ∈ walkEdges (s :: rest) w := by
      change (s,t) ∈ (s, rest.headD w) :: walkEdges rest w
      rw [← tail.start_eq_head]
      exact List.mem_cons_self
    have neg := (active s t member).resolve_left (fun positive => disjoint s t positive.1 edge)
    refine MarkedWalk.neg (local_negative_derivative G x s t neg (fun pos => disjoint s t pos edge)) (ih ?_)
    intro a b member
    exact active a b (List.mem_cons_of_mem _ member)

/-- A delocalizing conflict consists of two non-predecessor literals with
    opposite requirements imposed on the same source coordinate. -/
def cycleConflict (G : Network V) (vertices : List V) (final : V) (j : V) : Prop :=
  requiredPositive G (fun a b => (a,b) ∈ walkEdges vertices final) j ∧
    requiredNegative G (fun a b => (a,b) ∈ walkEdges vertices final) j

/-- Every global negative simple cycle in an and-net with no negative local
    cycle must have a delocalizing conflict. This is the semantic condition
    encoded by the negative-cycle clauses. -/
theorem negative_cycle_has_conflict (G : Network V)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (u : V) (vertices : List V)
    (distinct : vertices.Nodup) (cycle : MarkedWalk G.positive G.negative u u vertices true) :
    ∃ j, cycleConflict G vertices u j := by
  classical
  by_cases conflict : ∃ j, cycleConflict G vertices u j
  · exact conflict
  · exfalso
    have h : ¬ ∃ j, requiredPositive G (fun a b => (a,b) ∈ walkEdges vertices u) j ∧
        requiredNegative G (fun a b => (a,b) ∈ walkEdges vertices u) j := conflict
    obtain ⟨state, active⟩ := (simultaneous_localization_iff G _ cycle.edges_present).mpr h
    have localCycle := cycle.localize G state disjoint active
    exact noCycle state u vertices distinct localCycle

/-- If a negative simple cycle has no internal conflict, the conflict that
    prevents it from being local must come from outside the cycle. -/
theorem negative_cycle_has_external_conflict (G : Network V)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (u : V) (vertices : List V)
    (distinct : vertices.Nodup) (cycle : MarkedWalk G.positive G.negative u u vertices true)
    (internalFree : ∀ j ∈ vertices, ¬ cycleConflict G vertices u j) :
    ∃ j, j ∉ vertices ∧ cycleConflict G vertices u j := by
  obtain ⟨j, conflict⟩ := negative_cycle_has_conflict G disjoint noCycle u vertices distinct cycle
  exact ⟨j, fun member => internalFree j member conflict, conflict⟩

/-- An internally local negative simple cycle is a global negative simple
    cycle whose source-coordinate conflicts all come from outside. -/
def InternalLocalNegativeCycle (G : Network V) (u : V) (vertices : List V) : Prop :=
  vertices.Nodup ∧ MarkedWalk G.positive G.negative u u vertices true ∧
    (∀ j ∈ vertices, ¬ cycleConflict G vertices u j)

/-- Once an internally local negative cycle exists, choosing a shortest one
    forces every shorter global negative simple cycle to have an internal
    conflict. This is the enhanced shorter-cycle constraint of the encoding. -/
theorem shortest_internal_cycle (G : Network V)
    (existsCycle : ∃ u vertices, InternalLocalNegativeCycle G u vertices) :
    ∃ u vertices, InternalLocalNegativeCycle G u vertices ∧
      ∀ w others, others.length < vertices.length → others.Nodup →
        MarkedWalk G.positive G.negative w w others true → ∃ j ∈ others, cycleConflict G others w j := by
  classical
  obtain ⟨u, vertices, cycle⟩ := existsCycle
  suffices h : ∀ n, ∀ (u : V) (vertices : List V), vertices.length = n →
      InternalLocalNegativeCycle G u vertices →
      ∃ u' vertices', InternalLocalNegativeCycle G u' vertices' ∧
        ∀ w others, others.length < vertices'.length → others.Nodup →
          MarkedWalk G.positive G.negative w w others true → ∃ j ∈ others, cycleConflict G others w j from
    h vertices.length u vertices rfl cycle
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u vertices length cycle
    by_cases shorter : ∃ w others, others.length < n ∧ InternalLocalNegativeCycle G w others
    · obtain ⟨w, others, less, otherCycle⟩ := shorter
      exact ih others.length less w others rfl otherCycle
    · refine ⟨u, vertices, cycle, ?_⟩
      intro w others less distinct negative
      by_cases internal : ∃ j ∈ others, cycleConflict G others w j
      · exact internal
      · exact False.elim (shorter ⟨w, others, by omega, distinct, negative,
          fun j member conflict => internal ⟨j, member, conflict⟩⟩)

/-- A shortest internally local negative simple cycle in a loopless finite
    counterexample has at least two vertices and omits its conflicting source. -/
theorem internal_cycle_length_bounds (G : Network (Fin n)) (u : Fin n) (vertices : List (Fin n))
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G)
    (noPositiveLoop : ∀ i, ¬ G.positive i i) (noNegativeLoop : ∀ i, ¬ G.negative i i)
    (cycle : InternalLocalNegativeCycle G u vertices) : 2 ≤ vertices.length ∧ vertices.length < n := by
  classical
  obtain ⟨distinct, negative, internalFree⟩ := cycle
  have nonempty : 0 < vertices.length := List.length_pos_iff.mpr negative.negative_nonempty
  obtain ⟨outside, missing, conflict⟩ := negative_cycle_has_external_conflict G disjoint noCycle u vertices distinct negative internalFree
  constructor
  · by_cases h : vertices.length = 1
    · exfalso
      obtain ⟨v, eq⟩ := List.length_eq_one_iff.mp h
      subst vertices
      have same : u = v := negative.start_eq_head
      subst v
      have present := negative.edges_present u u (by simp [walkEdges])
      exact present.elim (noPositiveLoop u) (noNegativeLoop u)
    · omega
  · have subset : vertices ⊆ (List.finRange n).erase outside := by
      intro j member
      have ne : j ≠ outside := by
        intro eq
        subst j
        exact missing member
      exact (List.mem_erase_of_ne ne).mpr (List.mem_finRange j)
    have le := distinct.length_le_of_subset subset
    simp [List.mem_finRange] at le
    have positiveN := outside.isLt
    omega

#print axioms shortest_internal_cycle
#print axioms internal_cycle_length_bounds
#print axioms negative_cycle_has_conflict
#print axioms negative_cycle_has_external_conflict

end AndNet
