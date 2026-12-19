module

public import ActivationRanking
public import CycleAnchor

@[expose] public section

namespace AndNet

/-- Retain the positive-input target rows of a walk. A predecessor after
its target in the positive topological order cannot be a positive input,
so it need not be omitted from the activation state. -/
def cycleActivationKeys (n roots : Nat) (vertices : List (Fin n)) (final : Fin n) :
    List (Fin n × Option (Fin n)) :=
  ((walkEdges vertices final).filter fun edge => roots ≤ edge.2.val).map fun edge =>
    (edge.2,if edge.1.val < edge.2.val then some edge.1 else none)

theorem cycle_activation_state_iff (G : Network (Fin n)) (roots : Nat)
    (order : ∀ j i, G.positive j i → j.val < i.val)
    (root : ∀ i, i.val < roots → ∀ j, ¬ G.positive j i)
    (vertices : List (Fin n)) (final k : Fin n) :
    unionActivationState G (cycleActivationKeys n roots vertices final) k ↔
      requiredPositive G (fun a b => (a,b) ∈ walkEdges vertices final) k := by
  classical
  constructor
  · rintro ⟨key,member,positive,notOmitted⟩
    obtain ⟨⟨a,b⟩,edge,rfl⟩ := List.mem_map.mp member
    have ne : k ≠ a := by
      intro same
      subst k
      have before := order a b positive
      simp [before] at notOmitted
    exact ⟨a,b,(List.mem_filter.mp edge).1,ne,positive⟩
  · rintro ⟨a,b,edge,ne,positive⟩
    have nonroot : roots ≤ b.val := by
      by_cases earlier : b.val < roots
      · exact False.elim (root b earlier k positive)
      · omega
    refine ⟨(b,if a.val < b.val then some a else none),List.mem_map.mpr ?_,positive,?_⟩
    · exact ⟨(a,b),List.mem_filter.mpr ⟨edge,decide_eq_true nonroot⟩,rfl⟩
    · by_cases earlier : a.val < b.val
      · simpa [earlier] using Ne.symm ne
      · simp [earlier]

theorem cycle_activation_key_valid (roots : Nat) (vertices : List (Fin n)) (final : Fin n)
    (key : Fin n × Option (Fin n)) (member : key ∈ cycleActivationKeys n roots vertices final) :
    roots ≤ key.1.val ∧ ∀ j, key.2 = some j → j.val < key.1.val := by
  obtain ⟨⟨a,b⟩,edge,rfl⟩ := List.mem_map.mp member
  refine ⟨of_decide_eq_true (List.mem_filter.mp edge).2,?_⟩
  intro j omitted
  by_cases before : a.val < b.val
  · simp [before] at omitted
    subst j
    exact before
  · simp [before] at omitted

theorem walkEdges_target_list (a : V) (rest : List V) (final : V) :
    (walkEdges (a :: rest) final).map Prod.snd = rest ++ [final] := by
  induction rest generalizing a with
  | nil => rfl
  | cons b rest ih =>
    change b :: (walkEdges (b :: rest) final).map Prod.snd = b :: (rest ++ [final])
    rw [ih]

theorem cycle_activation_targets_nodup (roots : Nat) (vertices : List (Fin n)) (start : Fin n)
    (closed : vertices.headD start = start) (distinct : vertices.Nodup) :
    ((cycleActivationKeys n roots vertices start).map Prod.fst).Nodup := by
  have targets : ((walkEdges vertices start).map Prod.snd).Nodup := by
    cases vertices with
    | nil => simp [walkEdges]
    | cons a rest =>
      have same : a = start := closed
      subst start
      rw [walkEdges_target_list]
      exact List.perm_append_comm.nodup_iff.mpr (by simpa using distinct)
  have filtered := targets.filter (fun i : Fin n => decide (roots ≤ i.val))
  rw [List.filter_map] at filtered
  simpa [cycleActivationKeys,List.map_map,Function.comp_def] using filtered

theorem two_target_keys_short (roots : Nat) (data : List (Fin n × Option (Fin n)))
    (high : n ≤ roots + 2) (distinct : (data.map Prod.fst).Nodup)
    (valid : ∀ key ∈ data, roots ≤ key.1.val) : data.length ≤ 2 := by
  cases data with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b rest =>
      cases rest with
      | nil => simp
      | cons c rest =>
        have aBound := valid a (by simp)
        have bBound := valid b (by simp)
        have cBound := valid c (by simp)
        simp only [List.map_cons] at distinct
        have first := List.nodup_cons.mp distinct
        have second := List.nodup_cons.mp first.2
        have ab : a.1.val ≠ b.1.val := fun h => first.1 (by simp [Fin.ext h])
        have ac : a.1.val ≠ c.1.val := fun h => first.1 (by simp [Fin.ext h])
        have bc : b.1.val ≠ c.1.val := fun h => second.1 (by simp [Fin.ext h])
        have aTop := a.1.isLt
        have bTop := b.1.isLt
        have cTop := c.1.isLt
        omega

theorem MarkedWalk.map_edge_predicates {positive negative positive' negative' : V → V → Prop}
    {u v : V} {vertices : List V} {parity : Bool}
    (walk : MarkedWalk positive negative u v vertices parity)
    (positiveMap : ∀ a b, positive a b → positive' a b)
    (negativeMap : ∀ a b, negative a b → negative' a b) :
    MarkedWalk positive' negative' u v vertices parity := by
  induction walk with
  | nil u => exact MarkedWalk.nil u
  | pos edge tail ih => exact MarkedWalk.pos (positiveMap _ _ edge) ih
  | neg edge tail ih => exact MarkedWalk.neg (negativeMap _ _ edge) ih

/-- A local derivative cycle remains local when all coordinates except
its required-positive ones are set to zero. -/
theorem cycle_localizes_at_required_positive (G : Network V) (x : V → Prop)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (u : V) (vertices : List V) (cycle : MarkedWalk (DerivativePositive G x) (DerivativeNegative G x) u u vertices true) :
    MarkedWalk
      (DerivativePositive G (requiredPositive G (fun a b => (a,b) ∈ walkEdges vertices u)))
      (DerivativeNegative G (requiredPositive G (fun a b => (a,b) ∈ walkEdges vertices u))) u u vertices true := by
  let state := requiredPositive G (fun a b => (a,b) ∈ walkEdges vertices u)
  have active : ∀ a b, (a,b) ∈ walkEdges vertices u → positiveLocal G x a b ∨ negativeLocal G x a b := by
    intro a b member
    rcases cycle.edges_present a b member with positive | negative
    · exact Or.inl (derivative_positive_local G x a b positive).1
    · exact Or.inr (derivative_negative_local G x a b negative).1
  have subset : ∀ k, state k → x k := by
    rintro k ⟨a,b,member,different,positive⟩
    rcases active a b member with h | h
    · exact h.2.1 k different positive
    · exact h.2.1 k different positive
  have global := cycle.map_edge_predicates
    (fun a b edge => (derivative_positive_local G x a b edge).1.1)
    (fun a b edge => (derivative_negative_local G x a b edge).1.1)
  apply global.localize G state disjoint
  intro a b member
  have required : ∀ k, k ≠ a → G.positive k b → state k :=
    fun k ne positive => ⟨a,b,member,ne,positive⟩
  rcases active a b member with h | h
  · exact Or.inl ⟨h.1,required,fun k ne negative present => h.2.2 k ne negative (subset k present)⟩
  · exact Or.inr ⟨h.1,required,fun k ne negative present => h.2.2 k ne negative (subset k present)⟩

/-- If all but at most two coordinates have no positive inputs, every
negative local derivative cycle is local at zero, at a single row's
activation state, or at the union of two such states. -/
theorem negative_cycle_relocalizes_at_two_rows (G : Network (Fin n)) (roots : Nat)
    (high : n ≤ roots + 2) (order : ∀ j i, G.positive j i → j.val < i.val)
    (root : ∀ i, i.val < roots → ∀ j, ¬ G.positive j i)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (x : Fin n → Prop) (u : Fin n) (vertices : List (Fin n)) (distinct : vertices.Nodup)
    (cycle : MarkedWalk (DerivativePositive G x) (DerivativeNegative G x) u u vertices true) :
    ∃ data : List (Fin n × Option (Fin n)), data.length ≤ 2 ∧ (data.map Prod.fst).Nodup ∧
      (∀ key ∈ data, roots ≤ key.1.val ∧ ∀ j, key.2 = some j → j.val < key.1.val) ∧
      MarkedWalk (DerivativePositive G (unionActivationState G data))
        (DerivativeNegative G (unionActivationState G data)) u u vertices true := by
  let data := cycleActivationKeys n roots vertices u
  have unique := cycle_activation_targets_nodup roots vertices u cycle.start_eq_head.symm distinct
  have valid := cycle_activation_key_valid roots vertices u
  have short := two_target_keys_short roots data high unique (fun key member => (valid key member).1)
  refine ⟨data,short,unique,valid,?_⟩
  have same : unionActivationState G data = requiredPositive G (fun a b => (a,b) ∈ walkEdges vertices u) := by
    funext k
    exact propext (cycle_activation_state_iff G roots order root vertices u k)
  rw [same]
  exact cycle_localizes_at_required_positive G x disjoint u vertices cycle

#print axioms negative_cycle_relocalizes_at_two_rows

end AndNet
