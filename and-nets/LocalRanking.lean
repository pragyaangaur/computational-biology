module

public import PositiveClosure

@[expose] public section

namespace AndNet

def unsignedEdge (positive negative : V → V → Prop) (u v : V) : Prop :=
  positive u v ∨ negative u v

theorem signed_walk_reachable {positive negative : V → V → Prop} {u v : V} {parity : Bool}
    (walk : SignedWalk positive negative u v parity) : Reach (unsignedEdge positive negative) u v := by
  induction walk with
  | nil => exact Reach.refl _
  | pos edge _ ih => exact Reach.cons (Or.inl edge) ih
  | neg edge _ ih => exact Reach.cons (Or.inr edge) ih

theorem reachable_signed_walk {positive negative : V → V → Prop} {u v : V}
    (path : Reach (unsignedEdge positive negative) u v) : ∃ parity, SignedWalk positive negative u v parity := by
  induction path with
  | refl => exact ⟨false,SignedWalk.nil _⟩
  | cons edge _ ih =>
    obtain ⟨p,walk⟩ := ih
    rcases edge with pos | neg
    · exact ⟨p,SignedWalk.pos pos walk⟩
    · exact ⟨!p,SignedWalk.neg neg walk⟩

theorem signed_walk_append {positive negative : V → V → Prop} {u v w : V} {p q : Bool}
    (first : SignedWalk positive negative u v p) (second : SignedWalk positive negative v w q) :
    SignedWalk positive negative u w (p ^^ q) := by
  induction first with
  | nil => simpa using second
  | pos edge _ ih => exact SignedWalk.pos edge (ih second)
  | @neg a b c parity edge _ ih =>
    have walk := SignedWalk.neg edge (ih second)
    cases parity <;> cases q <;> exact walk

theorem parity_unique_in_component {positive negative : V → V → Prop}
    (noClosed : ∀ u, ¬ SignedWalk positive negative u u true)
    {u v : V} {p q : Bool}
    (first : SignedWalk positive negative u v p) (second : SignedWalk positive negative u v q)
    (back : Reach (unsignedEdge positive negative) v u) : p = q := by
  obtain ⟨r,returnWalk⟩ := reachable_signed_walk back
  have closedFirst := signed_walk_append first returnWalk
  have closedSecond := signed_walk_append second returnWalk
  cases p <;> cases q <;> cases r
  all_goals first | rfl | exact False.elim (noClosed u closedFirst) | exact False.elim (noClosed u closedSecond)

noncomputable def localAncestors (positive negative : Fin n → Fin n → Prop) (v : Fin n) :
    List (Fin n) := by
  classical
  exact (List.finRange n).filter (fun u => decide (Reach (unsignedEdge positive negative) u v))

theorem local_ancestor_mem (positive negative : Fin n → Fin n → Prop) (u v : Fin n) :
    u ∈ localAncestors positive negative v ↔ Reach (unsignedEdge positive negative) u v := by
  classical
  simp [localAncestors]

theorem local_ancestor_unique (positive negative : Fin n → Fin n → Prop) (v : Fin n) :
    (localAncestors positive negative v).Nodup := by
  unfold localAncestors
  exact (List.nodup_finRange n).filter _

/-- The number of unsigned ancestors is nondecreasing along every arc,
and strictly increases if the endpoints lie in distinct SCCs. -/
theorem local_rank_monotone (positive negative : Fin n → Fin n → Prop) (u v : Fin n)
    (edge : unsignedEdge positive negative u v) :
    (localAncestors positive negative u).length ≤ (localAncestors positive negative v).length := by
  apply (local_ancestor_unique positive negative u).length_le_of_subset
  intro j member
  exact (local_ancestor_mem positive negative j v).mpr
    (Reach.trans ((local_ancestor_mem positive negative j u).mp member) (Reach.cons edge (Reach.refl v)))

theorem local_rank_strict (positive negative : Fin n → Fin n → Prop) (u v : Fin n)
    (edge : unsignedEdge positive negative u v)
    (noBack : ¬ Reach (unsignedEdge positive negative) v u) :
    (localAncestors positive negative u).length < (localAncestors positive negative v).length := by
  have fresh : v ∉ localAncestors positive negative u :=
    fun member => noBack ((local_ancestor_mem positive negative v u).mp member)
  have unique : (v :: localAncestors positive negative u).Nodup :=
    List.nodup_cons.mpr ⟨fresh,local_ancestor_unique positive negative u⟩
  have subset : (v :: localAncestors positive negative u) ⊆ localAncestors positive negative v := by
    intro j member
    rcases List.mem_cons.mp member with eq | belongs
    · subst j
      exact (local_ancestor_mem positive negative v v).mpr (Reach.refl v)
    · exact (local_ancestor_mem positive negative j v).mpr
        (Reach.trans ((local_ancestor_mem positive negative j u).mp belongs) (Reach.cons edge (Reach.refl v)))
  have lengths := unique.length_le_of_subset subset
  simp only [List.length_cons] at lengths
  omega

def Component (edge : V → V → Prop) (u v : V) : Prop :=
  Reach edge u v ∧ Reach edge v u

theorem component_minimum_exists (edge : Fin n → Fin n → Prop) (v : Fin n) :
    ∃ r, Component edge r v ∧ ∀ w, Component edge w v → r.val ≤ w.val := by
  classical
  suffices aux : ∀ k : Nat, ∀ r : Fin n, r.val = k → Component edge r v →
      ∃ s, Component edge s v ∧ ∀ w, Component edge w v → s.val ≤ w.val from
    aux v.val v rfl ⟨Reach.refl v,Reach.refl v⟩
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro r equal belongs
    by_cases lower : ∃ w, Component edge w v ∧ w.val < k
    · obtain ⟨w,member,less⟩ := lower
      exact ih w.val less w rfl member
    · refine ⟨r,belongs,?_⟩
      intro w member
      by_cases order : r.val ≤ w.val
      · exact order
      · exact False.elim (lower ⟨w,member,by omega⟩)

noncomputable def componentRepresentative (edge : Fin n → Fin n → Prop) (v : Fin n) : Fin n :=
  Classical.choose (component_minimum_exists edge v)

theorem representative_spec (edge : Fin n → Fin n → Prop) (v : Fin n) :
    Component edge (componentRepresentative edge v) v ∧
      ∀ w, Component edge w v → (componentRepresentative edge v).val ≤ w.val :=
  Classical.choose_spec (component_minimum_exists edge v)

theorem component_representative_equal (edge : Fin n → Fin n → Prop) (u v : Fin n)
    (same : Component edge u v) : componentRepresentative edge u = componentRepresentative edge v := by
  have ru := representative_spec edge u
  have rv := representative_spec edge v
  have inV : Component edge (componentRepresentative edge u) v :=
    ⟨Reach.trans ru.1.1 same.1,Reach.trans same.2 ru.1.2⟩
  have inU : Component edge (componentRepresentative edge v) u :=
    ⟨Reach.trans rv.1.1 same.2,Reach.trans same.1 rv.1.2⟩
  exact Fin.ext (Nat.le_antisymm (ru.2 _ inU) (rv.2 _ inV))

noncomputable def localColor (positive negative : Fin n → Fin n → Prop) (v : Fin n) : Bool := by
  classical
  exact decide (SignedWalk positive negative (componentRepresentative (unsignedEdge positive negative) v) v true)

theorem local_color_path (positive negative : Fin n → Fin n → Prop)
    (noClosed : ∀ u, ¬ SignedWalk positive negative u u true) (v : Fin n) :
    SignedWalk positive negative (componentRepresentative (unsignedEdge positive negative) v) v
      (localColor positive negative v) := by
  classical
  have same := (representative_spec (unsignedEdge positive negative) v).1
  obtain ⟨sign,walk⟩ := reachable_signed_walk same.1
  cases sign
  · have absent : ¬ SignedWalk positive negative (componentRepresentative (unsignedEdge positive negative) v) v true := by
      intro other
      have impossible := parity_unique_in_component noClosed walk other same.2
      contradiction
    simpa [localColor,absent] using walk
  · simp [localColor,walk]

/-- Every arc within a strongly connected component respects a common sign
coloring if the graph has no negative closed walk. -/
theorem local_color_edge (positive negative : Fin n → Fin n → Prop)
    (noClosed : ∀ u, ¬ SignedWalk positive negative u u true) (u v : Fin n)
    (same : Component (unsignedEdge positive negative) u v) :
    (positive u v → localColor positive negative u = localColor positive negative v) ∧
    (negative u v → (!(localColor positive negative u)) = localColor positive negative v) := by
  have rep := component_representative_equal _ u v same
  have fromU := local_color_path positive negative noClosed u
  have fromV := local_color_path positive negative noClosed v
  rw [rep] at fromU
  have back := (representative_spec (unsignedEdge positive negative) v).1.2
  constructor
  · intro edge
    have one : SignedWalk positive negative u v false := SignedWalk.pos edge (SignedWalk.nil v)
    have path := signed_walk_append fromU one
    have eq := parity_unique_in_component noClosed path fromV back
    simpa using eq
  · intro edge
    have one : SignedWalk positive negative u v true := SignedWalk.neg edge (SignedWalk.nil v)
    have path := signed_walk_append fromU one
    have eq := parity_unique_in_component noClosed path fromV back
    cases color : localColor positive negative u <;> simp [color] at eq ⊢ <;> exact eq

/-- The ranks and colors witnessing the absence of negative local cycles. -/
def RankColor (positive negative : V → V → Prop) (bound : Nat)
    (rank : V → Nat) (color : V → Bool) : Prop :=
  (∀ i, rank i ≤ bound) ∧
  (∀ u v, unsignedEdge positive negative u v → rank u ≤ rank v) ∧
  (∀ u v, positive u v → rank u = rank v → color u = color v) ∧
  (∀ u v, negative u v → rank u = rank v → (!(color u)) = color v)

theorem rank_color_exists (positive negative : Fin n → Fin n → Prop)
    (noClosed : ∀ u, ¬ SignedWalk positive negative u u true) :
    ∃ rank color, RankColor positive negative n rank color := by
  classical
  let rank := fun i => (localAncestors positive negative i).length
  let color := localColor positive negative
  refine ⟨rank,color,?_,?_,?_,?_⟩
  · intro i
    unfold rank localAncestors
    simpa using List.length_filter_le (fun u : Fin n => decide (Reach (unsignedEdge positive negative) u i))
      (List.finRange n)
  · exact local_rank_monotone positive negative
  · intro u v edge sameRank
    have forward : Reach (unsignedEdge positive negative) u v := Reach.cons (Or.inl edge) (Reach.refl v)
    have back : Reach (unsignedEdge positive negative) v u := by
      by_cases back : Reach (unsignedEdge positive negative) v u
      · exact back
      · have strict := local_rank_strict positive negative u v (Or.inl edge) back
        exact False.elim (Nat.ne_of_lt strict sameRank)
    exact (local_color_edge positive negative noClosed u v ⟨forward,back⟩).1 edge
  · intro u v edge sameRank
    have forward : Reach (unsignedEdge positive negative) u v := Reach.cons (Or.inr edge) (Reach.refl v)
    have back : Reach (unsignedEdge positive negative) v u := by
      by_cases back : Reach (unsignedEdge positive negative) v u
      · exact back
      · have strict := local_rank_strict positive negative u v (Or.inr edge) back
        exact False.elim (Nat.ne_of_lt strict sameRank)
    exact (local_color_edge positive negative noClosed u v ⟨forward,back⟩).2 edge

#print axioms local_rank_strict
#print axioms local_color_edge
#print axioms rank_color_exists

end AndNet
