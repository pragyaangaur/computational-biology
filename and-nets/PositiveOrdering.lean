module

public import Ordering
public import MinimalEncoding

@[expose] public section

namespace AndNet

noncomputable def positiveAncestors (G : Network (Fin n)) (v : Fin n) : List (Fin n) := by
  classical
  exact (List.finRange n).filter (fun u => decide (Reach G.positive u v))

theorem positive_ancestor_mem (G : Network (Fin n)) (u v : Fin n) :
    u ∈ positiveAncestors G v ↔ Reach G.positive u v := by
  classical
  simp [positiveAncestors]

theorem positive_ancestor_unique (G : Network (Fin n)) (v : Fin n) :
    (positiveAncestors G v).Nodup := by
  unfold positiveAncestors
  exact (List.nodup_finRange n).filter _

/-- Every positive edge strictly increases the number of positive ancestors. -/
theorem positive_ancestor_count_lt (G : Network (Fin n)) (acyclicG : acyclic G.positive)
    (u v : Fin n) (edge : G.positive u v) :
    (positiveAncestors G u).length < (positiveAncestors G v).length := by
  have fresh : v ∉ positiveAncestors G u := fun member =>
    acyclicG u v edge ((positive_ancestor_mem G v u).mp member)
  have unique : (v :: positiveAncestors G u).Nodup :=
    List.nodup_cons.mpr ⟨fresh, positive_ancestor_unique G u⟩
  have subset : (v :: positiveAncestors G u) ⊆ positiveAncestors G v := by
    intro j member
    rcases List.mem_cons.mp member with equal | ancestor
    · subst j
      exact (positive_ancestor_mem G v v).mpr (Reach.refl v)
    · exact (positive_ancestor_mem G j v).mpr
        (Reach.trans ((positive_ancestor_mem G j u).mp ancestor) (Reach.cons edge (Reach.refl v)))
  have lengths := unique.length_le_of_subset subset
  simp only [List.length_cons] at lengths
  omega

/-- A vertex with no positive inputs has exactly itself as positive ancestor. -/
theorem root_ancestor_count (G : Network (Fin n)) (acyclicG : acyclic G.positive) (v : Fin n) :
    (positiveAncestors G v).length = 1 ↔ ∀ u, ¬ G.positive u v := by
  classical
  constructor
  · intro count u edge
    by_cases eq : u = v
    · subst u
      exact acyclicG v v edge (Reach.refl v)
    · have first := (positive_ancestor_mem G u v).mpr (Reach.cons edge (Reach.refl v))
      have second := (positive_ancestor_mem G v v).mpr (Reach.refl v)
      have subset : [u,v] ⊆ positiveAncestors G v := by
        intro j mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with h | h <;> subst j <;> assumption
      have unique : [u,v].Nodup := by simp [eq]
      have lengths := unique.length_le_of_subset subset
      simp [count] at lengths
  · intro noInput
    have only : ∀ u, u ∈ positiveAncestors G v ↔ u ∈ [v] := by
      intro u
      rw [positive_ancestor_mem, List.mem_singleton]
      constructor
      · intro path
        rcases Reach.last_or_same path with eq | ⟨j,_,edge⟩
        · exact eq
        · exact False.elim (noInput j edge)
      · intro eq
        subst u
        exact Reach.refl v
    simpa using ((List.perm_ext_iff_of_nodup (positive_ancestor_unique G v) (by simp)).mpr only).length_eq

theorem positive_ancestor_count_nonzero (G : Network (Fin n)) (v : Fin n) :
    0 < (positiveAncestors G v).length := by
  have member := (positive_ancestor_mem G v v).mpr (Reach.refl v)
  exact List.length_pos_of_mem member

theorem relabel_root_iff (G : Network (Fin n)) (r : VertexRelabel (Fin n) (Fin n)) (v : Fin n) :
    (∀ u, ¬ (relabelNetwork G r).positive u v) ↔ ∀ u, ¬ G.positive u (r.forward v) := by
  constructor
  · intro absent u edge
    apply absent (r.backward u)
    simpa [relabelNetwork, r.rightInverse] using edge
  · intro absent u edge
    exact absent (r.forward u) edge

/-- An acyclic positive dependency graph can be relabeled so all its positive
edges enter higher labels. -/
theorem positive_order_with_sorted_degree_exists (G : Network (Fin n)) (acyclicG : acyclic G.positive) :
    ∃ r : VertexRelabel (Fin n) (Fin n),
      (∀ i j, (relabelNetwork G r).positive i j → i.val < j.val) ∧
      (∀ i j, i.val < j.val → (∀ u, ¬ (relabelNetwork G r).positive u j) →
        ∀ u, ¬ (relabelNetwork G r).positive u i) ∧
      (∀ i j : Fin n, i.val < j.val →
        (positiveAncestors G (r.forward i)).length ≤ (positiveAncestors G (r.forward j)).length ∧
        ((positiveAncestors G (r.forward i)).length = (positiveAncestors G (r.forward j)).length →
          negativeIndegree G (r.forward i) ≤ negativeIndegree G (r.forward j))) := by
  classical
  obtain ⟨r, _, packed⟩ := sorting_preserves_prefix n 0 (Nat.zero_le n)
    (fun v => (positiveAncestors G v).length * (n+1) + negativeIndegree G v)
  have sorted : ∀ i j : Fin n, i.val < j.val →
      (positiveAncestors G (r.forward i)).length ≤ (positiveAncestors G (r.forward j)).length ∧
      ((positiveAncestors G (r.forward i)).length = (positiveAncestors G (r.forward j)).length →
        negativeIndegree G (r.forward i) ≤ negativeIndegree G (r.forward j)) := by
    intro i j order
    exact packed_order (n+1) _ _ _ _ (by have := negativeIndegree_bound G (r.forward i); omega)
      (by have := negativeIndegree_bound G (r.forward j); omega) (packed i j (Nat.zero_le _) order)
  refine ⟨r, ?_, ?_, sorted⟩
  · intro i j edge
    have strict := positive_ancestor_count_lt G acyclicG (r.forward i) (r.forward j) edge
    by_cases ordered : i.val < j.val
    · exact ordered
    exfalso
    have opposite : j.val ≤ i.val := by omega
    rcases Nat.eq_or_lt_of_le opposite with eq | greater
    · have same : i = j := Fin.ext eq.symm
      rw [same] at strict
      exact (Nat.lt_irrefl _) strict
    · have ordered := (sorted j i greater).1
      omega

  · intro i j before root
    have rootOld := (relabel_root_iff G r j).mp root
    have count := (root_ancestor_count G acyclicG (r.forward j)).mpr rootOld
    have ordered := (sorted i j before).1
    have nonzero := positive_ancestor_count_nonzero G (r.forward i)
    have countI : (positiveAncestors G (r.forward i)).length = 1 := by omega
    exact (relabel_root_iff G r i).mpr
      ((root_ancestor_count G acyclicG (r.forward i)).mp countI)

theorem positive_order_with_sorted_ancestors_exists (G : Network (Fin n)) (acyclicG : acyclic G.positive) :
    ∃ r : VertexRelabel (Fin n) (Fin n),
      (∀ i j, (relabelNetwork G r).positive i j → i.val < j.val) ∧
      (∀ i j, i.val < j.val → (∀ u, ¬ (relabelNetwork G r).positive u j) →
        ∀ u, ¬ (relabelNetwork G r).positive u i) ∧
      (∀ i j : Fin n, i.val < j.val →
        (positiveAncestors G (r.forward i)).length ≤ (positiveAncestors G (r.forward j)).length) := by
  obtain ⟨r,topo,down,sorted⟩ := positive_order_with_sorted_degree_exists G acyclicG
  exact ⟨r,topo,down,fun i j before => (sorted i j before).1⟩

theorem positive_order_and_root_prefix_exists (G : Network (Fin n)) (acyclicG : acyclic G.positive) :
    ∃ r : VertexRelabel (Fin n) (Fin n),
      (∀ i j, (relabelNetwork G r).positive i j → i.val < j.val) ∧
      (∀ i j, i.val < j.val → (∀ u, ¬ (relabelNetwork G r).positive u j) →
        ∀ u, ¬ (relabelNetwork G r).positive u i) := by
  obtain ⟨r,topo,down,_⟩ := positive_order_with_sorted_ancestors_exists G acyclicG
  exact ⟨r,topo,down⟩

theorem positive_topological_order_exists (G : Network (Fin n)) (acyclicG : acyclic G.positive) :
    ∃ r : VertexRelabel (Fin n) (Fin n),
      ∀ i j, (relabelNetwork G r).positive i j → i.val < j.val := by
  obtain ⟨r, topo, _⟩ := positive_order_and_root_prefix_exists G acyclicG
  exact ⟨r,topo⟩

/-- A downward-closed predicate on the ordered finite labels is a initialSegment. -/
theorem finite_prefix_exists (P : Fin n → Prop)
    (initialSegment : ∀ i j, i.val < j.val → P j → P i) :
    ∃ k ≤ n, ∀ i, P i ↔ i.val < k := by
  classical
  by_cases all : ∀ i, P i
  · exact ⟨n, Nat.le_refl n, fun i => ⟨fun _ => i.isLt, fun _ => all i⟩⟩
  · have missing : ∃ i, ¬ P i := by
      by_cases noMissing : ∃ i, ¬ P i
      · exact noMissing
      · exact False.elim (all fun i => by
          by_cases holds : P i
          · exact holds
          · exact False.elim (noMissing ⟨i,holds⟩))
    obtain ⟨first, absent, least⟩ := minimum_nat_key (fun i : Fin n => ¬ P i) Fin.val missing
    refine ⟨first.val, Nat.le_of_lt first.isLt, fun i => ⟨?_, ?_⟩⟩
    · intro present
      by_cases before : i.val < first.val
      · exact before
      · exfalso
        by_cases eq : i = first
        · exact absent (eq ▸ present)
        · have lt : first.val < i.val := by
            have ne : i.val ≠ first.val := fun h => eq (Fin.ext h)
            omega
          exact absent (initialSegment first i lt present)
    · intro before
      by_cases present : P i
      · exact present
      · exact False.elim (Nat.not_le_of_lt before (least i present))

theorem positive_root_partition_exists (G : Network (Fin n)) (acyclicG : acyclic G.positive) :
    ∃ (r : VertexRelabel (Fin n) (Fin n)) (k : Nat), k ≤ n ∧
      (∀ i j, (relabelNetwork G r).positive i j → i.val < j.val) ∧
      (∀ i, (∀ u, ¬ (relabelNetwork G r).positive u i) ↔ i.val < k) := by
  obtain ⟨r, topo, down⟩ := positive_order_and_root_prefix_exists G acyclicG
  obtain ⟨k, bound, initialSegment⟩ := finite_prefix_exists
    (fun i => ∀ u, ¬ (relabelNetwork G r).positive u i) down
  exact ⟨r,k,bound,topo,initialSegment⟩

theorem relabel_positive_reach (G : Network B) (r : VertexRelabel A B) (i j : A) :
    Reach (relabelNetwork G r).positive i j ↔ Reach G.positive (r.forward i) (r.forward j) := by
  constructor
  · intro path
    induction path with
    | refl => exact Reach.refl _
    | cons edge _ ih => exact Reach.cons edge ih
  · intro path
    have mapped : ∀ u v, Reach G.positive u v →
        Reach (relabelNetwork G r).positive (r.backward u) (r.backward v) := by
      intro u v reach
      induction reach with
      | refl => exact Reach.refl _
      | cons edge _ ih =>
        exact Reach.cons (by simpa [relabelNetwork,r.rightInverse] using edge) ih
    simpa [r.leftInverse] using mapped _ _ path

theorem relabel_positive_ancestor_count (G : Network (Fin n)) (r : VertexRelabel (Fin n) (Fin n)) (i : Fin n) :
    (positiveAncestors (relabelNetwork G r) i).length =
      (positiveAncestors G (r.forward i)).length := by
  classical
  unfold positiveAncestors
  have perm := (relabel_finRange_perm r).filter (fun j => decide (Reach G.positive j (r.forward i)))
  rw [List.filter_map] at perm
  have same : (fun j : Fin n => decide (Reach (relabelNetwork G r).positive j i)) =
      (fun j : Fin n => decide (Reach G.positive (r.forward j) (r.forward i))) := by
    funext j
    apply Bool.eq_iff_iff.mpr
    simp [relabel_positive_reach]
  rw [same]
  simpa [Function.comp_def] using perm.length_eq

theorem positive_sorted_root_partition_exists (G : Network (Fin n)) (acyclicG : acyclic G.positive) :
    ∃ (r : VertexRelabel (Fin n) (Fin n)) (k : Nat), k ≤ n ∧
      (∀ i j, (relabelNetwork G r).positive i j → i.val < j.val) ∧
      (∀ i, (∀ u, ¬ (relabelNetwork G r).positive u i) ↔ i.val < k) ∧
      (∀ i j : Fin n, i.val < j.val → (positiveAncestors (relabelNetwork G r) i).length ≤
        (positiveAncestors (relabelNetwork G r) j).length) := by
  obtain ⟨r,topo,down,sorted⟩ := positive_order_with_sorted_ancestors_exists G acyclicG
  obtain ⟨k,bound,initialSegment⟩ := finite_prefix_exists (fun i => ∀ u, ¬ (relabelNetwork G r).positive u i) down
  exact ⟨r,k,bound,topo,initialSegment,fun i j before => by
    rw [relabel_positive_ancestor_count,relabel_positive_ancestor_count]
    exact sorted i j before⟩

theorem positive_degree_sorted_root_partition_exists (G : Network (Fin n)) (acyclicG : acyclic G.positive) :
    ∃ (r : VertexRelabel (Fin n) (Fin n)) (k : Nat), k ≤ n ∧
      (∀ i j, (relabelNetwork G r).positive i j → i.val < j.val) ∧
      (∀ i, (∀ u, ¬ (relabelNetwork G r).positive u i) ↔ i.val < k) ∧
      (∀ i j : Fin n, i.val < j.val →
        (positiveAncestors (relabelNetwork G r) i).length ≤ (positiveAncestors (relabelNetwork G r) j).length ∧
        ((positiveAncestors (relabelNetwork G r) i).length = (positiveAncestors (relabelNetwork G r) j).length →
          negativeIndegree (relabelNetwork G r) i ≤ negativeIndegree (relabelNetwork G r) j)) := by
  obtain ⟨r,topo,down,sorted⟩ := positive_order_with_sorted_degree_exists G acyclicG
  obtain ⟨k,bound,initialSegment⟩ := finite_prefix_exists (fun i => ∀ u, ¬ (relabelNetwork G r).positive u i) down
  exact ⟨r,k,bound,topo,initialSegment,fun i j before => by
    rw [relabel_positive_ancestor_count G r i,relabel_positive_ancestor_count G r j,
      relabel_negative_indegree G r i,relabel_negative_indegree G r j]
    exact sorted i j before⟩

#print axioms positive_topological_order_exists
#print axioms positive_root_partition_exists

end AndNet
