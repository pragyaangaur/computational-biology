module

public import MinimalEncoding

@[expose] public section

namespace AndNet

def ancestorAtom (j i : V) : Expr (InputAtom V) := .atom (.ancestor j i)

theorem ancestor_atom_iff (G : Network V) (j i : V) :
    (ancestorAtom j i).evaluate (assignmentOfNetwork G) = true ↔ Reach G.positive j i := by
  classical
  simp [ancestorAtom, Expr.evaluate, assignmentOfNetwork]

def ancestorReflexive (n : Nat) : List (Expr (InputAtom (Fin n))) :=
  (List.finRange n).map fun i => ancestorAtom i i

def ancestorEdges (n : Nat) : List (Expr (InputAtom (Fin n))) :=
  (List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j =>
    [.or (.not (positiveAtom j i)) (ancestorAtom j i),
     .not (.and (positiveAtom j i) (ancestorAtom i j))]

def ancestorTransitive (n : Nat) : List (Expr (InputAtom (Fin n))) :=
  (List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j =>
    (List.finRange n).map fun k => .or (.not (.and (ancestorAtom k j) (ancestorAtom j i))) (ancestorAtom k i)

def ancestorConflictFree (n : Nat) : List (Expr (InputAtom (Fin n))) :=
  (List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j =>
    (List.finRange n).map fun k => .not (.and (ancestorAtom j i)
      (.and (ancestorAtom k i) (negativeAtom j k)))

def ancestorAssertions (n : Nat) : List (Expr (InputAtom (Fin n))) :=
  ancestorReflexive n ++ ancestorEdges n ++ ancestorTransitive n ++ ancestorConflictFree n

theorem ancestor_assertions_valid (G : Network (Fin n)) (conditions : FiniteMinimalConditions G)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x) :
    ∀ e ∈ ancestorAssertions n, e.evaluate (assignmentOfNetwork G) = true := by
  classical
  have localNoCycle : NoNegativeCycle G := by
    intro x start vertices distinct cycle
    exact no_local_negative_walk_of_derivative G noCycle disjoint x start cycle.unmarked
  intro e member
  simp only [ancestorAssertions,List.mem_append] at member
  rcases member with ((reflexive | edge) | transitive) | conflict
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp reflexive
    exact (ancestor_atom_iff G i i).mpr (Reach.refl i)
  · obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp edge
    obtain ⟨j,_,mem⟩ := List.mem_flatMap.mp mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with equal | equal
    · subst e
      simp only [Expr.evaluate, Bool.or_eq_true]
      by_cases p : G.positive j i
      · exact Or.inr ((ancestor_atom_iff G j i).mpr (Reach.cons p (Reach.refl i)))
      · apply Or.inl
        have absent : (positiveAtom j i).evaluate (assignmentOfNetwork G) = false :=
          Bool.eq_false_iff.mpr (fun h => p ((positive_atom_iff G j i).mp h))
        rw [absent]
        rfl
    · subst e
      simp only [Expr.evaluate]
      have absent : ((positiveAtom j i).evaluate (assignmentOfNetwork G) &&
          (ancestorAtom i j).evaluate (assignmentOfNetwork G)) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        simp only [Bool.and_eq_true] at h
        have both := h
        exact conditions.positiveAcyclic j i ((positive_atom_iff G j i).mp both.1) ((ancestor_atom_iff G i j).mp both.2)
      rw [absent]
      rfl
  · obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp transitive
    obtain ⟨j,_,mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp mem
    simp only [Expr.evaluate, Bool.or_eq_true]
    by_cases reaches : Reach G.positive k j ∧ Reach G.positive j i
    · exact Or.inr ((ancestor_atom_iff G k i).mpr (Reach.trans reaches.1 reaches.2))
    · apply Or.inl
      have absent : ((ancestorAtom k j).evaluate (assignmentOfNetwork G) &&
          (ancestorAtom j i).evaluate (assignmentOfNetwork G)) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        simp only [Bool.and_eq_true] at h
        have both := h
        exact reaches ⟨(ancestor_atom_iff G k j).mp both.1,(ancestor_atom_iff G j i).mp both.2⟩
      rw [absent]
      rfl
  · obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp conflict
    obtain ⟨j,_,mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp mem
    simp only [Expr.evaluate]
    have absent : ((ancestorAtom j i).evaluate (assignmentOfNetwork G) &&
      ((ancestorAtom k i).evaluate (assignmentOfNetwork G) &&
        (negativeAtom j k).evaluate (assignmentOfNetwork G))) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      simp only [Bool.and_eq_true] at h
      have both := h
      have rest := both.2
      exact positive_closure_of_no_negative_cycle G i j k conditions.zeroFaces noFixed localNoCycle
        ((ancestor_atom_iff G j i).mp both.1) ((ancestor_atom_iff G k i).mp rest.1) ((negative_atom_iff G j k).mp rest.2)
    rw [absent]
    rfl

#print axioms ancestor_assertions_valid

end AndNet
