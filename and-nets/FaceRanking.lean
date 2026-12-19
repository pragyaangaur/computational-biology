module

public import SymbolicFaces

@[expose] public section

namespace AndNet

def faceRankAtom (data : List (V × Bool)) (bound : Nat) (i : V) (threshold : Nat) :
    Expr (InputAtom V) := .atom (.faceRank data bound i threshold)

def faceColorAtom (data : List (V × Bool)) (bound : Nat) (i : V) :
    Expr (InputAtom V) := .atom (.faceColor data bound i)

theorem face_rank_iff (G : Network V) (data : List (V × Bool)) (bound : Nat) (i : V) (threshold : Nat) :
    (faceRankAtom data bound i threshold).evaluate (assignmentOfNetwork G) = true ↔
      (selectedRanking G data bound).1 i ≤ threshold := by
  classical
  simp [faceRankAtom, Expr.evaluate, assignmentOfNetwork]

theorem face_color_value (G : Network V) (data : List (V × Bool)) (bound : Nat) (i : V) :
    (faceColorAtom data bound i).evaluate (assignmentOfNetwork G) =
      (selectedRanking G data bound).2 i := by
  classical
  rfl

theorem selected_ranking_valid (G : Network (Fin n)) (data : List (Fin n × Bool))
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) :
    RankColor (positiveLocal G (selectedFace G data)) (negativeLocal G (selectedFace G data))
      n (selectedRanking G data n).1 (selectedRanking G data n).2 := by
  unfold selectedRanking
  apply Classical.epsilon_spec (p := fun labeling : (Fin n → Nat) × (Fin n → Bool) =>
    RankColor (positiveLocal G (selectedFace G data)) (negativeLocal G (selectedFace G data))
      n labeling.1 labeling.2)
  obtain ⟨rank,color,valid⟩ := rank_color_exists (positiveLocal G (selectedFace G data))
    (negativeLocal G (selectedFace G data))
    (no_local_negative_walk_of_derivative G noCycle disjoint (selectedFace G data))
  exact ⟨(rank,color),valid⟩

def symbolicLocalRequirements (n : Nat) (data : List (Fin n × Bool)) (j i : Fin n) :
    Expr (InputAtom (Fin n)) :=
  symbolicRow ((List.finRange n).filter (fun k => k != j)) data i

theorem symbolic_local_requirements_iff (G : Network (Fin n)) (data : List (Fin n × Bool))
    (j i : Fin n) :
    (symbolicLocalRequirements n data j i).evaluate (assignmentOfNetwork G) = true ↔
      LocalRequirements G (selectedFace G data) j i := by
  classical
  unfold symbolicLocalRequirements symbolicRow
  rw [Expr.all_evaluate]
  simp only [List.all_map,List.all_eq_true,Function.comp_apply,Expr.evaluate,Bool.and_eq_true,Bool.or_eq_true]
  constructor
  · intro clauses
    constructor
    · intro k different edge
      have member : k ∈ (List.finRange n).filter (fun k => k != j) := by
        simp [different]
      rcases (clauses k member).1 with absent | present
      · rw [(positive_atom_iff G k i).mpr edge] at absent
        contradiction
      · exact (face_atom_iff G data k).mp present
    · intro k different edge present
      have member : k ∈ (List.finRange n).filter (fun k => k != j) := by
        simp [different]
      rcases (clauses k member).2 with absent | absentState
      · rw [(negative_atom_iff G k i).mpr edge] at absent
        contradiction
      · rw [(face_atom_iff G data k).mpr present] at absentState
        contradiction
  · intro requirements k member
    have different : k ≠ j := by
      intro eq
      subst k
      simpa using (List.mem_filter.mp member).2
    constructor
    · by_cases edge : G.positive k i
      · exact Or.inr ((face_atom_iff G data k).mpr (requirements.1 k different edge))
      · apply Or.inl
        have absent : (positiveAtom k i).evaluate (assignmentOfNetwork G) = false :=
          Bool.eq_false_iff.mpr (fun h => edge ((positive_atom_iff G k i).mp h))
        rw [absent]
        rfl
    · by_cases edge : G.negative k i
      · apply Or.inr
        have absent : (faceAtom data k).evaluate (assignmentOfNetwork G) = false :=
          Bool.eq_false_iff.mpr (fun h => requirements.2 k different edge ((face_atom_iff G data k).mp h))
        rw [absent]
        rfl
      · apply Or.inl
        have absent : (negativeAtom k i).evaluate (assignmentOfNetwork G) = false :=
          Bool.eq_false_iff.mpr (fun h => edge ((negative_atom_iff G k i).mp h))
        rw [absent]
        rfl

def symbolicActive (n : Nat) (data : List (Fin n × Bool)) (j i : Fin n) (negative : Bool) :
    Expr (InputAtom (Fin n)) :=
  .and (if negative then negativeAtom j i else positiveAtom j i) (symbolicLocalRequirements n data j i)

theorem symbolic_active_iff (G : Network (Fin n)) (data : List (Fin n × Bool))
    (j i : Fin n) (negative : Bool) :
    (symbolicActive n data j i negative).evaluate (assignmentOfNetwork G) = true ↔
      (if negative then negativeLocal G (selectedFace G data) j i else positiveLocal G (selectedFace G data) j i) := by
  cases negative <;>
    simp [symbolicActive,Expr.evaluate,positive_atom_iff,negative_atom_iff,symbolic_local_requirements_iff,
      LocalRequirements,positiveLocal,negativeLocal]

def sameFaceRank (n : Nat) (data : List (Fin n × Bool)) (j i : Fin n) : Expr (InputAtom (Fin n)) :=
  Expr.all ((List.range (n+1)).map fun threshold =>
    .not (.xor (faceRankAtom data n j threshold) (faceRankAtom data n i threshold)))

theorem same_face_rank_sound (G : Network (Fin n)) (data : List (Fin n × Bool)) (j i : Fin n)
    (rankBound : ∀ i, (selectedRanking G data n).1 i ≤ n)
    (equalBits : (sameFaceRank n data j i).evaluate (assignmentOfNetwork G) = true) :
    (selectedRanking G data n).1 j = (selectedRanking G data n).1 i := by
  classical
  unfold sameFaceRank at equalBits
  rw [Expr.all_evaluate] at equalBits
  have bits : ∀ threshold, threshold ≤ n →
      ((selectedRanking G data n).1 j ≤ threshold ↔ (selectedRanking G data n).1 i ≤ threshold) := by
    intro threshold bound
    have all := List.all_eq_true.mp equalBits
    have member : threshold ∈ List.range (n+1) := List.mem_range.mpr (by omega)
    have bitEqual := all _ (List.mem_map.mpr ⟨threshold,member,rfl⟩)
    simp only [Expr.evaluate] at bitEqual
    have sameValue : (faceRankAtom data n j threshold).evaluate (assignmentOfNetwork G) =
        (faceRankAtom data n i threshold).evaluate (assignmentOfNetwork G) := by
      cases l : (faceRankAtom data n j threshold).evaluate (assignmentOfNetwork G) <;>
        cases r : (faceRankAtom data n i threshold).evaluate (assignmentOfNetwork G) <;> simp_all
    exact (face_rank_iff G data n j threshold).symm.trans
      ((Bool.eq_iff_iff.mp sameValue).trans (face_rank_iff G data n i threshold))
  exact Nat.le_antisymm ((bits _ (rankBound i)).mpr (Nat.le_refl _))
    ((bits _ (rankBound j)).mp (Nat.le_refl _))

def faceRankingAssertions (n : Nat) (data : List (Fin n × Bool)) : List (Expr (InputAtom (Fin n))) :=
  (List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j =>
    [false,true].flatMap fun negative =>
      let active := symbolicActive n data j i negative
      ((List.range (n+1)).map fun threshold =>
        .not (.and active (.and (faceRankAtom data n i threshold) (.not (faceRankAtom data n j threshold))))) ++
      [.not (.and active (.and (sameFaceRank n data j i)
        (if negative then .not (.xor (faceColorAtom data n j) (faceColorAtom data n i))
          else .xor (faceColorAtom data n j) (faceColorAtom data n i))))]

theorem face_ranking_assertions_valid (G : Network (Fin n)) (data : List (Fin n × Bool))
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b) (noCycle : NoDerivativeNegativeCycle G) :
    ∀ e ∈ faceRankingAssertions n data, e.evaluate (assignmentOfNetwork G) = true := by
  classical
  have valid := selected_ranking_valid G data disjoint noCycle
  intro e member
  obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp member
  obtain ⟨j,_,mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨negative,_,mem⟩ := List.mem_flatMap.mp mem
  rcases List.mem_append.mp mem with thresholdMember | colorMember
  · obtain ⟨threshold,_,rfl⟩ := List.mem_map.mp thresholdMember
    simp only [Expr.evaluate]
    have absent : ((symbolicActive n data j i negative).evaluate (assignmentOfNetwork G) &&
      ((faceRankAtom data n i threshold).evaluate (assignmentOfNetwork G) &&
        !(faceRankAtom data n j threshold).evaluate (assignmentOfNetwork G))) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      simp only [Bool.and_eq_true] at h
      have active := (symbolic_active_iff G data j i negative).mp h.1
      have arc : unsignedEdge (positiveLocal G (selectedFace G data)) (negativeLocal G (selectedFace G data)) j i := by
        cases negative
        · exact Or.inl active
        · exact Or.inr active
      have order := valid.2.1 j i arc
      have bound := (face_rank_iff G data n i threshold).mp h.2.1
      have value := (face_rank_iff G data n j threshold).mpr (Nat.le_trans order bound)
      rw [value] at h
      exact Bool.noConfusion h.2.2
    rw [absent]
    rfl
  · have eq := List.mem_singleton.mp colorMember
    subst e
    simp only [Expr.evaluate]
    have absent : ((symbolicActive n data j i negative).evaluate (assignmentOfNetwork G) &&
      ((sameFaceRank n data j i).evaluate (assignmentOfNetwork G) &&
        (if negative then Expr.not (.xor (faceColorAtom data n j) (faceColorAtom data n i))
          else Expr.xor (faceColorAtom data n j) (faceColorAtom data n i)).evaluate (assignmentOfNetwork G))) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      simp only [Bool.and_eq_true] at h
      have active := (symbolic_active_iff G data j i negative).mp h.1
      have same := same_face_rank_sound G data j i valid.1 h.2.1
      cases negative
      · have color := valid.2.2.1 j i active same
        have lhs := face_color_value G data n j
        have rhs := face_color_value G data n i
        have conflict := h.2.2
        simp only [Bool.false_eq_true,ite_false,Expr.evaluate,lhs,rhs] at conflict
        rw [color] at conflict
        cases hc : (selectedRanking G data n).2 i <;> simp [hc] at conflict
      · have color := valid.2.2.2 j i active same
        have lhs := face_color_value G data n j
        have rhs := face_color_value G data n i
        have conflict := h.2.2
        simp only [ite_true,Expr.evaluate,lhs,rhs] at conflict
        rw [← color] at conflict
        cases hc : (selectedRanking G data n).2 j <;> simp [hc] at conflict
    rw [absent]
    rfl

def singleFaceRankingAssertions (n : Nat) : List (Expr (InputAtom (Fin n))) :=
  (faceSpecifications n 1).flatMap fun spec =>
    faceRankingAssertions n (spec.1.map fun i => (i,spec.2 i))

theorem single_face_ranking_valid (G : Network (Fin n))
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b) (noCycle : NoDerivativeNegativeCycle G) :
    ∀ e ∈ singleFaceRankingAssertions n, e.evaluate (assignmentOfNetwork G) = true := by
  intro e member
  obtain ⟨_,_,found⟩ := List.mem_flatMap.mp member
  exact face_ranking_assertions_valid G _ disjoint noCycle e found

#print axioms single_face_ranking_valid

end AndNet
