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

def localRequirementsExpr (n : Nat) (stateBit : Fin n → Expr (InputAtom (Fin n)))
    (j i : Fin n) : Expr (InputAtom (Fin n)) :=
  Expr.all (((List.finRange n).filter (fun k => k != j)).map fun k =>
    .and (.or (.not (positiveAtom k i)) (stateBit k))
      (.or (.not (negativeAtom k i)) (.not (stateBit k))))

theorem local_requirements_expr_iff (G : Network (Fin n)) (state : Fin n → Prop)
    (stateBit : Fin n → Expr (InputAtom (Fin n)))
    (state_iff : ∀ k, (stateBit k).evaluate (assignmentOfNetwork G) = true ↔ state k)
    (j i : Fin n) :
    (localRequirementsExpr n stateBit j i).evaluate (assignmentOfNetwork G) = true ↔
      LocalRequirements G state j i := by
  classical
  unfold localRequirementsExpr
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
      · exact (state_iff k).mp present
    · intro k different edge present
      have member : k ∈ (List.finRange n).filter (fun k => k != j) := by
        simp [different]
      rcases (clauses k member).2 with absent | absentState
      · rw [(negative_atom_iff G k i).mpr edge] at absent
        contradiction
      · rw [(state_iff k).mpr present] at absentState
        contradiction
  · intro requirements k member
    have different : k ≠ j := by
      intro eq
      subst k
      simpa using (List.mem_filter.mp member).2
    constructor
    · by_cases edge : G.positive k i
      · exact Or.inr ((state_iff k).mpr (requirements.1 k different edge))
      · apply Or.inl
        have absent : (positiveAtom k i).evaluate (assignmentOfNetwork G) = false :=
          Bool.eq_false_iff.mpr (fun h => edge ((positive_atom_iff G k i).mp h))
        rw [absent]
        rfl
    · by_cases edge : G.negative k i
      · apply Or.inr
        have absent : (stateBit k).evaluate (assignmentOfNetwork G) = false :=
          Bool.eq_false_iff.mpr (fun h => requirements.2 k different edge ((state_iff k).mp h))
        rw [absent]
        rfl
      · apply Or.inl
        have absent : (negativeAtom k i).evaluate (assignmentOfNetwork G) = false :=
          Bool.eq_false_iff.mpr (fun h => edge ((negative_atom_iff G k i).mp h))
        rw [absent]
        rfl

def symbolicLocalRequirements (n : Nat) (data : List (Fin n × Bool)) (j i : Fin n) :
    Expr (InputAtom (Fin n)) := localRequirementsExpr n (faceAtom data) j i

theorem symbolic_local_requirements_iff (G : Network (Fin n)) (data : List (Fin n × Bool))
    (j i : Fin n) :
    (symbolicLocalRequirements n data j i).evaluate (assignmentOfNetwork G) = true ↔
      LocalRequirements G (selectedFace G data) j i :=
  local_requirements_expr_iff G (selectedFace G data) (faceAtom data) (face_atom_iff G data) j i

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

def sameRankBits (n : Nat) (rankBit : Fin n → Nat → Expr A) (j i : Fin n) : Expr A :=
  Expr.all ((List.range (n+1)).map fun threshold =>
    .not (.xor (rankBit j threshold) (rankBit i threshold)))

theorem same_rank_bits_sound (assignment : A → Bool) (rank : Fin n → Nat)
    (rankBit : Fin n → Nat → Expr A) (j i : Fin n)
    (rank_iff : ∀ k threshold, (rankBit k threshold).evaluate assignment = true ↔ rank k ≤ threshold)
    (rankBound : ∀ i, rank i ≤ n)
    (equalBits : (sameRankBits n rankBit j i).evaluate assignment = true) : rank j = rank i := by
  classical
  unfold sameRankBits at equalBits
  rw [Expr.all_evaluate] at equalBits
  have bits : ∀ threshold, threshold ≤ n →
      (rank j ≤ threshold ↔ rank i ≤ threshold) := by
    intro threshold bound
    have all := List.all_eq_true.mp equalBits
    have member : threshold ∈ List.range (n+1) := List.mem_range.mpr (by omega)
    have bitEqual := all _ (List.mem_map.mpr ⟨threshold,member,rfl⟩)
    simp only [Expr.evaluate] at bitEqual
    have sameValue : (rankBit j threshold).evaluate assignment =
        (rankBit i threshold).evaluate assignment := by
      cases l : (rankBit j threshold).evaluate assignment <;>
        cases r : (rankBit i threshold).evaluate assignment <;> simp_all
    exact (rank_iff j threshold).symm.trans
      ((Bool.eq_iff_iff.mp sameValue).trans (rank_iff i threshold))
  exact Nat.le_antisymm ((bits _ (rankBound i)).mpr (Nat.le_refl _))
    ((bits _ (rankBound j)).mp (Nat.le_refl _))

def graphRankingAssertions (n : Nat) (activeExpr : Fin n → Fin n → Bool → Expr A)
    (rankBit : Fin n → Nat → Expr A) (colorBit : Fin n → Expr A) : List (Expr A) :=
  (List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j =>
    [false,true].flatMap fun negative =>
      let active := activeExpr j i negative
      ((List.range (n+1)).map fun threshold =>
        .not (.and active (.and (rankBit i threshold) (.not (rankBit j threshold))))) ++
      [.not (.and active (.and (sameRankBits n rankBit j i)
        (if negative then .not (.xor (colorBit j) (colorBit i))
          else .xor (colorBit j) (colorBit i))))]

theorem graph_ranking_assertions_valid (assignment : A → Bool)
    (positive negativeEdges : Fin n → Fin n → Prop) (rank : Fin n → Nat) (color : Fin n → Bool)
    (activeExpr : Fin n → Fin n → Bool → Expr A) (rankBit : Fin n → Nat → Expr A)
    (colorBit : Fin n → Expr A)
    (active_iff : ∀ j i negative, (activeExpr j i negative).evaluate assignment = true ↔
      if negative then negativeEdges j i else positive j i)
    (rank_iff : ∀ i threshold, (rankBit i threshold).evaluate assignment = true ↔ rank i ≤ threshold)
    (color_value : ∀ i, (colorBit i).evaluate assignment = color i)
    (valid : RankColor positive negativeEdges n rank color) :
    ∀ e ∈ graphRankingAssertions n activeExpr rankBit colorBit, e.evaluate assignment = true := by
  classical
  intro e member
  obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp member
  obtain ⟨j,_,mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨negative,_,mem⟩ := List.mem_flatMap.mp mem
  rcases List.mem_append.mp mem with thresholdMember | colorMember
  · obtain ⟨threshold,_,rfl⟩ := List.mem_map.mp thresholdMember
    simp only [Expr.evaluate]
    have absent : ((activeExpr j i negative).evaluate assignment &&
      ((rankBit i threshold).evaluate assignment &&
        !(rankBit j threshold).evaluate assignment)) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      simp only [Bool.and_eq_true] at h
      have active := (active_iff j i negative).mp h.1
      have arc : unsignedEdge positive negativeEdges j i := by
        cases negative
        · exact Or.inl active
        · exact Or.inr active
      have order := valid.2.1 j i arc
      have bound := (rank_iff i threshold).mp h.2.1
      have value := (rank_iff j threshold).mpr (Nat.le_trans order bound)
      rw [value] at h
      exact Bool.noConfusion h.2.2
    rw [absent]
    rfl
  · have eq := List.mem_singleton.mp colorMember
    subst e
    simp only [Expr.evaluate]
    have absent : ((activeExpr j i negative).evaluate assignment &&
      ((sameRankBits n rankBit j i).evaluate assignment &&
        (if negative then Expr.not (.xor (colorBit j) (colorBit i))
          else Expr.xor (colorBit j) (colorBit i)).evaluate assignment)) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      simp only [Bool.and_eq_true] at h
      have active := (active_iff j i negative).mp h.1
      have same := same_rank_bits_sound assignment rank rankBit j i rank_iff valid.1 h.2.1
      cases negative
      · have agreement := valid.2.2.1 j i active same
        have lhs := color_value j
        have rhs := color_value i
        have conflict := h.2.2
        simp only [Bool.false_eq_true,ite_false,Expr.evaluate,lhs,rhs] at conflict
        rw [agreement] at conflict
        cases hc : color i <;> simp [hc] at conflict
      · have agreement := valid.2.2.2 j i active same
        have lhs := color_value j
        have rhs := color_value i
        have conflict := h.2.2
        simp only [ite_true,Expr.evaluate,lhs,rhs] at conflict
        rw [← agreement] at conflict
        cases hc : color j <;> simp [hc] at conflict
    rw [absent]
    rfl

def faceRankingAssertions (n : Nat) (data : List (Fin n × Bool)) : List (Expr (InputAtom (Fin n))) :=
  graphRankingAssertions n (symbolicActive n data) (faceRankAtom data n) (faceColorAtom data n)

theorem face_ranking_assertions_valid (G : Network (Fin n)) (data : List (Fin n × Bool))
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b) (noCycle : NoDerivativeNegativeCycle G) :
    ∀ e ∈ faceRankingAssertions n data, e.evaluate (assignmentOfNetwork G) = true :=
  graph_ranking_assertions_valid (assignmentOfNetwork G) (positiveLocal G (selectedFace G data))
    (negativeLocal G (selectedFace G data)) (selectedRanking G data n).1 (selectedRanking G data n).2
    (symbolicActive n data) (faceRankAtom data n) (faceColorAtom data n)
    (symbolic_active_iff G data) (face_rank_iff G data n) (face_color_value G data n)
    (selected_ranking_valid G data disjoint noCycle)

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
