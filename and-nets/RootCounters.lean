module

public import RootLexOrdering

@[expose] public section

namespace AndNet

def thresholdAtom (sources : List V) (target : V) (ancestors : Bool) (count : Nat) :
    Expr (InputAtom V) := .atom (.threshold sources target ancestors count)

def thresholdInput (ancestors : Bool) (j i : V) : Expr (InputAtom V) :=
  if ancestors then ancestorAtom j i else negativeAtom j i

theorem threshold_atom_iff (G : Network V) (sources : List V) (target : V) (ancestors : Bool) (count : Nat) :
    (thresholdAtom sources target ancestors count).evaluate (assignmentOfNetwork G) = true ↔
      count ≤ (sources.filter fun j => (thresholdInput ancestors j target).evaluate (assignmentOfNetwork G)).length := by
  classical
  cases ancestors <;>
    simp [thresholdAtom,thresholdInput,ancestorAtom,negativeAtom,Expr.evaluate,assignmentOfNetwork]

def thresholdRecurrence (sources : List V) (target : V) (ancestors : Bool) : Nat → Expr (InputAtom V)
  | 0 => .constant true
  | k+1 => match sources with
    | [] => .constant false
    | j :: rest => .or (thresholdAtom rest target ancestors (k+1))
      (.and (thresholdInput ancestors j target) (thresholdAtom rest target ancestors k))

theorem threshold_recurrence_iff (G : Network V) (sources : List V) (target : V) (ancestors : Bool) (count : Nat) :
    (thresholdRecurrence sources target ancestors count).evaluate (assignmentOfNetwork G) = true ↔
      count ≤ (sources.filter fun j => (thresholdInput ancestors j target).evaluate (assignmentOfNetwork G)).length := by
  cases count with
  | zero => simp [thresholdRecurrence,Expr.evaluate]
  | succ k =>
    cases sources with
    | nil => simp [thresholdRecurrence,Expr.evaluate]
    | cons j rest =>
      simp only [thresholdRecurrence,Expr.evaluate,Bool.or_eq_true,Bool.and_eq_true,threshold_atom_iff]
      cases h : (thresholdInput ancestors j target).evaluate (assignmentOfNetwork G)
      · simp [h]
      · simp [h]
        omega

def thresholdDefinition (sources : List V) (target : V) (ancestors : Bool) (count : Nat) :
    Expr (InputAtom V) :=
  .not (.xor (thresholdAtom sources target ancestors count) (thresholdRecurrence sources target ancestors count))

theorem threshold_definition_valid (G : Network V) (sources : List V) (target : V) (ancestors : Bool) (count : Nat) :
    (thresholdDefinition sources target ancestors count).evaluate (assignmentOfNetwork G) = true := by
  have same := (threshold_atom_iff G sources target ancestors count).trans
    (threshold_recurrence_iff G sources target ancestors count).symm
  have eq := Bool.eq_iff_iff.mpr same
  simp [thresholdDefinition,Expr.evaluate,eq]

def thresholdDefinitions (n : Nat) : List (Expr (InputAtom (Fin n))) :=
  (List.finRange n).flatMap fun i => [false,true].flatMap fun ancestors =>
    (List.range (n+1)).flatMap fun offset =>
      (List.range (n+1)).map fun k => thresholdDefinition ((List.finRange n).drop offset) i ancestors k

theorem threshold_definitions_valid (G : Network (Fin n)) :
    ∀ e ∈ thresholdDefinitions n, e.evaluate (assignmentOfNetwork G) = true := by
  intro e member
  obtain ⟨i,_,rest⟩ := List.mem_flatMap.mp member
  obtain ⟨ancestors,_,rest⟩ := List.mem_flatMap.mp rest
  obtain ⟨offset,_,rest⟩ := List.mem_flatMap.mp rest
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp rest
  exact threshold_definition_valid G _ i ancestors k

theorem threshold_count_value (G : Network (Fin n)) (i : Fin n) (ancestors : Bool) :
    ((List.finRange n).filter fun j => (thresholdInput ancestors j i).evaluate (assignmentOfNetwork G)).length =
      if ancestors then (positiveAncestors G i).length else negativeIndegree G i := by
  classical
  cases ancestors <;> simp [thresholdInput,positiveAncestors,negativeIndegree,ancestorAtom,negativeAtom,
    Expr.evaluate,assignmentOfNetwork]

def thresholdLE (n : Nat) (i j : Fin n) (ancestors : Bool) : Expr (InputAtom (Fin n)) :=
  Expr.all ((List.range (n+1)).map fun k =>
    .or (.not (thresholdAtom (List.finRange n) i ancestors k))
      (thresholdAtom (List.finRange n) j ancestors k))

theorem threshold_le_iff (G : Network (Fin n)) (i j : Fin n) (ancestors : Bool) :
    (thresholdLE n i j ancestors).evaluate (assignmentOfNetwork G) = true ↔
      (if ancestors then (positiveAncestors G i).length else negativeIndegree G i) ≤
        (if ancestors then (positiveAncestors G j).length else negativeIndegree G j) := by
  classical
  rw [← threshold_count_value G i, ← threshold_count_value G j]
  unfold thresholdLE
  rw [Expr.all_evaluate]
  constructor
  · intro all
    let count := ((List.finRange n).filter fun k => (thresholdInput ancestors k i).evaluate (assignmentOfNetwork G)).length
    have bound : count < n+1 := by
      dsimp [count]
      have le := List.length_filter_le (fun k : Fin n => (thresholdInput ancestors k i).evaluate (assignmentOfNetwork G)) (List.finRange n)
      simpa using Nat.lt_succ_of_le (by simpa using le)
    have member : Expr.or (.not (thresholdAtom (List.finRange n) i ancestors count))
        (thresholdAtom (List.finRange n) j ancestors count) ∈
        (List.range (n+1)).map (fun k =>
          Expr.or (.not (thresholdAtom (List.finRange n) i ancestors k))
            (thresholdAtom (List.finRange n) j ancestors k)) :=
      List.mem_map.mpr ⟨count,List.mem_range.mpr bound,rfl⟩
    have selected := List.all_eq_true.mp all _ member
    have leftTrue := (threshold_atom_iff G _ i ancestors count).mpr (Nat.le_refl _)
    simp only [Expr.evaluate,leftTrue,Bool.not_true,Bool.false_or] at selected
    exact (threshold_atom_iff G _ j ancestors count).mp selected
  · intro order
    apply List.all_eq_true.mpr
    intro e member
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp member
    simp only [Expr.evaluate,Bool.or_eq_true]
    by_cases enough : (thresholdAtom (List.finRange n) i ancestors k).evaluate (assignmentOfNetwork G) = true
    · exact Or.inr ((threshold_atom_iff G _ j ancestors k).mpr
        (Nat.le_trans ((threshold_atom_iff G _ i ancestors k).mp enough) order))
    · exact Or.inl (by rw [Bool.eq_false_iff.mpr enough]; rfl)

def thresholdEqual (n : Nat) (i j : Fin n) (ancestors : Bool) : Expr (InputAtom (Fin n)) :=
  .and (thresholdLE n i j ancestors) (thresholdLE n j i ancestors)

theorem threshold_equal_iff (G : Network (Fin n)) (i j : Fin n) (ancestors : Bool) :
    (thresholdEqual n i j ancestors).evaluate (assignmentOfNetwork G) = true ↔
      (if ancestors then (positiveAncestors G i).length else negativeIndegree G i) =
        (if ancestors then (positiveAncestors G j).length else negativeIndegree G j) := by
  simp only [thresholdEqual,Expr.evaluate,Bool.and_eq_true,threshold_le_iff]
  exact ⟨fun h => Nat.le_antisymm h.1 h.2,fun h => ⟨Nat.le_of_eq h,Nat.le_of_eq h.symm⟩⟩

def counterRootOrdering (n : Nat) : List (Expr (InputAtom (Fin n))) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => i.val < j.val).flatMap fun j =>
      [thresholdLE n i j true,
        .or (.not (thresholdEqual n i j true)) (thresholdLE n i j false),
        .or (.not (.and (thresholdEqual n i j true) (thresholdEqual n i j false)))
          (lexLEExpr (adjacencyExpressions n id) (adjacencyExpressions n (swapVertex i j)))]

theorem counter_root_ordering_valid (G : Network (Fin n)) (sorted : RootDegreeSorted G) (lex : RootLexLeader G) :
    ∀ e ∈ counterRootOrdering n, e.evaluate (assignmentOfNetwork G) = true := by
  intro e member
  obtain ⟨i,_,rest⟩ := List.mem_flatMap.mp member
  obtain ⟨j,jMember,rest⟩ := List.mem_flatMap.mp rest
  have before := of_decide_eq_true (List.mem_filter.mp jMember).2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at rest
  rcases rest with eq | eq | eq
  · subst e
    exact (threshold_le_iff G i j true).mpr (sorted i j before).1
  · subst e
    simp only [Expr.evaluate,Bool.or_eq_true]
    by_cases equal : (thresholdEqual n i j true).evaluate (assignmentOfNetwork G) = true
    · exact Or.inr ((threshold_le_iff G i j false).mpr ((sorted i j before).2
        ((threshold_equal_iff G i j true).mp equal)))
    · exact Or.inl (by rw [Bool.eq_false_iff.mpr equal]; rfl)
  · subst e
    simp only [Expr.evaluate,Bool.or_eq_true]
    by_cases equal : ((thresholdEqual n i j true).evaluate (assignmentOfNetwork G) &&
        (thresholdEqual n i j false).evaluate (assignmentOfNetwork G)) = true
    · apply Or.inr
      simp only [Bool.and_eq_true] at equal
      have ancestors := (threshold_equal_iff G i j true).mp equal.1
      have degree := (threshold_equal_iff G i j false).mp equal.2
      apply lex_le_expr_valid _ _ _ (adjacency_expression_length n _ _)
      let identity : VertexRelabel (Fin n) (Fin n) := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
      have left := adjacency_expression_value G identity
      have right := adjacency_expression_value G (swapRelabel i j)
      change (adjacencyExpressions n id).map _ = adjacencyWord G at left
      change (adjacencyExpressions n (swapVertex i j)).map _ = _ at right
      rw [left,right]
      exact lex i j before ancestors degree
    · exact Or.inl (by rw [Bool.eq_false_iff.mpr equal]; rfl)

#print axioms threshold_definitions_valid
#print axioms counter_root_ordering_valid

end AndNet
