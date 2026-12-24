module

public import PositiveOrdering
public import AncestorEncoding
public import CardinalityEncoding
public import AnchorOrderingEncoding

@[expose] public section

namespace AndNet

def ancestorCountExpressions (n : Nat) (i : Fin n) : List (Expr (InputAtom (Fin n))) :=
  (List.finRange n).map fun j => ancestorAtom j i

theorem ancestor_count_expression_value (G : Network (Fin n)) (i : Fin n) :
    ((ancestorCountExpressions n i).filter (Expr.evaluate (assignmentOfNetwork G))).length =
      (positiveAncestors G i).length := by
  classical
  unfold ancestorCountExpressions positiveAncestors
  rw [List.filter_map,List.length_map]
  congr

def ancestorCountOrderAssertions (n : Nat) : List (Expr (InputAtom (Fin n))) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter (fun j => i.val < j.val)).map fun j =>
      countLEExpr (ancestorCountExpressions n i) (ancestorCountExpressions n j)

theorem ancestor_count_order_assertions_valid (G : Network (Fin n))
    (sorted : ∀ i j : Fin n, i.val < j.val → (positiveAncestors G i).length ≤ (positiveAncestors G j).length) :
    ∀ e ∈ ancestorCountOrderAssertions n, e.evaluate (assignmentOfNetwork G) = true := by
  intro e member
  obtain ⟨i,_,found⟩ := List.mem_flatMap.mp member
  obtain ⟨j,jMember,rfl⟩ := List.mem_map.mp found
  have before := of_decide_eq_true (List.mem_filter.mp jMember).2
  apply count_le_expr_valid
  rw [ancestor_count_expression_value,ancestor_count_expression_value]
  exact sorted i j before

def ancestorDegreeOrderAssertions (n : Nat) : List (Expr (InputAtom (Fin n))) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter (fun j => i.val < j.val)).map fun j =>
      .or (.not (equalCountExpr (ancestorCountExpressions n i) (ancestorCountExpressions n j)))
        (countLEExpr (degreeBits n i true) (degreeBits n j true))

theorem ancestor_degree_order_assertions_valid (G : Network (Fin n))
    (sorted : ∀ i j : Fin n, i.val < j.val →
      (positiveAncestors G i).length ≤ (positiveAncestors G j).length ∧
      ((positiveAncestors G i).length = (positiveAncestors G j).length →
        negativeIndegree G i ≤ negativeIndegree G j)) :
    ∀ e ∈ ancestorDegreeOrderAssertions n, e.evaluate (assignmentOfNetwork G) = true := by
  intro e member
  obtain ⟨i,_,found⟩ := List.mem_flatMap.mp member
  obtain ⟨j,jMember,rfl⟩ := List.mem_map.mp found
  have before := of_decide_eq_true (List.mem_filter.mp jMember).2
  simp only [Expr.evaluate,Bool.or_eq_true]
  by_cases equal : (equalCountExpr (ancestorCountExpressions n i)
      (ancestorCountExpressions n j)).evaluate (assignmentOfNetwork G) = true
  · apply Or.inr
    have counts := equal_count_expr_sound (assignmentOfNetwork G) _ _ equal
    rw [ancestor_count_expression_value,ancestor_count_expression_value] at counts
    apply count_le_expr_valid
    rw [degree_bits_value,degree_bits_value]
    exact (sorted i j before).2 counts
  · apply Or.inl
    rw [Bool.eq_false_iff.mpr equal]
    rfl

#print axioms ancestor_count_order_assertions_valid
#print axioms ancestor_degree_order_assertions_valid

end AndNet
