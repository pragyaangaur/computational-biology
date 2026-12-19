module

public import PositiveOrdering
public import AncestorEncoding
public import CardinalityEncoding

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

#print axioms ancestor_count_order_assertions_valid

end AndNet
