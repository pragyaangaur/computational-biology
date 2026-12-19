module

public import CircuitEncoding

@[expose] public section

namespace AndNet

/-- Boolean threshold circuit: at least k expressions in the list are true. -/
def atLeastExpr : List (Expr A) → Nat → Expr A
  | _, 0 => .constant true
  | [], _+1 => .constant false
  | e :: rest, k+1 => .or (atLeastExpr rest (k+1)) (.and e (atLeastExpr rest k))

theorem at_least_expr_iff (assignment : A → Bool) (expressions : List (Expr A)) (k : Nat) :
    (atLeastExpr expressions k).evaluate assignment = true ↔
      k ≤ (expressions.filter (Expr.evaluate assignment)).length := by
  induction expressions generalizing k with
  | nil =>
    cases k <;> simp [atLeastExpr,Expr.evaluate]
  | cons e rest ih =>
    cases k with
    | zero => simp [atLeastExpr,Expr.evaluate]
    | succ k =>
      simp only [atLeastExpr,Expr.evaluate,Bool.or_eq_true,Bool.and_eq_true,ih]
      cases h : e.evaluate assignment
      · simp [h]
      · simp [h]
        omega

/-- Compare two cardinalities using all unary thresholds. -/
def countLEExpr (left right : List (Expr A)) : Expr A :=
  Expr.all ((List.range (left.length+1)).map fun k => .or (.not (atLeastExpr left k)) (atLeastExpr right k))

theorem count_le_expr_valid (assignment : A → Bool) (left right : List (Expr A))
    (order : (left.filter (Expr.evaluate assignment)).length ≤ (right.filter (Expr.evaluate assignment)).length) :
    (countLEExpr left right).evaluate assignment = true := by
  rw [countLEExpr,Expr.all_evaluate]
  apply List.all_eq_true.mpr
  intro expr member
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp member
  simp only [Expr.evaluate,Bool.or_eq_true]
  by_cases enough : k ≤ (left.filter (Expr.evaluate assignment)).length
  · exact Or.inr ((at_least_expr_iff assignment right k).mpr (Nat.le_trans enough order))
  · apply Or.inl
    have absent : (atLeastExpr left k).evaluate assignment = false :=
      Bool.eq_false_iff.mpr (fun h => enough ((at_least_expr_iff assignment left k).mp h))
    rw [absent]
    rfl

theorem count_le_expr_sound (assignment : A → Bool) (left right : List (Expr A))
    (holds : (countLEExpr left right).evaluate assignment = true) :
    (left.filter (Expr.evaluate assignment)).length ≤ (right.filter (Expr.evaluate assignment)).length := by
  let count := (left.filter (Expr.evaluate assignment)).length
  have bound : count < left.length + 1 := by
    have := List.length_filter_le (Expr.evaluate assignment) left
    omega
  unfold countLEExpr at holds
  rw [Expr.all_evaluate] at holds
  have all := List.all_eq_true.mp holds
  have member : count ∈ List.range (left.length+1) := List.mem_range.mpr bound
  have selected := all _ (List.mem_map.mpr ⟨count,member,rfl⟩)
  have leftTrue : (atLeastExpr left count).evaluate assignment = true :=
    (at_least_expr_iff assignment left count).mpr (Nat.le_refl _)
  simp only [Expr.evaluate,leftTrue] at selected
  exact (at_least_expr_iff assignment right count).mp selected

#print axioms at_least_expr_iff
#print axioms count_le_expr_valid
#print axioms count_le_expr_sound

end AndNet
