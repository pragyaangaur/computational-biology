module

public import Ordering
public import AnchoredEncoding

@[expose] public section

namespace AndNet

def lexLEExpr : List (Expr A) → List (Expr A) → Expr A
  | [], _ => .constant true
  | _, [] => .constant false
  | a :: as, b :: bs =>
    .or (.and (.not a) b) (.and (.not (.xor a b)) (lexLEExpr as bs))

theorem lex_le_expr_valid (assignment : A → Bool) (left right : List (Expr A))
    (sameLength : left.length = right.length)
    (order : bitWord (left.map (Expr.evaluate assignment)) ≤ bitWord (right.map (Expr.evaluate assignment))) :
    (lexLEExpr left right).evaluate assignment = true := by
  induction left generalizing right with
  | nil => rfl
  | cons a as ih =>
    cases right with
    | nil => simp at sameLength
    | cons b bs =>
      have len : as.length = bs.length := by simpa using sameLength
      simp only [List.map_cons,bitWord_cons,List.length_map] at order
      rw [len] at order
      have asBound := bitWord_bound (as.map (Expr.evaluate assignment))
      have bsBound := bitWord_bound (bs.map (Expr.evaluate assignment))
      simp only [List.length_map,len] at asBound
      simp only [List.length_map] at bsBound
      cases ha : a.evaluate assignment <;> cases hb : b.evaluate assignment
      · have rest : bitWord (as.map (Expr.evaluate assignment)) ≤ bitWord (bs.map (Expr.evaluate assignment)) := by
          simpa [ha,hb] using order
        simp [lexLEExpr,Expr.evaluate,ha,hb,ih bs len rest]
      · simp [lexLEExpr,Expr.evaluate,ha,hb]
      · simp [ha,hb] at order
        omega
      · have rest : bitWord (as.map (Expr.evaluate assignment)) ≤ bitWord (bs.map (Expr.evaluate assignment)) := by
          simp only [ha,hb,ite_true] at order
          omega
        simp [lexLEExpr,Expr.evaluate,ha,hb,ih bs len rest]

def signatureExpressions (n fixed : Nat) (i : Fin n) : List (Expr (InputAtom (Fin n))) :=
  ((List.finRange n).take fixed).flatMap fun j =>
    [positiveAtom j i,negativeAtom j i,positiveAtom i j,negativeAtom i j]

theorem signature_expression_value (G : Network (Fin n)) (fixed : Nat) (i : Fin n) :
    (signatureExpressions n fixed i).map (Expr.evaluate (assignmentOfNetwork G)) =
      anchorSignature G fixed i := by
  classical
  unfold signatureExpressions anchorSignature
  rw [List.map_flatMap]
  apply flatMap_eq_of_mem
  intro j _
  simp [positiveAtom,negativeAtom,Expr.evaluate,assignmentOfNetwork]

theorem signature_expression_length (n fixed : Nat) (i j : Fin n) :
    (signatureExpressions n fixed i).length = (signatureExpressions n fixed j).length := by
  unfold signatureExpressions
  induction ((List.finRange n).take fixed) with
  | nil => rfl
  | cons a as ih => simp [ih]

def anchorOrderAssertions (n fixed : Nat) : List (Expr (InputAtom (Fin n))) :=
  ((List.finRange n).filter (fun i => fixed ≤ i.val)).flatMap fun i =>
    ((List.finRange n).filter (fun j => i.val < j.val)).map fun j =>
      lexLEExpr (signatureExpressions n fixed i) (signatureExpressions n fixed j)

theorem anchor_order_assertions_valid (G : Network (Fin n)) (fixed : Nat)
    (ordered : ∀ i j : Fin n, fixed ≤ i.val → i.val < j.val →
      anchoredSortKey G fixed i ≤ anchoredSortKey G fixed j) :
    ∀ e ∈ anchorOrderAssertions n fixed, e.evaluate (assignmentOfNetwork G) = true := by
  intro e member
  obtain ⟨i,iMember,found⟩ := List.mem_flatMap.mp member
  obtain ⟨j,jMember,rfl⟩ := List.mem_map.mp found
  have free := of_decide_eq_true (List.mem_filter.mp iMember).2
  have before := of_decide_eq_true (List.mem_filter.mp jMember).2
  have signature := (anchored_key_components G fixed i j (ordered i j free before)).1
  apply lex_le_expr_valid _ _ _ (signature_expression_length n fixed i j)
  rw [signature_expression_value,signature_expression_value]
  exact signature

theorem anchor_vertex_bound (n k : Nat) (bound : k < n) (i : Fin n)
    (member : i ∈ anchorIndices n k bound) : i.val < k := by
  unfold anchorIndices at member
  obtain ⟨j,eq⟩ := List.mem_ofFn.mp member
  exact eq ▸ j.isLt

/-- Preserve the anchor properties while renaming vertices outside the fixed
cycle and its external source. -/
def LabeledAnchor.relabelSuffix {G : Network (Fin n)} (anchor : LabeledAnchor G)
    (r : VertexRelabel (Fin n) (Fin n))
    (preserve : ∀ i : Fin n, i.val < anchor.length + 1 → r.forward i = i) :
    LabeledAnchor (relabelNetwork G anchor.relabel) := by
  classical
  let H := relabelNetwork G anchor.relabel
  have backward : ∀ i : Fin n, i.val < anchor.length + 1 → r.backward i = i := by
    intro i before
    exact (congrArg r.backward (preserve i before)).symm.trans (r.leftInverse i)
  have mapped : (anchorIndices n anchor.length anchor.lengthUpper).map r.backward =
      anchorIndices n anchor.length anchor.lengthUpper := by
    calc
      _ = (anchorIndices n anchor.length anchor.lengthUpper).map id := by
        apply List.map_congr_left
        intro i member
        exact backward i (by have := anchor_vertex_bound n anchor.length anchor.lengthUpper i member; omega)
      _ = _ := List.map_id _
  have lower := anchor.lengthLower
  have upper := anchor.lengthUpper
  have distanceUpper := anchor.distanceUpper
  refine ⟨anchor.length,anchor.distance,anchor.lengthLower,anchor.lengthUpper,anchor.distancePositive,
    anchor.distanceUpper,r,?_,?_,?_,?_⟩
  · have internal := relabel_internal_cycle H r _ _ anchor.internalCycle
    have rootBackward := backward (⟨0,by omega⟩ : Fin n) (by change 0 < anchor.length + 1; omega)
    rw [rootBackward,mapped] at internal
    exact internal
  · change H.positive (r.forward ⟨anchor.length,anchor.lengthUpper⟩) (r.forward ⟨0,by omega⟩)
    rw [preserve (⟨anchor.length,upper⟩ : Fin n) (by change anchor.length < anchor.length+1; omega),
      preserve (⟨0,by omega⟩ : Fin n) (by change 0 < anchor.length+1; omega)]
    exact anchor.positiveExternal
  · change H.negative (r.forward ⟨anchor.length,anchor.lengthUpper⟩) (r.forward ⟨anchor.distance,by omega⟩)
    rw [preserve (⟨anchor.length,upper⟩ : Fin n) (by change anchor.length < anchor.length+1; omega),
      preserve (⟨anchor.distance,by omega⟩ : Fin n) (by change anchor.distance < anchor.length+1; omega)]
    exact anchor.negativeExternal
  · intro u vertices shorter distinct negative
    by_cases conflict : ∃ j ∈ vertices, cycleConflict (relabelNetwork H r) vertices u j
    · exact conflict
    · exfalso
      have internal : InternalLocalNegativeCycle (relabelNetwork H r) u vertices :=
        ⟨distinct,negative,fun j member h => conflict ⟨j,member,h⟩⟩
      have restored := relabel_internal_cycle (relabelNetwork H r) r.reverse u vertices internal
      rw [relabel_network_back H r] at restored
      have less : (vertices.map r.reverse.backward).length < anchor.length := by simpa using shorter
      obtain ⟨j,member,h⟩ := anchor.shorterConflict _ _ less restored.1 restored.2.1
      exact restored.2.2 j member h

#print axioms anchor_order_assertions_valid
#print axioms LabeledAnchor.relabelSuffix

end AndNet
