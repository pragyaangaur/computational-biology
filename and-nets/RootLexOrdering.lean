module

public import AncestorOrderEncoding

@[expose] public section

namespace AndNet

def composeRelabel (r : VertexRelabel B C) (s : VertexRelabel A B) : VertexRelabel A C :=
  ⟨fun x => r.forward (s.forward x),fun x => s.backward (r.backward x),
   fun x => by simp [r.leftInverse,s.leftInverse],
   fun x => by simp [s.rightInverse,r.rightInverse]⟩

def RootDegreeSorted (G : Network (Fin n)) : Prop :=
  ∀ i j : Fin n, i.val < j.val →
    (positiveAncestors G i).length ≤ (positiveAncestors G j).length ∧
    ((positiveAncestors G i).length = (positiveAncestors G j).length →
      negativeIndegree G i ≤ negativeIndegree G j)

def RootLexLeader (G : Network (Fin n)) : Prop :=
  ∀ i j : Fin n, i.val < j.val →
    (positiveAncestors G i).length = (positiveAncestors G j).length →
    negativeIndegree G i = negativeIndegree G j →
    bitWord (adjacencyWord G) ≤ bitWord (adjacencyWord (relabelNetwork G (swapRelabel i j)))

theorem equal_root_key_swap (G : Network (Fin n)) (a b : Fin n)
    (ancestors : (positiveAncestors G a).length = (positiveAncestors G b).length)
    (degree : negativeIndegree G a = negativeIndegree G b) :
    ∀ i, (positiveAncestors (relabelNetwork G (swapRelabel a b)) i).length =
      (positiveAncestors G i).length ∧
      negativeIndegree (relabelNetwork G (swapRelabel a b)) i = negativeIndegree G i := by
  intro i
  rw [relabel_positive_ancestor_count,relabel_negative_indegree]
  change (positiveAncestors G (swapVertex a b i)).length = (positiveAncestors G i).length ∧
    negativeIndegree G (swapVertex a b i) = negativeIndegree G i
  by_cases eqA : i = a
  · subst i
    simp [swapVertex,ancestors,degree]
  · by_cases eqB : i = b
    · subst i
      simp [swapVertex,eqA,ancestors,degree]
    · simp [swapVertex,eqA,eqB]

theorem positive_lex_sorted_root_partition_exists (G : Network (Fin n)) (acyclicG : acyclic G.positive) :
    ∃ (r : VertexRelabel (Fin n) (Fin n)) (k : Nat), k ≤ n ∧
      (∀ i j, (relabelNetwork G r).positive i j → i.val < j.val) ∧
      (∀ i, (∀ u, ¬ (relabelNetwork G r).positive u i) ↔ i.val < k) ∧
      RootDegreeSorted (relabelNetwork G r) ∧ RootLexLeader (relabelNetwork G r) := by
  obtain ⟨original,_,_,_,_,sorted⟩ := positive_degree_sorted_root_partition_exists G acyclicG
  obtain ⟨r,rootSorted,minimal⟩ := minimum_nat_key
    (fun r : VertexRelabel (Fin n) (Fin n) => RootDegreeSorted (relabelNetwork G r))
    (fun r => bitWord (adjacencyWord (relabelNetwork G r))) ⟨original,sorted⟩
  let H := relabelNetwork G r
  have acyclicH : acyclic H.positive := by
    intro i j edge reach
    exact acyclicG _ _ edge ((relabel_positive_reach G r _ _).mp reach)
  have topo : ∀ i j, H.positive i j → i.val < j.val := by
    intro i j edge
    have strict := positive_ancestor_count_lt H acyclicH i j edge
    by_cases before : i.val < j.val
    · exact before
    · exfalso
      rcases Nat.eq_or_lt_of_le (by omega : j.val ≤ i.val) with eq | lt
      · have same : i = j := Fin.ext eq.symm
        subst j
        omega
      · have order : (positiveAncestors H j).length ≤ (positiveAncestors H i).length := (rootSorted j i lt).1
        omega
  have down : ∀ i j, i.val < j.val → (∀ u, ¬ H.positive u j) → ∀ u, ¬ H.positive u i := by
    intro i j before root
    have count := (root_ancestor_count H acyclicH j).mpr root
    have sorted : (positiveAncestors H i).length ≤ (positiveAncestors H j).length := (rootSorted i j before).1
    have nonzero := positive_ancestor_count_nonzero H i
    exact (root_ancestor_count H acyclicH i).mp (by omega)
  obtain ⟨k,bound,rootPrefix⟩ := finite_prefix_exists (fun i => ∀ u, ¬ H.positive u i) down
  refine ⟨r,k,bound,topo,rootPrefix,rootSorted,?_⟩
  intro i j before ancestors degree
  let s := swapRelabel i j
  have sameKeys := equal_root_key_swap H i j ancestors degree
  have sortedSwap : RootDegreeSorted (relabelNetwork H s) := by
    intro a b before
    rw [(sameKeys a).1,(sameKeys b).1,(sameKeys a).2,(sameKeys b).2]
    exact rootSorted a b before
  exact minimal (composeRelabel r s) sortedSwap

def adjacencyExpressions (n : Nat) (relabel : Fin n → Fin n) : List (Expr (InputAtom (Fin n))) :=
  (List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j =>
    [positiveAtom (relabel j) (relabel i),negativeAtom (relabel j) (relabel i)]

theorem adjacency_expression_value (G : Network (Fin n)) (r : VertexRelabel (Fin n) (Fin n)) :
    (adjacencyExpressions n r.forward).map (Expr.evaluate (assignmentOfNetwork G)) =
      adjacencyWord (relabelNetwork G r) := by
  classical
  unfold adjacencyExpressions adjacencyWord
  rw [List.map_flatMap]
  apply flatMap_eq_of_mem
  intro i _
  rw [List.map_flatMap]
  apply flatMap_eq_of_mem
  intro j _
  simp [positiveAtom,negativeAtom,Expr.evaluate,assignmentOfNetwork,relabelNetwork] <;> exact ⟨rfl,rfl⟩

theorem adjacency_expression_length (n : Nat) (r s : Fin n → Fin n) :
    (adjacencyExpressions n r).length = (adjacencyExpressions n s).length := by
  simp [adjacencyExpressions,List.length_flatMap]

def rootLexAssertions (n : Nat) : List (Expr (InputAtom (Fin n))) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => i.val < j.val).map fun j =>
      .or (.not (.and (equalCountExpr (ancestorCountExpressions n i) (ancestorCountExpressions n j))
        (equalCountExpr (degreeBits n i true) (degreeBits n j true))))
        (lexLEExpr (adjacencyExpressions n id) (adjacencyExpressions n (swapVertex i j)))

theorem root_lex_assertions_valid (G : Network (Fin n)) (leader : RootLexLeader G) :
    ∀ e ∈ rootLexAssertions n, e.evaluate (assignmentOfNetwork G) = true := by
  classical
  intro e member
  obtain ⟨i,_,found⟩ := List.mem_flatMap.mp member
  obtain ⟨j,jMember,rfl⟩ := List.mem_map.mp found
  have before := of_decide_eq_true (List.mem_filter.mp jMember).2
  simp only [Expr.evaluate,Bool.or_eq_true]
  let sameAncestors := equalCountExpr (ancestorCountExpressions n i) (ancestorCountExpressions n j)
  let sameDegree := equalCountExpr (degreeBits n i true) (degreeBits n j true)
  by_cases same : (sameAncestors.evaluate (assignmentOfNetwork G) &&
      sameDegree.evaluate (assignmentOfNetwork G)) = true
  · apply Or.inr
    have both := same
    simp only [Bool.and_eq_true] at both
    have ancestors := equal_count_expr_sound (assignmentOfNetwork G) _ _ both.1
    rw [ancestor_count_expression_value,ancestor_count_expression_value] at ancestors
    have degree := equal_count_expr_sound (assignmentOfNetwork G) _ _ both.2
    rw [degree_bits_value,degree_bits_value] at degree
    apply lex_le_expr_valid _ _ _ (adjacency_expression_length n _ _)
    let identity : VertexRelabel (Fin n) (Fin n) := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
    have left := adjacency_expression_value G identity
    have right := adjacency_expression_value G (swapRelabel i j)
    change (adjacencyExpressions n id).map _ = adjacencyWord G at left
    change (adjacencyExpressions n (swapVertex i j)).map _ = _ at right
    rw [left,right]
    exact leader i j before ancestors degree
  · apply Or.inl
    change !(sameAncestors.evaluate (assignmentOfNetwork G) && sameDegree.evaluate (assignmentOfNetwork G)) = true
    rw [Bool.eq_false_iff.mpr same]
    rfl

#print axioms positive_lex_sorted_root_partition_exists
#print axioms root_lex_assertions_valid

end AndNet
