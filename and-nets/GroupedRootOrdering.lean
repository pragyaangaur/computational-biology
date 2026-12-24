module

public import RootDecision

@[expose] public section

namespace AndNet

/-- Sort the initial root labels while fixing every positive-input target. -/
def sortedPrefix (n fixed : Nat) (key : Fin n → Nat) : List (Fin n) :=
  ((List.finRange n).take fixed).mergeSort (fun a b => decide (key a ≤ key b)) ++ (List.finRange n).drop fixed

theorem sortedPrefix_perm (n fixed : Nat) (key : Fin n → Nat) :
    (sortedPrefix n fixed key).Perm (List.finRange n) := by
  unfold sortedPrefix
  have perm := List.Perm.append_right ((List.finRange n).drop fixed)
    (List.mergeSort_perm ((List.finRange n).take fixed) (fun a b => decide (key a ≤ key b)))
  simpa using perm

theorem sortedPrefix_pairs (n fixed : Nat) (key : Fin n → Nat) :
    (((List.finRange n).take fixed).mergeSort (fun a b => decide (key a ≤ key b))).Pairwise (fun a b => key a ≤ key b) := by
  have sorted := List.pairwise_mergeSort (le := fun a b : Fin n => decide (key a ≤ key b))
    (fun a b c first second => decide_eq_true (Nat.le_trans (of_decide_eq_true first) (of_decide_eq_true second)))
    (fun a b => by rcases Nat.le_total (key a) (key b) with h | h <;> simp [h])
    ((List.finRange n).take fixed)
  exact sorted.imp (fun h => of_decide_eq_true h)

theorem sorting_preserves_suffix (n fixed : Nat) (fixedBound : fixed ≤ n) (key : Fin n → Nat) :
    ∃ r : VertexRelabel (Fin n) (Fin n),
      (∀ i, fixed ≤ i.val → r.forward i = i) ∧
      (∀ i j : Fin n, j.val < fixed → i.val < j.val → key (r.forward i) ≤ key (r.forward j)) := by
  let headOrder := ((List.finRange n).take fixed).mergeSort (fun a b => decide (key a ≤ key b))
  let suffix := (List.finRange n).drop fixed
  let order := sortedPrefix n fixed key
  let r := listRelabel order (sortedPrefix_perm n fixed key)
  have prefixLength : headOrder.length = fixed := by simp [headOrder,Nat.min_eq_left fixedBound]
  refine ⟨r,?_ ,?_⟩
  · intro i after
    change (headOrder ++ suffix)[i.val]'(by have h := i.isLt; simp [prefixLength,suffix]; omega) = i
    rw [List.getElem_append_right (by rw [prefixLength]; exact after)]
    simp only [prefixLength, suffix, List.getElem_drop]
    apply Fin.ext
    simp [Nat.add_sub_of_le after]
  · intro i j before ordered
    have iBound : i.val < headOrder.length := by omega
    have jBound : j.val < headOrder.length := by omega
    have forwardI : r.forward i = headOrder[i.val] := by
      change (headOrder ++ suffix)[i.val]'(by have h := i.isLt; simp [prefixLength,suffix]; omega) = _
      rw [List.getElem_append_left iBound]
    have forwardJ : r.forward j = headOrder[j.val] := by
      change (headOrder ++ suffix)[j.val]'(by have h := j.isLt; simp [prefixLength,suffix]; omega) = _
      rw [List.getElem_append_left jBound]
    rw [forwardI,forwardJ]
    exact (sortedPrefix_pairs n fixed key).rel_getElem_of_lt iBound jBound ordered

/-- Positive outgoing patterns are sorted first, and negative indegree breaks
 ties within the same pattern. -/
noncomputable def rootOutgoingWord (G : Network (Fin n)) (roots : Nat) (j : Fin n) : List Bool := by
  classical
  exact ((List.finRange n).filter (fun i => roots ≤ i.val)).map (fun i => decide (G.positive j i))

noncomputable def rootOutgoingKey (G : Network (Fin n)) (roots : Nat) (j : Fin n) : Nat :=
  bitWord (rootOutgoingWord G roots j) * (n+1) + negativeIndegree G j

def RootPatternSorted (G : Network (Fin n)) (roots : Nat) : Prop :=
  ∀ i j : Fin n, j.val < roots → i.val < j.val →
    bitWord (rootOutgoingWord G roots i) ≤ bitWord (rootOutgoingWord G roots j) ∧
    (bitWord (rootOutgoingWord G roots i) = bitWord (rootOutgoingWord G roots j) →
      negativeIndegree G i ≤ negativeIndegree G j)

theorem relabel_root_outgoing_word (G : Network (Fin n)) (roots : Nat) (r : VertexRelabel (Fin n) (Fin n))
    (preserves : ∀ i, roots ≤ i.val → r.forward i = i) (j : Fin n) :
    rootOutgoingWord (relabelNetwork G r) roots j = rootOutgoingWord G roots (r.forward j) := by
  classical
  unfold rootOutgoingWord
  apply List.map_congr_left
  intro i member
  have after : roots ≤ i.val := of_decide_eq_true (List.mem_filter.mp member).2
  simp [relabelNetwork,preserves i after]

theorem relabel_root_outgoing_key (G : Network (Fin n)) (roots : Nat) (r : VertexRelabel (Fin n) (Fin n))
    (preserves : ∀ i, roots ≤ i.val → r.forward i = i) (j : Fin n) :
    rootOutgoingKey (relabelNetwork G r) roots j = rootOutgoingKey G roots (r.forward j) := by
  simp [rootOutgoingKey, relabel_root_outgoing_word G roots r preserves, relabel_negative_indegree]

theorem grouped_root_relabel_exists (G : Network (Fin n)) (roots : Nat) (bound : roots ≤ n)
    (order : ∀ j i, G.positive j i → j.val < i.val)
    (root : ∀ i, (∀ u, ¬ G.positive u i) ↔ i.val < roots)
    (sorted : RootDegreeSorted G) :
    ∃ r : VertexRelabel (Fin n) (Fin n),
      let H := relabelNetwork G r
      (∀ j i, H.positive j i → j.val < i.val) ∧
      (∀ i, (∀ u, ¬ H.positive u i) ↔ i.val < roots) ∧
      RootPatternSorted H roots ∧
      (∀ i j : Fin n, roots ≤ i.val → i.val < j.val →
        (positiveAncestors H i).length ≤ (positiveAncestors H j).length ∧
        ((positiveAncestors H i).length = (positiveAncestors H j).length → negativeIndegree H i ≤ negativeIndegree H j)) := by
  classical
  obtain ⟨r,preserves,ordered⟩ := sorting_preserves_suffix n roots bound (rootOutgoingKey G roots)
  let H := relabelNetwork G r
  have rootMap : ∀ i, (r.forward i).val < roots ↔ i.val < roots := by
    intro i
    constructor
    · intro before
      by_cases after : roots ≤ i.val
      · rw [preserves i after] at before
        omega
      · omega
    · intro before
      by_cases after : roots ≤ (r.forward i).val
      · have same : r.forward i = i := r.injective (preserves (r.forward i) after)
        rw [same] at after
        omega
      · omega
  have rootH : ∀ i, (∀ u, ¬ H.positive u i) ↔ i.val < roots := by
    intro i
    rw [← rootMap i, ← root (r.forward i)]
    constructor
    · intro noInputs u positive
      exact noInputs (r.backward u) (by simpa [H,relabelNetwork,r.rightInverse] using positive)
    · intro noInputs u positive
      exact noInputs (r.forward u) positive
  have orderH : ∀ j i, H.positive j i → j.val < i.val := by
    intro j i positive
    have afterI : roots ≤ i.val := by
      by_cases before : i.val < roots
      · exact False.elim ((rootH i).mpr before j positive)
      · omega
    by_cases beforeJ : j.val < roots
    · omega
    · have afterJ : roots ≤ j.val := by omega
      have original := order (r.forward j) (r.forward i) positive
      simpa [preserves j afterJ,preserves i afterI] using original
  refine ⟨r,orderH,rootH,?_ ,?_⟩
  · intro i j before increasing
    have keyOrder : rootOutgoingKey H roots i ≤ rootOutgoingKey H roots j := by
      rw [relabel_root_outgoing_key G roots r preserves, relabel_root_outgoing_key G roots r preserves]
      exact ordered i j before increasing
    have iBound : negativeIndegree H i < n+1 := Nat.lt_succ_of_le (negativeIndegree_bound H i)
    have jBound : negativeIndegree H j < n+1 := Nat.lt_succ_of_le (negativeIndegree_bound H j)
    exact packed_order (n+1) (bitWord (rootOutgoingWord H roots i)) (negativeIndegree H i)
      (bitWord (rootOutgoingWord H roots j)) (negativeIndegree H j) iBound jBound keyOrder
  · intro i j after increasing
    have afterJ : roots ≤ j.val := by omega
    simpa [H,relabel_positive_ancestor_count,relabel_negative_indegree,preserves i after,preserves j afterJ]
      using sorted i j increasing

def rootOutgoingExpressions (n roots : Nat) (j : Fin n) : List (Expr (InputAtom (Fin n))) :=
  ((List.finRange n).filter fun i => roots ≤ i.val).map fun i => positiveAtom j i

theorem root_outgoing_expression_value (G : Network (Fin n)) (roots : Nat) (j : Fin n) :
    (rootOutgoingExpressions n roots j).map (Expr.evaluate (assignmentOfNetwork G)) = rootOutgoingWord G roots j := by
  classical
  simp [rootOutgoingExpressions,rootOutgoingWord,List.map_map,Function.comp_def,positiveAtom,Expr.evaluate,assignmentOfNetwork]

def rootOutgoingEqual (n roots : Nat) (i j : Fin n) : Expr (InputAtom (Fin n)) :=
  Expr.all (((List.finRange n).filter fun k => roots ≤ k.val).map fun k =>
    .not (.xor (positiveAtom i k) (positiveAtom j k)))

theorem root_outgoing_equal_word_eq (G : Network (Fin n)) (roots : Nat) (i j : Fin n)
    (equal : (rootOutgoingEqual n roots i j).evaluate (assignmentOfNetwork G) = true) :
    bitWord (rootOutgoingWord G roots i) = bitWord (rootOutgoingWord G roots j) := by
  classical
  have words : rootOutgoingWord G roots i = rootOutgoingWord G roots j := by
    unfold rootOutgoingWord
    apply List.map_congr_left
    intro k member
    rw [rootOutgoingEqual,Expr.all_evaluate] at equal
    have check := (List.all_eq_true.mp equal) _ (List.mem_map.mpr ⟨k,member,rfl⟩)
    have same : (positiveAtom i k).evaluate (assignmentOfNetwork G) =
        (positiveAtom j k).evaluate (assignmentOfNetwork G) := by
      cases a : (positiveAtom i k).evaluate (assignmentOfNetwork G) <;>
        cases b : (positiveAtom j k).evaluate (assignmentOfNetwork G) <;> simp_all [Expr.evaluate]
    simpa [positiveAtom,Expr.evaluate,assignmentOfNetwork] using same
  rw [words]

def rootPatternOrderAssertions (n roots : Nat) : List (Expr (InputAtom (Fin n))) :=
  ((List.finRange n).filter fun i => i.val < roots).flatMap fun i =>
    ((List.finRange n).filter fun j => i.val < j.val && j.val < roots).flatMap fun j =>
      [lexLEExpr (rootOutgoingExpressions n roots i) (rootOutgoingExpressions n roots j),
        .or (.not (rootOutgoingEqual n roots i j)) (countLEExpr (degreeBits n i true) (degreeBits n j true))]

theorem root_pattern_order_assertions_valid (G : Network (Fin n)) (roots : Nat) (sorted : RootPatternSorted G roots) :
    ∀ e ∈ rootPatternOrderAssertions n roots, e.evaluate (assignmentOfNetwork G) = true := by
  intro e member
  obtain ⟨i,_,rest⟩ := List.mem_flatMap.mp member
  obtain ⟨j,jMember,rest⟩ := List.mem_flatMap.mp rest
  have ordered := (List.mem_filter.mp jMember).2
  simp only [Bool.and_eq_true] at ordered
  have before := of_decide_eq_true ordered.1
  have root := of_decide_eq_true ordered.2
  have order := sorted i j root before
  simp only [List.mem_cons,List.not_mem_nil,or_false] at rest
  rcases rest with rfl | rfl
  · apply lex_le_expr_valid
    · simp [rootOutgoingExpressions]
    · rw [root_outgoing_expression_value,root_outgoing_expression_value]
      exact order.1
  · simp only [Expr.evaluate,Bool.or_eq_true]
    by_cases equal : (rootOutgoingEqual n roots i j).evaluate (assignmentOfNetwork G) = true
    · apply Or.inr
      apply count_le_expr_valid
      rw [degree_bits_value,degree_bits_value]
      exact order.2 (root_outgoing_equal_word_eq G roots i j equal)
    · apply Or.inl
      rw [Bool.eq_false_iff.mpr equal]
      rfl

def suffixDegreeOrderAssertions (n roots : Nat) : List (Expr (InputAtom (Fin n))) :=
  ((List.finRange n).filter fun i => roots ≤ i.val).flatMap fun i =>
    ((List.finRange n).filter fun j => i.val < j.val).flatMap fun j =>
      [countLEExpr (ancestorCountExpressions n i) (ancestorCountExpressions n j),
        .or (.not (equalCountExpr (ancestorCountExpressions n i) (ancestorCountExpressions n j)))
          (countLEExpr (degreeBits n i true) (degreeBits n j true))]

theorem suffix_degree_order_assertions_valid (G : Network (Fin n)) (roots : Nat)
    (sorted : ∀ i j : Fin n, roots ≤ i.val → i.val < j.val →
      (positiveAncestors G i).length ≤ (positiveAncestors G j).length ∧
      ((positiveAncestors G i).length = (positiveAncestors G j).length → negativeIndegree G i ≤ negativeIndegree G j)) :
    ∀ e ∈ suffixDegreeOrderAssertions n roots, e.evaluate (assignmentOfNetwork G) = true := by
  intro e member
  obtain ⟨i,iMember,rest⟩ := List.mem_flatMap.mp member
  obtain ⟨j,jMember,rest⟩ := List.mem_flatMap.mp rest
  have order := sorted i j (of_decide_eq_true (List.mem_filter.mp iMember).2)
    (of_decide_eq_true (List.mem_filter.mp jMember).2)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at rest
  rcases rest with rfl | rfl
  · apply count_le_expr_valid
    rw [ancestor_count_expression_value,ancestor_count_expression_value]
    exact order.1
  · simp only [Expr.evaluate,Bool.or_eq_true]
    by_cases equal : (equalCountExpr (ancestorCountExpressions n i) (ancestorCountExpressions n j)).evaluate (assignmentOfNetwork G) = true
    · apply Or.inr
      have counts := equal_count_expr_sound (assignmentOfNetwork G) _ _ equal
      rw [ancestor_count_expression_value,ancestor_count_expression_value] at counts
      apply count_le_expr_valid
      rw [degree_bits_value,degree_bits_value]
      exact order.2 counts
    · apply Or.inl
      rw [Bool.eq_false_iff.mpr equal]
      rfl

def groupedRootBase (n roots maxCycle fuel faces : Nat) : List (Expr (InputAtom (Fin n))) :=
  rankedAssertions n maxCycle fuel faces ++ positiveOrderAssertions n roots ++
    rootPatternOrderAssertions n roots ++ suffixDegreeOrderAssertions n roots ++
    rootPairRankingAssertions n roots ++ twoPositiveSinkAssertions n roots ++ twoMissingPositiveRowAssertions n ++
    ((List.finRange n).flatMap fun v => symbolicFace n [v] (fun _ => false) ++
      zeroAlternateClosureAssertions n v ++ [reachableBlockerPairAssertion n v])

theorem grouped_root_base_valid (G : Network (Fin n)) (roots maxCycle fuel faces : Nat)
    (conditions : FiniteMinimalConditions G) (normalized : ∀ i j s, UnaryRow G i j s → s = false)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x)
    (order : ∀ j i, G.positive j i → j.val < i.val)
    (root : ∀ i, (∀ u, ¬ G.positive u i) ↔ i.val < roots)
    (grouped : RootPatternSorted G roots)
    (sorted : ∀ i j : Fin n, roots ≤ i.val → i.val < j.val →
      (positiveAncestors G i).length ≤ (positiveAncestors G j).length ∧
      ((positiveAncestors G i).length = (positiveAncestors G j).length → negativeIndegree G i ≤ negativeIndegree G j)) :
    ∀ e ∈ groupedRootBase n roots maxCycle fuel faces, e.evaluate (assignmentOfNetwork G) = true := by
  intro e member
  simp only [groupedRootBase,List.mem_append] at member
  rcases member with ((((((ranked | topo) | pattern) | suffix) | facesMember) | sink) | omitted) | reach
  · exact ranked_assertions_valid G maxCycle fuel faces conditions normalized disjoint noCycle noFixed smaller e ranked
  · exact positive_order_assertions_valid G roots order root e topo
  · exact root_pattern_order_assertions_valid G roots grouped e pattern
  · exact suffix_degree_order_assertions_valid G roots sorted e suffix
  · exact root_pair_ranking_assertions_valid G roots disjoint noCycle e facesMember
  · exact two_positive_sink_assertions_valid G roots root conditions disjoint noCycle noFixed smaller e sink
  · exact two_missing_positive_row_assertions_valid G disjoint noCycle noFixed smaller e omitted
  · obtain ⟨v,_,extra⟩ := List.mem_flatMap.mp reach
    rcases List.mem_append.mp extra with state | pair
    · rcases List.mem_append.mp state with face | closure
      · exact symbolic_face_valid G [v] (fun _ => false) (by simp) noCycle noFixed smaller e face
      · exact zero_alternate_closure_assertions_valid G v disjoint noCycle noFixed smaller e closure
    · have same := List.mem_singleton.mp pair
      subst e
      exact reachable_blocker_pair_assertion_valid G v disjoint noCycle noFixed smaller

def groupedRootAssertions (n roots maxCycle fuel faces : Nat) : List (Expr (InputAtom (Fin n))) :=
  compactAssertions n roots (groupedRootBase n roots maxCycle fuel faces)

def groupedRootFormula (n roots maxCycle fuel faces : Nat) : Std.Sat.CNF Nat :=
  numberFormula (compileNaryAssertions (groupedRootAssertions n roots maxCycle fuel faces))

theorem grouped_root_assertions_valid (G : Network (Fin n)) (roots maxCycle fuel faces : Nat)
    (conditions : FiniteMinimalConditions G) (normalized : ∀ i j s, UnaryRow G i j s → s = false)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x)
    (order : ∀ j i, G.positive j i → j.val < i.val)
    (root : ∀ i, (∀ u, ¬ G.positive u i) ↔ i.val < roots)
    (grouped : RootPatternSorted G roots)
    (sorted : ∀ i j : Fin n, roots ≤ i.val → i.val < j.val →
      (positiveAncestors G i).length ≤ (positiveAncestors G j).length ∧
      ((positiveAncestors G i).length = (positiveAncestors G j).length → negativeIndegree G i ≤ negativeIndegree G j)) :
    ∀ e ∈ groupedRootAssertions n roots maxCycle fuel faces, e.evaluate (assignmentOfNetwork G) = true := by
  intro e member
  simp only [groupedRootAssertions,compactAssertions,List.mem_append] at member
  rcases member with (simplified | topo) | loop
  · obtain ⟨original,belongs,rfl⟩ := List.mem_map.mp (List.mem_filter.mp simplified).1
    rw [Expr.simplify_with_eval _ _ (root_known_value_valid G roots conditions order root)]
    exact grouped_root_base_valid G roots maxCycle fuel faces conditions normalized disjoint noCycle noFixed smaller
      order root grouped sorted original belongs
  · exact positive_order_assertions_valid G roots order root e topo
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp loop
    simp only [Expr.evaluate]
    rw [Bool.eq_false_iff.mpr (fun present => conditions.noNegativeLoop i ((negative_atom_iff G i i).mp present))]
    rfl

theorem grouped_root_relabel_refutes (G : Network (Fin n)) (roots maxCycle fuel faces : Nat)
    (bound : roots ≤ n)
    (sound : ∀ H : Network (Fin n), RootPatternSorted H roots →
      (∀ j i, H.positive j i → j.val < i.val) →
      (∀ i, (∀ u, ¬ H.positive u i) ↔ i.val < roots) →
      (∀ a b, H.positive a b → ¬ H.negative a b) →
      NoDerivativeNegativeCycle H →
      (∀ e ∈ groupedRootAssertions n roots maxCycle fuel faces, e.evaluate (assignmentOfNetwork H) = true) → False)
    (normalized : ∀ i j s, UnaryRow G i j s → s = false)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x)
    (order : ∀ j i, G.positive j i → j.val < i.val)
    (root : ∀ i, (∀ u, ¬ G.positive u i) ↔ i.val < roots)
    (sorted : RootDegreeSorted G) : False := by
  obtain ⟨r,hOrder,hRoot,hGrouped,hSorted⟩ := grouped_root_relabel_exists G roots bound order root sorted
  let H := relabelNetwork G r
  have hDisjoint : ∀ a b, H.positive a b → ¬ H.negative a b := fun a b => disjoint _ _
  have hNoCycle := relabel_no_negative_cycle G r noCycle
  have hNoFixed : ∀ x, ¬ fixed H x := fun x fixed => noFixed _ (relabel_fixed G r x fixed)
  have hNormalized := relabel_normalized_unary G r normalized
  have hConditions := finite_minimal_conditions H hDisjoint hNoCycle hNoFixed smaller
  have satisfied := grouped_root_assertions_valid H roots maxCycle fuel faces hConditions hNormalized hDisjoint
    hNoCycle hNoFixed smaller hOrder hRoot hGrouped hSorted
  exact sound H hGrouped hOrder hRoot hDisjoint hNoCycle satisfied

theorem grouped_root_assignment_refutes (G : Network (Fin n)) (roots maxCycle fuel faces : Nat)
    (bound : roots ≤ n)
    (sound : ¬ ∃ assignment : InputAtom (Fin n) → Bool,
      ∀ e ∈ groupedRootAssertions n roots maxCycle fuel faces, e.evaluate assignment = true)
    (normalized : ∀ i j s, UnaryRow G i j s → s = false)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x)
    (order : ∀ j i, G.positive j i → j.val < i.val)
    (root : ∀ i, (∀ u, ¬ G.positive u i) ↔ i.val < roots)
    (sorted : RootDegreeSorted G) : False :=
  grouped_root_relabel_refutes G roots maxCycle fuel faces bound
    (fun _ _ _ _ _ _ satisfied => sound ⟨_,satisfied⟩) normalized disjoint noCycle noFixed smaller order root sorted

theorem grouped_root_formula_refutes (G : Network (Fin n)) (roots maxCycle fuel faces : Nat)
    (bound : roots ≤ n) (unsat : (groupedRootFormula n roots maxCycle fuel faces).Unsat)
    (normalized : ∀ i j s, UnaryRow G i j s → s = false)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x)
    (order : ∀ j i, G.positive j i → j.val < i.val)
    (root : ∀ i, (∀ u, ¬ G.positive u i) ↔ i.val < roots)
    (sorted : RootDegreeSorted G) : False :=
  grouped_root_assignment_refutes G roots maxCycle fuel faces bound
    (nary_unsat_refutes _ ((numberFormula_unsat_iff _).mp unsat))
    normalized disjoint noCycle noFixed smaller order root sorted

/-- Parity closure at the zero state and each one-row activation state.
These constrain every cycle length at the selected states, including cycles
longer than the explicit cycle enumeration. -/
def groupedActivationParityAssertions (n roots : Nat) : List (Expr (InputAtom (Fin n))) :=
  unionParityAssertions n [] ++
  (((List.finRange n).filter fun i => roots ≤ i.val).flatMap fun i =>
    (none :: (((List.finRange n).filter fun j => j.val < i.val).map some)).flatMap fun omitted =>
      unionParityAssertions n [(i,omitted)])

theorem grouped_activation_parity_valid (G : Network (Fin n)) (roots : Nat)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b) (noCycle : NoDerivativeNegativeCycle G) :
    ∀ e ∈ groupedActivationParityAssertions n roots, e.evaluate (assignmentOfNetwork G) = true := by
  intro e member
  rcases List.mem_append.mp member with zero | single
  · exact union_parity_assertions_valid G [] disjoint noCycle e zero
  · obtain ⟨i,_,rest⟩ := List.mem_flatMap.mp single
    obtain ⟨omitted,_,found⟩ := List.mem_flatMap.mp rest
    exact union_parity_assertions_valid G [(i,omitted)] disjoint noCycle e found

def groupedRootActivationAssertions (n roots maxCycle fuel faces : Nat) : List (Expr (InputAtom (Fin n))) :=
  groupedRootAssertions n roots maxCycle fuel faces ++ groupedActivationParityAssertions n roots

def groupedRootActivationFormula (n roots maxCycle fuel faces : Nat) : Std.Sat.CNF Nat :=
  numberFormula (compileNaryAssertions (groupedRootActivationAssertions n roots maxCycle fuel faces))

theorem grouped_root_activation_refutes (G : Network (Fin n)) (roots maxCycle fuel faces : Nat)
    (bound : roots ≤ n) (unsat : (groupedRootActivationFormula n roots maxCycle fuel faces).Unsat)
    (normalized : ∀ i j s, UnaryRow G i j s → s = false)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x)
    (order : ∀ j i, G.positive j i → j.val < i.val)
    (root : ∀ i, (∀ u, ¬ G.positive u i) ↔ i.val < roots)
    (sorted : RootDegreeSorted G) : False := by
  apply grouped_root_relabel_refutes G roots maxCycle fuel faces bound _ normalized disjoint noCycle noFixed smaller order root sorted
  intro H _ _ _ hDisjoint hNoCycle satisfied
  apply nary_unsat_refutes _ ((numberFormula_unsat_iff _).mp unsat)
  refine ⟨assignmentOfNetwork H,fun e member => ?_⟩
  rcases List.mem_append.mp member with base | activation
  · exact satisfied e base
  · exact grouped_activation_parity_valid H roots hDisjoint hNoCycle e activation

#print axioms grouped_root_activation_refutes

def groupedRootSplitAssertions (n roots maxCycle fuel faces mask : Nat) : List (Expr (InputAtom (Fin n))) :=
  groupedRootAssertions n roots maxCycle fuel faces ++ rootSplitAssertions n roots mask

def groupedRootSplitFormula (n roots maxCycle fuel faces mask : Nat) : Std.Sat.CNF Nat :=
  numberFormula (compileNaryAssertions (groupedRootSplitAssertions n roots maxCycle fuel faces mask))

/-- Positive inputs to the first positive-input target. In the grouped
order these are all root vertices, and the input count is at most `roots`. -/
def groupedFirstTargetInputs (n roots : Nat) : List (Expr (InputAtom (Fin n))) :=
  ((List.finRange n).take roots).map fun j =>
    if h : roots < n then positiveAtom j ⟨roots,h⟩ else .constant false

def groupedDegreeAssertions (n roots degree : Nat) : List (Expr (InputAtom (Fin n))) :=
  let inputs := groupedFirstTargetInputs n roots
  [splitLiteral (atLeastExpr inputs degree) true,
    splitLiteral (atLeastExpr inputs (degree+1)) false]

theorem grouped_degree_covers (n roots : Nat) (assignment : InputAtom (Fin n) → Bool) :
    ∃ degree, degree ≤ roots ∧ ∀ e ∈ groupedDegreeAssertions n roots degree,
      e.evaluate assignment = true := by
  let inputs := groupedFirstTargetInputs n roots
  let degree := (inputs.filter (Expr.evaluate assignment)).length
  have inputsBound : inputs.length ≤ roots := by
    simp only [inputs,groupedFirstTargetInputs,List.length_map,List.length_take]
    exact Nat.min_le_left _ _
  have bound : degree ≤ roots := Nat.le_trans (List.length_filter_le _ _) inputsBound
  refine ⟨degree,bound,?_⟩
  intro e member
  simp only [groupedDegreeAssertions,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · apply split_literal_valid
    exact (at_least_expr_iff assignment inputs degree).mpr (Nat.le_refl _)
  · apply split_literal_valid
    apply Bool.eq_false_iff.mpr
    intro holds
    have impossible := (at_least_expr_iff assignment inputs (degree+1)).mp holds
    change degree+1 ≤ degree at impossible
    omega

def groupedRootDegreeSplitAssertions (n roots maxCycle fuel faces degree : Nat) : List (Expr (InputAtom (Fin n))) :=
  groupedRootAssertions n roots maxCycle fuel faces ++ groupedDegreeAssertions n roots degree

def groupedRootDegreeSplitFormula (n roots maxCycle fuel faces degree : Nat) : Std.Sat.CNF Nat :=
  numberFormula (compileNaryAssertions (groupedRootDegreeSplitAssertions n roots maxCycle fuel faces degree))

def groupedRootDegreeMaskAssertions (n roots maxCycle fuel faces degree mask : Nat) : List (Expr (InputAtom (Fin n))) :=
  groupedRootDegreeSplitAssertions n roots maxCycle fuel faces degree ++ rootSplitAssertions n roots mask

def groupedRootDegreeMaskFormula (n roots maxCycle fuel faces degree mask : Nat) : Std.Sat.CNF Nat :=
  numberFormula (compileNaryAssertions (groupedRootDegreeMaskAssertions n roots maxCycle fuel faces degree mask))

/-- In the positive-pattern ordering, the first target's positive inputs
form a suffix of the root prefix. -/
theorem first_suffix_target_head (n roots : Nat) (proper : roots < n) :
    ((List.finRange n).filter fun i => roots ≤ i.val).head? = some ⟨roots,proper⟩ := by
  rw [List.head?_filter,List.find?_eq_some_iff_append]
  refine ⟨by simp, (List.finRange n).take roots, (List.finRange n).drop (roots+1), ?_, ?_⟩
  · have split := List.take_append_drop roots (List.finRange n)
    rw [List.drop_eq_getElem_cons (by simpa using proper)] at split
    simpa using split.symm
  · intro a member
    obtain ⟨i,bound,rfl⟩ := List.mem_take_iff_getElem.mp member
    simp only [List.length_finRange] at bound
    have before : i < roots := by omega
    simp [Nat.not_le_of_lt before]

theorem bitWord_head_monotone (left right : List Bool) (length : left.length = right.length)
    (ordered : bitWord left ≤ bitWord right) (present : left.headD false = true) : right.headD false = true := by
  cases left with
  | nil => simp at present
  | cons a tail =>
    cases right with
    | nil => simp at length
    | cons b rest =>
      have same : tail.length = rest.length := by simpa using length
      have active : a = true := by simpa using present
      subst a
      cases b
      · rw [bitWord_cons,bitWord_cons,same] at ordered
        have bound := bitWord_bound rest
        simp at ordered
        omega
      · rfl

theorem grouped_first_target_monotone (G : Network (Fin n)) (roots : Nat) (proper : roots < n)
    (sorted : RootPatternSorted G roots) (i j : Fin n) (before : j.val < roots)
    (increasing : i.val < j.val) (positive : G.positive i ⟨roots,proper⟩) : G.positive j ⟨roots,proper⟩ := by
  classical
  have same : (rootOutgoingWord G roots i).length = (rootOutgoingWord G roots j).length := by
    simp [rootOutgoingWord]
  have head (k : Fin n) : (rootOutgoingWord G roots k).headD false = decide (G.positive k ⟨roots,proper⟩) := by
    simp [rootOutgoingWord,first_suffix_target_head n roots proper]
  have active : (rootOutgoingWord G roots i).headD false = true := by
    rw [head i]
    exact decide_eq_true positive
  have result := bitWord_head_monotone _ _ same (sorted i j before increasing).1 active
  rw [head j] at result
  exact of_decide_eq_true result

theorem grouped_first_cut_exists (G : Network (Fin n)) (roots : Nat) (proper : roots < n)
    (sorted : RootPatternSorted G roots) :
    ∃ cut, cut ≤ roots ∧ ∀ j : Fin n, j.val < roots → (G.positive j ⟨roots,proper⟩ ↔ cut ≤ j.val) := by
  let P (cut : Nat) := cut = roots ∨ ∃ j : Fin n, j.val = cut ∧ j.val < roots ∧ G.positive j ⟨roots,proper⟩
  obtain ⟨cut,found,minimal⟩ := minimum_nat_key P id ⟨roots,Or.inl rfl⟩
  have bound : cut ≤ roots := minimal roots (Or.inl rfl)
  refine ⟨cut,bound,?_⟩
  intro j before
  constructor
  · intro positive
    exact minimal j.val (Or.inr ⟨j,rfl,before,positive⟩)
  · intro above
    rcases found with equal | ⟨i,index,iBefore,positive⟩
    · omega
    · by_cases same : i = j
      · simpa [same] using positive
      · have different : i.val ≠ j.val := fun eq => same (Fin.ext eq)
        have increasing : i.val < j.val := by omega
        exact grouped_first_target_monotone G roots proper sorted i j before increasing positive

def groupedCutKnownValue (roots cut : Nat) : InputAtom (Fin n) → Option Bool
  | .pos j i => if j.val < roots ∧ i.val = roots then some (decide (cut ≤ j.val)) else none
  | _ => none

theorem grouped_cut_known_valid (G : Network (Fin n)) (roots cut : Nat) (proper : roots < n)
    (cutMatches : ∀ j : Fin n, j.val < roots → (G.positive j ⟨roots,proper⟩ ↔ cut ≤ j.val)) :
    ∀ a value, groupedCutKnownValue roots cut a = some value → assignmentOfNetwork G a = value := by
  classical
  intro a value known
  cases a with
  | pos j i =>
    simp only [groupedCutKnownValue] at known
    split at known
    · rename_i selected
      cases known
      have same : i = (⟨roots,proper⟩ : Fin n) := Fin.ext selected.2
      subst i
      apply Bool.eq_iff_iff.mpr
      simpa [assignmentOfNetwork] using cutMatches j selected.1
    · contradiction
  | _ => contradiction

/-- A fixed root cutoff has exactly `roots-cut` positive inputs. This lets
an already checked degree certificate discharge its corresponding cutoff. -/
theorem grouped_cut_degree_covers (n roots cut : Nat) (proper : roots < n)
    (assignment : InputAtom (Fin n) → Bool)
    (known : ∀ a value, groupedCutKnownValue roots cut a = some value → assignment a = value) :
    ∀ e ∈ groupedDegreeAssertions n roots (roots-cut), e.evaluate assignment = true := by
  let rootList := (List.finRange n).take roots
  let predicate := fun j : Fin n => decide (cut ≤ j.val)
  have length : rootList.length = roots := by simp [rootList,Nat.min_eq_left (Nat.le_of_lt proper)]
  have index_value (i : Nat) (h : i < rootList.length) : rootList[i].val = i := by
    simp [rootList,List.getElem_take]
  have early : (rootList.take cut).filter predicate = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j member
    obtain ⟨i,bound,rfl⟩ := List.mem_take_iff_getElem.mp member
    have before : i < cut := by omega
    simp [predicate,index_value,Nat.not_le_of_lt before]
  have late : (rootList.drop cut).filter predicate = rootList.drop cut := by
    apply List.filter_eq_self.mpr
    intro j member
    obtain ⟨i,bound,rfl⟩ := List.mem_drop_iff_getElem.mp member
    simp [predicate,index_value]
  have count : ((groupedFirstTargetInputs n roots).filter (Expr.evaluate assignment)).length = roots-cut := by
    simp only [groupedFirstTargetInputs,dif_pos proper,List.filter_map,List.length_map]
    change (rootList.filter (fun j => (positiveAtom j ⟨roots,proper⟩).evaluate assignment)).length = roots-cut
    have equal : rootList.filter (fun j => (positiveAtom j ⟨roots,proper⟩).evaluate assignment) = rootList.filter predicate := by
      apply List.filter_congr
      intro j member
      obtain ⟨i,bound,rfl⟩ := List.mem_take_iff_getElem.mp member
      have before : i < roots := by omega
      simp only [List.getElem_finRange,Fin.val_cast,Fin.val_mk]
      change assignment (.pos _ _) = decide (cut ≤ i)
      exact known _ _ (by simp [groupedCutKnownValue,before])
    rw [equal,← List.take_append_drop cut rootList,List.filter_append,early,late]
    simp [length]
  intro e member
  simp only [groupedDegreeAssertions,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · apply split_literal_valid
    apply (at_least_expr_iff assignment _ _).mpr
    omega
  · apply split_literal_valid
    apply Bool.eq_false_iff.mpr
    intro holds
    have impossible := (at_least_expr_iff assignment _ _).mp holds
    omega

/-- A positive path ending at the first nonroot must consist of a single
edge from its root source: every intermediate vertex would itself be a root. -/
theorem first_target_reach_iff (G : Network (Fin n)) (roots : Nat) (proper : roots < n)
    (order : ∀ j i, G.positive j i → j.val < i.val)
    (root : ∀ i, (∀ u, ¬ G.positive u i) ↔ i.val < roots)
    (j : Fin n) (before : j.val < roots) :
    Reach G.positive j ⟨roots,proper⟩ ↔ G.positive j ⟨roots,proper⟩ := by
  constructor
  · intro reach
    rcases Reach.last_or_same reach with same | ⟨u,pre,edge⟩
    · have h := congrArg Fin.val same
      simp at h
      omega
    · have uBefore : u.val < roots := order u _ edge
      rcases Reach.last_or_same pre with same | ⟨v,_,incoming⟩
      · simpa [same] using edge
      · exact False.elim ((root u).mpr uBefore v incoming)
  · intro edge
    exact Reach.cons edge (Reach.refl _)

def groupedCutStructuralKnownValue (roots cut : Nat) : InputAtom (Fin n) → Option Bool
  | .pos j i => groupedCutKnownValue roots cut (.pos j i)
  | .neg j i => if j.val < roots ∧ i.val = roots ∧ cut ≤ j.val then some false else none
  | .ancestor j i => if j.val < roots ∧ i.val = roots then some (decide (cut ≤ j.val)) else none
  | _ => none

theorem grouped_cut_structural_extends (roots cut : Nat) (a : InputAtom (Fin n)) (value : Bool)
    (known : groupedCutKnownValue roots cut a = some value) :
    groupedCutStructuralKnownValue roots cut a = some value := by
  cases a with
  | pos j i => exact known
  | _ => contradiction

theorem grouped_cut_structural_known_valid (G : Network (Fin n)) (roots cut : Nat) (proper : roots < n)
    (order : ∀ j i, G.positive j i → j.val < i.val)
    (root : ∀ i, (∀ u, ¬ G.positive u i) ↔ i.val < roots)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (cutMatches : ∀ j : Fin n, j.val < roots → (G.positive j ⟨roots,proper⟩ ↔ cut ≤ j.val)) :
    ∀ a value, groupedCutStructuralKnownValue roots cut a = some value → assignmentOfNetwork G a = value := by
  classical
  intro a value known
  cases a with
  | pos j i => exact grouped_cut_known_valid G roots cut proper cutMatches (.pos j i) value known
  | neg j i =>
    simp only [groupedCutStructuralKnownValue] at known
    split at known
    · rename_i selected
      cases known
      have same : i = (⟨roots,proper⟩ : Fin n) := Fin.ext selected.2.1
      subst i
      apply Bool.eq_false_iff.mpr
      intro present
      exact disjoint j _ ((cutMatches j selected.1).mpr selected.2.2) (by simpa [assignmentOfNetwork] using present)
    · contradiction
  | ancestor j i =>
    simp only [groupedCutStructuralKnownValue] at known
    split at known
    · rename_i selected
      cases known
      have same : i = (⟨roots,proper⟩ : Fin n) := Fin.ext selected.2
      subst i
      apply Bool.eq_iff_iff.mpr
      simpa [assignmentOfNetwork,first_target_reach_iff G roots proper order root j selected.1] using cutMatches j selected.1
    · contradiction
  | _ => contradiction

def groupedCutLiterals (n roots cut : Nat) : List (Expr (InputAtom (Fin n))) :=
  ((List.finRange n).filter fun i => i.val = roots).flatMap fun i =>
    ((List.finRange n).filter fun j => j.val < roots).map fun j => splitLiteral (positiveAtom j i) (decide (cut ≤ j.val))

def groupedRootCutAssertions (n roots maxCycle fuel faces cut : Nat) : List (Expr (InputAtom (Fin n))) :=
  ((groupedRootAssertions n roots maxCycle fuel faces).map (Expr.simplifyWith (groupedCutKnownValue roots cut))).filter
    (fun e => match e with | .constant true => false | _ => true) ++ groupedCutLiterals n roots cut

def groupedRootCutFormula (n roots maxCycle fuel faces cut : Nat) : Std.Sat.CNF Nat :=
  numberFormula (compileNaryAssertions (groupedRootCutAssertions n roots maxCycle fuel faces cut))

def groupedRootStructuralCutAssertions (n roots maxCycle fuel faces cut : Nat) : List (Expr (InputAtom (Fin n))) :=
  ((groupedRootAssertions n roots maxCycle fuel faces).map (Expr.simplifyWith (groupedCutStructuralKnownValue roots cut))).filter
    (fun e => match e with | .constant true => false | _ => true) ++ groupedCutLiterals n roots cut

def groupedRootStructuralCutFormula (n roots maxCycle fuel faces cut : Nat) : Std.Sat.CNF Nat :=
  numberFormula (compileNaryAssertions (groupedRootStructuralCutAssertions n roots maxCycle fuel faces cut))

def groupedRootStructuralCutMaskAssertions (n roots maxCycle fuel faces cut mask : Nat) : List (Expr (InputAtom (Fin n))) :=
  groupedRootStructuralCutAssertions n roots maxCycle fuel faces cut ++ rootSplitAssertions n roots mask

def groupedRootStructuralCutMaskFormula (n roots maxCycle fuel faces cut mask : Nat) : Std.Sat.CNF Nat :=
  numberFormula (compileNaryAssertions (groupedRootStructuralCutMaskAssertions n roots maxCycle fuel faces cut mask))

/-- Split the second positive-input target by its positive indegree and
whether it receives the first target as a positive predecessor. -/
def secondTargetInputs (n roots : Nat) : List (Expr (InputAtom (Fin n))) :=
  ((List.finRange n).filter fun i => i.val = roots+1).flatMap fun i =>
    ((List.finRange n).filter fun j => j.val < i.val).map fun j => positiveAtom j i

def firstToSecondTarget (n roots : Nat) : Expr (InputAtom (Fin n)) :=
  Expr.any (((List.finRange n).filter fun i => i.val = roots+1).flatMap fun i =>
    ((List.finRange n).filter fun j => j.val = roots).map fun j => positiveAtom j i)

def groupedSecondTargetAssertions (n roots mask : Nat) : List (Expr (InputAtom (Fin n))) :=
  [splitLiteral (atLeastExpr (secondTargetInputs n roots) 2) (mask % 2 == 1),
    splitLiteral (firstToSecondTarget n roots) (mask / 2 == 1)]

theorem grouped_second_target_covers (n roots : Nat) (assignment : InputAtom (Fin n) → Bool) :
    ∃ mask, mask < 4 ∧ ∀ e ∈ groupedSecondTargetAssertions n roots mask, e.evaluate assignment = true := by
  cases first : (atLeastExpr (secondTargetInputs n roots) 2).evaluate assignment <;>
    cases second : (firstToSecondTarget n roots).evaluate assignment
  · refine ⟨0,by decide,?_⟩
    intro e member
    simp only [groupedSecondTargetAssertions,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> apply split_literal_valid <;> simp [first,second]
  · refine ⟨2,by decide,?_⟩
    intro e member
    simp only [groupedSecondTargetAssertions,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> apply split_literal_valid <;> simp [first,second]
  · refine ⟨1,by decide,?_⟩
    intro e member
    simp only [groupedSecondTargetAssertions,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> apply split_literal_valid <;> simp [first,second]
  · refine ⟨3,by decide,?_⟩
    intro e member
    simp only [groupedSecondTargetAssertions,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> apply split_literal_valid <;> simp [first,second]

def groupedRootSecondMaskAssertions (n roots maxCycle fuel faces cut mask second : Nat) : List (Expr (InputAtom (Fin n))) :=
  groupedRootStructuralCutMaskAssertions n roots maxCycle fuel faces cut mask ++ groupedSecondTargetAssertions n roots second

def groupedRootSecondMaskFormula (n roots maxCycle fuel faces cut mask second : Nat) : Std.Sat.CNF Nat :=
  numberFormula (compileNaryAssertions (groupedRootSecondMaskAssertions n roots maxCycle fuel faces cut mask second))

/-- The last root is the unique parent of the first target in a degree-one
cutoff. Distinguish whether it also supplies the second target. -/
def lastRootToSecondTarget (n roots : Nat) : Expr (InputAtom (Fin n)) :=
  if h : 0 < roots ∧ roots+1 < n then
    positiveAtom ⟨roots-1,by omega⟩ ⟨roots+1,h.2⟩
  else .constant false

def groupedRootSecondPairAssertions (n roots maxCycle fuel faces cut mask second : Nat) (shared : Bool) : List (Expr (InputAtom (Fin n))) :=
  groupedRootSecondMaskAssertions n roots maxCycle fuel faces cut mask second ++
    [splitLiteral (lastRootToSecondTarget n roots) shared]

def groupedRootSecondPairFormula (n roots maxCycle fuel faces cut mask second : Nat) (shared : Bool) : Std.Sat.CNF Nat :=
  numberFormula (compileNaryAssertions (groupedRootSecondPairAssertions n roots maxCycle fuel faces cut mask second shared))

/-- For second-target mask zero, at most one positive input is present.
A sentinel at the target index denotes an empty positive input set. -/
def secondSourceKnownValue (roots source : Nat) : InputAtom (Fin n) → Option Bool
  | .pos j i => if j.val < roots+1 ∧ i.val = roots+1 then some (decide (j.val = source)) else none
  | _ => none

theorem second_source_covers (n roots : Nat) (proper : roots+1 < n) (assignment : InputAtom (Fin n) → Bool)
    (satisfied : ∀ e ∈ groupedSecondTargetAssertions n roots 0, e.evaluate assignment = true) :
    ∃ source, source ≤ roots+1 ∧ ∀ a value, secondSourceKnownValue roots source a = some value → assignment a = value := by
  let target : Fin n := ⟨roots+1,proper⟩
  let active := (secondTargetInputs n roots).filter (Expr.evaluate assignment)
  have notTwo : (atLeastExpr (secondTargetInputs n roots) 2).evaluate assignment = false := by
    have holds := satisfied (splitLiteral (atLeastExpr (secondTargetInputs n roots) 2) false) (by simp [groupedSecondTargetAssertions])
    simpa [splitLiteral,Expr.evaluate] using holds
  have bound : active.length ≤ 1 := by
    by_cases enough : 2 ≤ active.length
    · have yes := (at_least_expr_iff assignment (secondTargetInputs n roots) 2).mpr enough
      rw [notTwo] at yes
      contradiction
    · omega
  have active_member (j : Fin n) (before : j.val < roots+1)
      (present : (positiveAtom j target).evaluate assignment = true) : positiveAtom j target ∈ active := by
    apply List.mem_filter.mpr
    refine ⟨?_,present⟩
    apply List.mem_flatMap.mpr
    refine ⟨target,List.mem_filter.mpr ⟨List.mem_finRange _,by simp [target]⟩,?_⟩
    apply List.mem_map.mpr
    exact ⟨j,List.mem_filter.mpr ⟨List.mem_finRange _,by simpa [target] using before⟩,rfl⟩
  have unique (j k : Fin n) (jBefore : j.val < roots+1) (kBefore : k.val < roots+1)
      (jTrue : (positiveAtom j target).evaluate assignment = true)
      (kTrue : (positiveAtom k target).evaluate assignment = true) : j = k := by
    have jMem := active_member j jBefore jTrue
    have kMem := active_member k kBefore kTrue
    have equal : positiveAtom j target = positiveAtom k target := by
      cases shape : active with
      | nil => simp [shape] at jMem
      | cons a tail =>
        have empty : tail = [] := by
          apply List.length_eq_zero_iff.mp
          rw [shape] at bound
          simp only [List.length_cons] at bound
          omega
        subst tail
        simp [shape] at jMem kMem
        exact jMem.trans kMem.symm
    simpa [positiveAtom] using equal
  have choice : ∃ source, source ≤ roots+1 ∧ ∀ j : Fin n, j.val < roots+1 →
      (positiveAtom j target).evaluate assignment = decide (j.val = source) := by
    by_cases found : ∃ j : Fin n, j.val < roots+1 ∧ (positiveAtom j target).evaluate assignment = true
    · obtain ⟨j,before,present⟩ := found
      refine ⟨j.val,by omega,?_⟩
      intro k kBefore
      by_cases same : k.val = j.val
      · have eq : k = j := Fin.ext same
        subst k
        simp [present]
      · simp only [same,decide_false]
        apply Bool.eq_false_iff.mpr
        intro activeK
        exact same (congrArg Fin.val (unique k j kBefore before activeK present))
    · refine ⟨roots+1,Nat.le_refl _,?_⟩
      intro j before
      simp only [Nat.ne_of_lt before,decide_false]
      apply Bool.eq_false_iff.mpr
      intro present
      exact found ⟨j,before,present⟩
  obtain ⟨source,sourceBound,agrees⟩ := choice
  refine ⟨source,sourceBound,?_⟩
  intro a value known
  cases a with
  | pos j i =>
    simp only [secondSourceKnownValue] at known
    split at known
    · rename_i selected
      cases known
      have same : i = target := Fin.ext selected.2
      subst i
      exact agrees j selected.1
    · contradiction
  | _ => contradiction

def groupedRootSecondSourceAssertions (n roots maxCycle fuel faces cut mask source : Nat) : List (Expr (InputAtom (Fin n))) :=
  ((groupedRootSecondMaskAssertions n roots maxCycle fuel faces cut mask 0).map (Expr.simplifyWith (secondSourceKnownValue roots source))).filter
    (fun e => match e with | .constant true => false | _ => true) ++
    (((List.finRange n).filter fun i => i.val = roots+1).flatMap fun i =>
      ((List.finRange n).filter fun j => j.val < roots+1).map fun j => splitLiteral (positiveAtom j i) (decide (j.val = source)))

def groupedRootSecondSourceFormula (n roots maxCycle fuel faces cut mask source : Nat) : Std.Sat.CNF Nat :=
  numberFormula (compileNaryAssertions (groupedRootSecondSourceAssertions n roots maxCycle fuel faces cut mask source))

theorem grouped_structural_cut_assertions_valid (assignment : InputAtom (Fin n) → Bool)
    (known : ∀ a value, groupedCutStructuralKnownValue roots cut a = some value → assignment a = value)
    (satisfied : ∀ e ∈ groupedRootAssertions n roots maxCycle fuel faces, e.evaluate assignment = true) :
    ∀ e ∈ groupedRootStructuralCutAssertions n roots maxCycle fuel faces cut, e.evaluate assignment = true := by
  intro e member
  rcases List.mem_append.mp member with simplified | literal
  · obtain ⟨original,belongs,rfl⟩ := List.mem_map.mp (List.mem_filter.mp simplified).1
    rw [Expr.simplify_with_eval _ _ known]
    exact satisfied original belongs
  · obtain ⟨i,iMember,rest⟩ := List.mem_flatMap.mp literal
    obtain ⟨j,jMember,rfl⟩ := List.mem_map.mp rest
    have iValue : i.val = roots := of_decide_eq_true (List.mem_filter.mp iMember).2
    have jBefore : j.val < roots := of_decide_eq_true (List.mem_filter.mp jMember).2
    apply split_literal_valid
    exact known (.pos j i) _ (by simp [groupedCutStructuralKnownValue,groupedCutKnownValue,iValue,jBefore])

structure GroupedCutCase (n roots maxCycle fuel faces cut : Nat) : Type where
  sound : ∀ assignment : InputAtom (Fin n) → Bool,
    (∀ a value, groupedCutStructuralKnownValue roots cut a = some value → assignment a = value) →
    (∀ e ∈ groupedRootAssertions n roots maxCycle fuel faces, e.evaluate assignment = true) → False

def GroupedCutCase.ofUnsat
    (unsat : (groupedRootCutFormula n roots maxCycle fuel faces cut).Unsat) :
    GroupedCutCase n roots maxCycle fuel faces cut := by
  refine ⟨?_⟩
  intro assignment structural satisfied
  have known : ∀ a value, groupedCutKnownValue roots cut a = some value → assignment a = value :=
    fun a value h => structural a value (grouped_cut_structural_extends roots cut a value h)
  apply nary_unsat_refutes _ ((numberFormula_unsat_iff _).mp unsat)
  refine ⟨assignment,fun e member => ?_⟩
  rcases List.mem_append.mp member with simplified | literal
  · obtain ⟨original,belongs,rfl⟩ := List.mem_map.mp (List.mem_filter.mp simplified).1
    rw [Expr.simplify_with_eval _ _ known]
    exact satisfied original belongs
  · obtain ⟨i,iMember,rest⟩ := List.mem_flatMap.mp literal
    obtain ⟨j,jMember,rfl⟩ := List.mem_map.mp rest
    have iValue : i.val = roots := of_decide_eq_true (List.mem_filter.mp iMember).2
    have jBefore : j.val < roots := of_decide_eq_true (List.mem_filter.mp jMember).2
    apply split_literal_valid
    exact known (.pos j i) _ (by simp [groupedCutKnownValue,iValue,jBefore])

def GroupedCutCase.ofStructuralUnsat
    (unsat : (groupedRootStructuralCutFormula n roots maxCycle fuel faces cut).Unsat) :
    GroupedCutCase n roots maxCycle fuel faces cut := by
  refine ⟨?_⟩
  intro assignment known satisfied
  exact nary_unsat_refutes _ ((numberFormula_unsat_iff _).mp unsat)
    ⟨assignment,grouped_structural_cut_assertions_valid assignment known satisfied⟩

theorem grouped_root_cut_cases_refute (G : Network (Fin n)) (roots maxCycle fuel faces : Nat)
    (proper : roots < n) (cases : ∀ cut, cut ≤ roots → GroupedCutCase n roots maxCycle fuel faces cut)
    (normalized : ∀ i j s, UnaryRow G i j s → s = false)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x)
    (order : ∀ j i, G.positive j i → j.val < i.val)
    (root : ∀ i, (∀ u, ¬ G.positive u i) ↔ i.val < roots)
    (sorted : RootDegreeSorted G) : False := by
  apply grouped_root_relabel_refutes G roots maxCycle fuel faces (Nat.le_of_lt proper) _ normalized disjoint noCycle noFixed smaller order root sorted
  intro H grouped hOrder hRoot hDisjoint _ satisfied
  obtain ⟨cut,bound,cutMatches⟩ := grouped_first_cut_exists H roots proper grouped
  have known := grouped_cut_structural_known_valid H roots cut proper hOrder hRoot hDisjoint cutMatches
  exact (cases cut bound).sound (assignmentOfNetwork H) known satisfied

theorem grouped_root_cut_refutes (G : Network (Fin n)) (roots maxCycle fuel faces : Nat)
    (proper : roots < n) (unsat : ∀ cut, cut ≤ roots → (groupedRootCutFormula n roots maxCycle fuel faces cut).Unsat)
    (normalized : ∀ i j s, UnaryRow G i j s → s = false)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x)
    (order : ∀ j i, G.positive j i → j.val < i.val)
    (root : ∀ i, (∀ u, ¬ G.positive u i) ↔ i.val < roots)
    (sorted : RootDegreeSorted G) : False :=
  grouped_root_cut_cases_refute G roots maxCycle fuel faces proper
    (fun cut bound => GroupedCutCase.ofUnsat (unsat cut bound)) normalized disjoint noCycle noFixed smaller order root sorted

#print axioms grouped_root_cut_refutes

#print axioms grouped_degree_covers

#print axioms grouped_root_assignment_refutes
#print axioms grouped_root_formula_refutes

#print axioms grouped_root_relabel_exists

end AndNet
