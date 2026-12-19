module

public import RankedEncoding
public import AnchorOrderingEncoding
public import TriangleSelection

@[expose] public section

namespace AndNet

def rankedAnchoredAssertions (p : AnchorParameters n) (maxCycle fuel faces : Nat) :
    List (Expr (InputAtom (Fin n))) :=
  rankedAssertions n maxCycle fuel faces ++ anchorExpressions p ++
    shorterExpressions p (boundedCycles n maxCycle) ++ anchorOrderAssertions n (p.length+1)

def rankedAnchoredFormula (p : AnchorParameters n) (maxCycle fuel faces : Nat) : Std.Sat.CNF Nat :=
  numberFormula (compileSharedAssertions (rankedAnchoredAssertions p maxCycle fuel faces))

def orderedAnchoredAssertions (p : AnchorParameters n) (maxCycle fuel faces : Nat) :
    List (Expr (InputAtom (Fin n))) :=
  rankedAnchoredAssertions p maxCycle fuel faces ++ anchorDegreeOrderAssertions n (p.length+1) ++
    triangleSignAssertions p ++ triangleMinDegreeAssertions p

def orderedAnchoredFormula (p : AnchorParameters n) (maxCycle fuel faces : Nat) : Std.Sat.CNF Nat :=
  numberFormula (compileSharedAssertions (orderedAnchoredAssertions p maxCycle fuel faces))

def canonicalAnchoredAssertions (stronger : Bool) (p : AnchorParameters n) (maxCycle fuel faces : Nat) :=
  if stronger then orderedAnchoredAssertions p maxCycle fuel faces else rankedAnchoredAssertions p maxCycle fuel faces

def canonicalAnchoredFormula (stronger : Bool) (p : AnchorParameters n) (maxCycle fuel faces : Nat) : Std.Sat.CNF Nat :=
  numberFormula (compileSharedAssertions (canonicalAnchoredAssertions stronger p maxCycle fuel faces))

/-- Complete refutations of the ordered, ranked anchor formulas establish the
dimension theorem given an internal anchor and the smaller-dimension results. -/
theorem canonical_anchored_formula_sound (stronger : Bool) (n maxCycle fuel faces : Nat)
    (unsat : ∀ p : AnchorParameters n, (canonicalAnchoredFormula stronger p maxCycle fuel faces).Unsat)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x)
    (anchorPrinciple : InternalAnchorPrinciple n) (G : Network (Fin n))
    (noCycle : NoDerivativeNegativeCycle G) : ∃ x, fixed G x := by
  classical
  apply finite_fixed_of_disjoint n smaller _ G noCycle
  intro original disjoint originalNoCycle
  by_cases found : ∃ x, fixed original x
  · exact found
  · have noFixed : ∀ x, ¬ fixed original x := fun x h => found ⟨x,h⟩
    have conditions := finite_minimal_conditions original disjoint originalNoCycle noFixed smaller
    obtain ⟨normal,normalDisjoint,normalNoCycle,normalNoFixed,normalized⟩ :=
      normalized_minimum_counterexample original conditions disjoint originalNoCycle noFixed
    have normalConditions := finite_minimal_conditions normal normalDisjoint normalNoCycle normalNoFixed smaller
    obtain ⟨anchor⟩ := labeled_anchor_exists normal normalDisjoint normalNoCycle normalConditions.noPositiveLoop
      normalConditions.noNegativeLoop (anchorPrinciple normal normalDisjoint normalNoCycle normalNoFixed normalized)
    let H := relabelNetwork normal anchor.relabel
    have hDisjoint : ∀ a b, H.positive a b → ¬ H.negative a b := fun a b => normalDisjoint _ _
    have hNoCycle := relabel_no_negative_cycle normal anchor.relabel normalNoCycle
    have hNoFixed : ∀ x, ¬ fixed H x := fun x fixed => normalNoFixed _ (relabel_fixed normal anchor.relabel x fixed)
    have hNormalized := relabel_normalized_unary normal anchor.relabel normalized
    have hConditions := finite_minimal_conditions H hDisjoint hNoCycle hNoFixed smaller
    obtain ⟨choice,_,_,minimum⟩ := select_minimum_triangle normal anchor hConditions hDisjoint hNoCycle hNoFixed
    let J := relabelNetwork H choice.relabel
    have jDisjoint : ∀ a b, J.positive a b → ¬ J.negative a b := fun a b => hDisjoint _ _
    have jNoCycle := relabel_no_negative_cycle H choice.relabel hNoCycle
    have jNoFixed : ∀ x, ¬ fixed J x := fun x fixed => hNoFixed _ (relabel_fixed H choice.relabel x fixed)
    have jNormalized := relabel_normalized_unary H choice.relabel hNormalized
    obtain ⟨r,preserve,sorted⟩ := anchored_key_order_exists J (choice.length+1)
      (by have := choice.lengthUpper; omega)
    let sortedAnchor := choice.relabelSuffix r preserve
    let K := relabelNetwork J r
    have kDisjoint : ∀ a b, K.positive a b → ¬ K.negative a b := fun a b => jDisjoint _ _
    have kNoCycle := relabel_no_negative_cycle J r jNoCycle
    have kNoFixed : ∀ x, ¬ fixed K x := fun x fixed => jNoFixed _ (relabel_fixed J r x fixed)
    have kNormalized := relabel_normalized_unary J r jNormalized
    have startFixed : r.forward choice.parameters.start = choice.parameters.start :=
      preserve _ (by change 0 < choice.length + 1; omega)
    have kMinimum := triangle_min_degree_relabel J choice.parameters r startFixed minimum
    have kConditions := finite_minimal_conditions K kDisjoint kNoCycle kNoFixed smaller
    have satisfied : ∀ e ∈ rankedAnchoredAssertions sortedAnchor.parameters maxCycle fuel faces,
        e.evaluate (assignmentOfNetwork K) = true := by
      intro e member
      simp only [rankedAnchoredAssertions,List.mem_append] at member
      rcases member with ((ranked | anchored) | shorter) | ordered
      · exact ranked_assertions_valid K maxCycle fuel faces kConditions kNormalized kDisjoint kNoCycle kNoFixed smaller e ranked
      · exact anchor_expressions_valid J sortedAnchor kDisjoint e anchored
      · exact shorter_expression_valid J sortedAnchor (boundedCycles n maxCycle) (boundedCycles_valid n maxCycle) e shorter
      · exact anchor_order_assertions_valid K (choice.length+1) sorted e ordered
    have allSatisfied : ∀ e ∈ canonicalAnchoredAssertions stronger sortedAnchor.parameters maxCycle fuel faces,
        e.evaluate (assignmentOfNetwork K) = true := by
      intro e member
      cases stronger
      · exact satisfied e member
      · simp only [canonicalAnchoredAssertions,orderedAnchoredAssertions,ite_true,List.mem_append] at member
        rcases member with ((base | degree) | triangle) | minimumDegree
        · exact satisfied e base
        · exact anchor_degree_order_assertions_valid K (choice.length+1) sorted e degree
        · exact triangle_sign_assertions_valid J sortedAnchor kConditions kDisjoint kNoCycle kNoFixed e triangle
        · exact triangle_min_degree_assertions_valid K sortedAnchor.parameters kMinimum e minimumDegree
    exact False.elim (unsat_compilation_refutes _ (shared_unsat_refutes _
      ((numberFormula_unsat_iff _).mp (unsat sortedAnchor.parameters))) ⟨_,allSatisfied⟩)

theorem ranked_anchored_formula_sound (n maxCycle fuel faces : Nat)
    (unsat : ∀ p : AnchorParameters n, (rankedAnchoredFormula p maxCycle fuel faces).Unsat)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x)
    (anchorPrinciple : InternalAnchorPrinciple n) (G : Network (Fin n))
    (noCycle : NoDerivativeNegativeCycle G) : ∃ x, fixed G x :=
  canonical_anchored_formula_sound false n maxCycle fuel faces unsat smaller anchorPrinciple G noCycle

theorem ordered_anchored_formula_sound (n maxCycle fuel faces : Nat)
    (unsat : ∀ p : AnchorParameters n, (orderedAnchoredFormula p maxCycle fuel faces).Unsat)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x)
    (anchorPrinciple : InternalAnchorPrinciple n) (G : Network (Fin n))
    (noCycle : NoDerivativeNegativeCycle G) : ∃ x, fixed G x :=
  canonical_anchored_formula_sound true n maxCycle fuel faces unsat smaller anchorPrinciple G noCycle

#print axioms ranked_anchored_formula_sound
#print axioms ordered_anchored_formula_sound

end AndNet
