module

public import RankedEncoding
public import AnchorOrderingEncoding

@[expose] public section

namespace AndNet

def rankedAnchoredAssertions (p : AnchorParameters n) (maxCycle fuel faces : Nat) :
    List (Expr (InputAtom (Fin n))) :=
  rankedAssertions n maxCycle fuel faces ++ anchorExpressions p ++
    shorterExpressions p (boundedCycles n maxCycle) ++ anchorOrderAssertions n (p.length+1)

def rankedAnchoredFormula (p : AnchorParameters n) (maxCycle fuel faces : Nat) : Std.Sat.CNF Nat :=
  numberFormula (compileSharedAssertions (rankedAnchoredAssertions p maxCycle fuel faces))

/-- Complete refutations of the ordered, ranked anchor formulas establish the
dimension theorem given an internal anchor and the smaller-dimension results. -/
theorem ranked_anchored_formula_sound (n maxCycle fuel faces : Nat)
    (unsat : ∀ p : AnchorParameters n, (rankedAnchoredFormula p maxCycle fuel faces).Unsat)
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
    obtain ⟨r,preserve,sorted⟩ := anchored_key_order_exists H (anchor.length+1)
      (by have := anchor.lengthUpper; omega)
    let sortedAnchor := anchor.relabelSuffix r preserve
    let K := relabelNetwork H r
    have kDisjoint : ∀ a b, K.positive a b → ¬ K.negative a b := fun a b => hDisjoint _ _
    have kNoCycle := relabel_no_negative_cycle H r hNoCycle
    have kNoFixed : ∀ x, ¬ fixed K x := fun x fixed => hNoFixed _ (relabel_fixed H r x fixed)
    have kNormalized := relabel_normalized_unary H r hNormalized
    have kConditions := finite_minimal_conditions K kDisjoint kNoCycle kNoFixed smaller
    have satisfied : ∀ e ∈ rankedAnchoredAssertions sortedAnchor.parameters maxCycle fuel faces,
        e.evaluate (assignmentOfNetwork K) = true := by
      intro e member
      simp only [rankedAnchoredAssertions,List.mem_append] at member
      rcases member with ((ranked | anchored) | shorter) | ordered
      · exact ranked_assertions_valid K maxCycle fuel faces kConditions kNormalized kDisjoint kNoCycle kNoFixed smaller e ranked
      · exact anchor_expressions_valid H sortedAnchor kDisjoint e anchored
      · exact shorter_expression_valid H sortedAnchor (boundedCycles n maxCycle) (boundedCycles_valid n maxCycle) e shorter
      · exact anchor_order_assertions_valid K (anchor.length+1) sorted e ordered
    exact False.elim (unsat_compilation_refutes _ (shared_unsat_refutes _
      ((numberFormula_unsat_iff _).mp (unsat sortedAnchor.parameters))) ⟨_,satisfied⟩)

#print axioms ranked_anchored_formula_sound

end AndNet
