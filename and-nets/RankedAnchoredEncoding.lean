module

public import RankedEncoding
public import AnchorOrderingEncoding
public import TriangleSelection
public import ExprSimplification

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

def anchorKnownValue (p : AnchorParameters n) : InputAtom (Fin n) → Option Bool
  | .pos j i =>
    if j = p.source ∧ i = p.start then some true
    else if j = i ∨ (j = p.source ∧ i = p.negativeTarget) ∨
      (p.length = 3 ∧ (j,i) ∈ walkEdges p.vertices p.start) then some false else none
  | .neg j i =>
    if (j = p.source ∧ i = p.negativeTarget) ∨
      (p.length = 3 ∧ (j,i) ∈ walkEdges p.vertices p.start) then some true
    else if j = i ∨ (j = p.source ∧ i = p.start) then some false else none
  | .ancestor j i => if j = i then some true else none
  | _ => none

theorem anchor_known_value_valid (G : Network (Fin n)) (anchor : LabeledAnchor G)
    (conditions : FiniteMinimalConditions (relabelNetwork G anchor.relabel))
    (disjoint : ∀ a b, (relabelNetwork G anchor.relabel).positive a b →
      ¬ (relabelNetwork G anchor.relabel).negative a b)
    (noCycle : NoDerivativeNegativeCycle (relabelNetwork G anchor.relabel))
    (noFixed : ∀ x, ¬ fixed (relabelNetwork G anchor.relabel) x) :
    ∀ a value, anchorKnownValue anchor.parameters a = some value →
      assignmentOfNetwork (relabelNetwork G anchor.relabel) a = value := by
  classical
  let H := relabelNetwork G anchor.relabel
  let p := anchor.parameters
  have triangle : ∀ j i, p.length = 3 → (j,i) ∈ walkEdges p.vertices p.start → H.negative j i := by
    intro j i length edge
    apply (negative_atom_iff H j i).mp
    apply triangle_sign_assertions_valid G anchor conditions disjoint noCycle noFixed
    change negativeAtom j i ∈ triangleSignAssertions p
    simp only [triangleSignAssertions,length,ite_true]
    exact List.mem_map.mpr ⟨(j,i),edge,rfl⟩
  intro a value known
  change anchorKnownValue p a = some value at known
  change assignmentOfNetwork H a = value
  cases a with
  | pos j i =>
    simp only [anchorKnownValue] at known
    split at known
    · rename_i external
      cases known
      obtain ⟨rfl,rfl⟩ := external
      exact (positive_atom_iff H p.source p.start).mpr anchor.positiveExternal
    · split at known
      · rename_i absent
        cases known
        apply Bool.eq_false_iff.mpr
        intro present
        have positive : H.positive j i := (positive_atom_iff H j i).mp present
        rcases absent with loop | external | cycle
        · subst j
          exact conditions.noPositiveLoop i positive
        · obtain ⟨rfl,rfl⟩ := external
          exact disjoint _ _ positive anchor.negativeExternal
        · exact disjoint _ _ positive (triangle j i cycle.1 cycle.2)
      · contradiction
  | neg j i =>
    simp only [anchorKnownValue] at known
    split at known
    · rename_i present
      cases known
      apply (negative_atom_iff H j i).mpr
      rcases present with external | cycle
      · obtain ⟨rfl,rfl⟩ := external
        exact anchor.negativeExternal
      · exact triangle j i cycle.1 cycle.2
    · split at known
      · rename_i absent
        cases known
        apply Bool.eq_false_iff.mpr
        intro present
        have negative : H.negative j i := (negative_atom_iff H j i).mp present
        rcases absent with loop | external
        · subst j
          exact conditions.noNegativeLoop i negative
        · obtain ⟨rfl,rfl⟩ := external
          exact disjoint _ _ anchor.positiveExternal negative
      · contradiction
  | ancestor j i =>
    simp only [anchorKnownValue] at known
    split at known
    · rename_i equal
      cases known
      subst j
      exact (ancestor_atom_iff H i i).mpr (Reach.refl i)
    · contradiction
  | zeroAlternateReach _ _ | unionReach _ _ _ _ | unionRank _ _ _ _ | unionColor _ _ _ | activationRank _ _ _ _ | activationColor _ _ _ | face _ _ | faceRank _ _ _ _ | faceColor _ _ _ | threshold _ _ _ _ => contradiction

def anchorFixedLiterals (p : AnchorParameters n) : List (Expr (InputAtom (Fin n))) :=
  ((List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j =>
    [InputAtom.pos j i,InputAtom.neg j i]).filterMap fun a =>
      match anchorKnownValue p a with
      | some true => some (.atom a)
      | some false => some (.not (.atom a))
      | none => none

theorem anchor_fixed_literals_valid (G : Network (Fin n)) (p : AnchorParameters n)
    (known : ∀ a value, anchorKnownValue p a = some value → assignmentOfNetwork G a = value) :
    ∀ e ∈ anchorFixedLiterals p, e.evaluate (assignmentOfNetwork G) = true := by
  intro e member
  obtain ⟨a,_,found⟩ := List.mem_filterMap.mp member
  split at found
  · rename_i eq
    cases found
    exact known a true eq
  · rename_i eq
    cases found
    simp [Expr.evaluate,known a false eq]
  · contradiction

def compactAnchoredAssertions (p : AnchorParameters n) (maxCycle fuel faces : Nat) :
    List (Expr (InputAtom (Fin n))) :=
  ((orderedAnchoredAssertions p maxCycle fuel faces).map
    (Expr.simplifyWith (anchorKnownValue p))).filter
    (fun e => match e with | .constant true => false | _ => true) ++ anchorFixedLiterals p

def compactAnchoredFormula (p : AnchorParameters n) (maxCycle fuel faces : Nat) : Std.Sat.CNF Nat :=
  numberFormula (compileSharedAssertions (compactAnchoredAssertions p maxCycle fuel faces))

def canonicalAnchoredAssertions (stronger : Bool) (p : AnchorParameters n) (maxCycle fuel faces : Nat) :=
  if stronger then orderedAnchoredAssertions p maxCycle fuel faces else rankedAnchoredAssertions p maxCycle fuel faces

def canonicalAnchoredFormula (stronger : Bool) (p : AnchorParameters n) (maxCycle fuel faces : Nat) : Std.Sat.CNF Nat :=
  numberFormula (compileSharedAssertions (canonicalAnchoredAssertions stronger p maxCycle fuel faces))

/-- Complete refutations of the ordered, ranked anchor formulas establish the
dimension theorem given an internal anchor and the smaller-dimension results. -/
theorem anchored_variant_formula_sound (stronger compact : Bool) (n maxCycle fuel faces : Nat)
    (unsat : ∀ p : AnchorParameters n, (if compact then compactAnchoredFormula p maxCycle fuel faces
      else canonicalAnchoredFormula stronger p maxCycle fuel faces).Unsat)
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
    have orderedSatisfied : ∀ e ∈ orderedAnchoredAssertions sortedAnchor.parameters maxCycle fuel faces,
        e.evaluate (assignmentOfNetwork K) = true := by
      intro e member
      simp only [orderedAnchoredAssertions,List.mem_append] at member
      rcases member with ((base | degree) | triangle) | minimumDegree
      · exact satisfied e base
      · exact anchor_degree_order_assertions_valid K (choice.length+1) sorted e degree
      · exact triangle_sign_assertions_valid J sortedAnchor kConditions kDisjoint kNoCycle kNoFixed e triangle
      · exact triangle_min_degree_assertions_valid K sortedAnchor.parameters kMinimum e minimumDegree
    cases compact
    · have allSatisfied : ∀ e ∈ canonicalAnchoredAssertions stronger sortedAnchor.parameters maxCycle fuel faces,
          e.evaluate (assignmentOfNetwork K) = true := by
        cases stronger
        · exact satisfied
        · exact orderedSatisfied
      exact False.elim (unsat_compilation_refutes _ (shared_unsat_refutes _
        ((numberFormula_unsat_iff _).mp (unsat sortedAnchor.parameters))) ⟨_,allSatisfied⟩)
    · have known : ∀ a value, anchorKnownValue sortedAnchor.parameters a = some value →
          assignmentOfNetwork K a = value :=
        anchor_known_value_valid J sortedAnchor kConditions kDisjoint kNoCycle kNoFixed
      have allSatisfied : ∀ e ∈ compactAnchoredAssertions sortedAnchor.parameters maxCycle fuel faces,
          e.evaluate (assignmentOfNetwork K) = true := by
        intro e member
        rcases List.mem_append.mp member with simplified | pin
        · obtain ⟨original,belongs,rfl⟩ := List.mem_map.mp (List.mem_filter.mp simplified).1
          rw [Expr.simplify_with_eval _ _ known]
          exact orderedSatisfied original belongs
        · exact anchor_fixed_literals_valid K _ known e pin
      exact False.elim (unsat_compilation_refutes _ (shared_unsat_refutes _
        ((numberFormula_unsat_iff _).mp (unsat sortedAnchor.parameters))) ⟨_,allSatisfied⟩)

theorem canonical_anchored_formula_sound (stronger : Bool) (n maxCycle fuel faces : Nat)
    (unsat : ∀ p : AnchorParameters n, (canonicalAnchoredFormula stronger p maxCycle fuel faces).Unsat)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x)
    (anchorPrinciple : InternalAnchorPrinciple n) (G : Network (Fin n))
    (noCycle : NoDerivativeNegativeCycle G) : ∃ x, fixed G x :=
  anchored_variant_formula_sound stronger false n maxCycle fuel faces unsat smaller anchorPrinciple G noCycle

theorem compact_anchored_formula_sound (n maxCycle fuel faces : Nat)
    (unsat : ∀ p : AnchorParameters n, (compactAnchoredFormula p maxCycle fuel faces).Unsat)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x)
    (anchorPrinciple : InternalAnchorPrinciple n) (G : Network (Fin n))
    (noCycle : NoDerivativeNegativeCycle G) : ∃ x, fixed G x :=
  anchored_variant_formula_sound true true n maxCycle fuel faces unsat smaller anchorPrinciple G noCycle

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

#print axioms compact_anchored_formula_sound
#print axioms ranked_anchored_formula_sound
#print axioms ordered_anchored_formula_sound

end AndNet
