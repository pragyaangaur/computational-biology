module

public import CycleAnchor
public import MinimalEncoding

@[expose] public section

namespace AndNet

structure AnchorParameters (n : Nat) where
  length : Nat
  distance : Nat
  lengthLower : 2 ≤ length
  lengthUpper : length < n
  distancePositive : 0 < distance
  distanceUpper : distance < length

def AnchorParameters.start (p : AnchorParameters n) : Fin n := ⟨0,by have lower := p.lengthLower; have upper := p.lengthUpper; omega⟩
def AnchorParameters.source (p : AnchorParameters n) : Fin n := ⟨p.length,p.lengthUpper⟩
def AnchorParameters.negativeTarget (p : AnchorParameters n) : Fin n := ⟨p.distance,Nat.lt_trans p.distanceUpper p.lengthUpper⟩
def AnchorParameters.vertices (p : AnchorParameters n) : List (Fin n) := anchorIndices n p.length p.lengthUpper

def LabeledAnchor.parameters {n : Nat} {G : Network (Fin n)} (anchor : LabeledAnchor G) : AnchorParameters n :=
  ⟨anchor.length,anchor.distance,anchor.lengthLower,anchor.lengthUpper,anchor.distancePositive,anchor.distanceUpper⟩

/-- An anchor is a negative directed cycle with no internal conflict and
    an external pair of positive and negative arcs at its specified labels. -/
def anchorExpressions (p : AnchorParameters n) : List (Expr (InputAtom (Fin n))) :=
  [cyclePresentExpression p.vertices p.start, cycleOddExpression p.vertices p.start,
    positiveAtom p.source p.start, negativeAtom p.source p.negativeTarget] ++
    p.vertices.map (fun j => .not (sourceConflictExpression p.vertices p.start j))

theorem anchor_expressions_valid (G : Network (Fin n)) (anchor : LabeledAnchor G)
    (disjoint : ∀ a b, (relabelNetwork G anchor.relabel).positive a b →
      ¬ (relabelNetwork G anchor.relabel).negative a b) :
    ∀ e ∈ anchorExpressions anchor.parameters,
      e.evaluate (assignmentOfNetwork (relabelNetwork G anchor.relabel)) = true := by
  let H := relabelNetwork G anchor.relabel
  let p := anchor.parameters
  change ∀ e ∈ anchorExpressions p, e.evaluate (assignmentOfNetwork H) = true
  have cycle : InternalLocalNegativeCycle H p.start p.vertices := anchor.internalCycle
  obtain ⟨unique, negative, free⟩ := cycle
  intro e member
  simp only [anchorExpressions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at member
  rcases member with (eq | eq | eq | eq) | ⟨j, belongs, eq⟩
  · subst e
    apply (cycle_present_iff (assignmentOfNetwork H) p.vertices p.start).mpr
    rw [assignment_network_inverse]
    exact negative.edges_present
  · subst e
    rw [cycle_odd_value]
    exact marked_walk_parity H disjoint negative
  · subst e
    exact (positive_atom_iff H p.source p.start).mpr anchor.positiveExternal
  · subst e
    exact (negative_atom_iff H p.source p.negativeTarget).mpr anchor.negativeExternal
  · subst e
    have noConflict := free j belongs
    have value : (sourceConflictExpression p.vertices p.start j).evaluate (assignmentOfNetwork H) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have conflict := (source_conflict_iff (assignmentOfNetwork H) p.vertices p.start j).mp h
      rw [assignment_network_inverse] at conflict
      exact noConflict conflict
    simp [Expr.evaluate,value]

/-- Every shorter negative global cycle relative to the shortest anchor must
    have an internal, rather than merely an arbitrary, delocalizing conflict. -/
def shorterExpressions (p : AnchorParameters n) (cycles : List (Fin n × List (Fin n))) : List (Expr (InputAtom (Fin n))) :=
  (cycles.filter (fun cycle => cycle.2.length < p.length)).map fun cycle =>
    cycleExpression cycle.2 cycle.2 cycle.1

theorem shorter_expression_valid (G : Network (Fin n)) (anchor : LabeledAnchor G)
    (cycles : List (Fin n × List (Fin n))) (validCycles : ∀ c ∈ cycles, c.2.Nodup ∧ c.2.headD c.1 = c.1) :
    ∀ e ∈ shorterExpressions anchor.parameters cycles,
      e.evaluate (assignmentOfNetwork (relabelNetwork G anchor.relabel)) = true := by
  let H := relabelNetwork G anchor.relabel
  let p := anchor.parameters
  change ∀ e ∈ shorterExpressions p cycles, e.evaluate (assignmentOfNetwork H) = true
  intro e member
  obtain ⟨c, filtered, eq⟩ := List.mem_map.mp member
  subst e
  obtain ⟨inCycles, shorter⟩ := List.mem_filter.mp filtered
  have less : c.2.length < anchor.length := of_decide_eq_true shorter
  obtain ⟨unique,closed⟩ := validCycles c inCycles
  cases presentValue : (cyclePresentExpression c.2 c.1).evaluate (assignmentOfNetwork H)
  · simp [cycleExpression, Expr.evaluate, presentValue]
  · cases oddValue : (cycleOddExpression c.2 c.1).evaluate (assignmentOfNetwork H)
    · simp [cycleExpression, Expr.evaluate, presentValue, oddValue]
    · have present := (cycle_present_iff (assignmentOfNetwork H) c.2 c.1).mp presentValue
      have walk := marked_walk_of_present (assignmentOfNetwork H) c.2 c.1 present
      rw [assignment_network_inverse, closed, ← cycle_odd_value (assignmentOfNetwork H) c.2 c.1, oddValue] at walk
      obtain ⟨j, inCycle, conflict⟩ := anchor.shorterConflict c.1 c.2 less unique walk
      have value : (sourceConflictExpression c.2 c.1 j).evaluate (assignmentOfNetwork H) = true := by
        apply (source_conflict_iff (assignmentOfNetwork H) c.2 c.1 j).mpr
        rwa [assignment_network_inverse]
      simp [cycleExpression, Expr.evaluate, presentValue, oddValue, Expr.any_evaluate, List.any_eq_true]
      exact ⟨j,inCycle,value⟩

/-- All conditions of the Lean-native anchored formula before dense numbering. -/
def anchoredExpressions (p : AnchorParameters n) (states : List (Fin n → Bool))
    (cycles : List (Fin n × List (Fin n))) (fuel : Nat) : List (Expr (InputAtom (Fin n))) :=
  minimalAssertions (List.finRange n) states cycles fuel ++ anchorExpressions p ++ shorterExpressions p cycles

def anchoredFormula (p : AnchorParameters n) (states : List (Fin n → Bool))
    (cycles : List (Fin n × List (Fin n))) (fuel : Nat) : Std.Sat.CNF (Expr (InputAtom (Fin n))) :=
  compileAssertions (anchoredExpressions p states cycles fuel)

/-- The external mathematical premise needed for the anchored case method.
    In the original literature, this is Richard and Ruet's kernel theorem. -/
def InternalAnchorPrinciple (n : Nat) : Prop :=
  ∀ G : Network (Fin n), (∀ a b, G.positive a b → ¬ G.negative a b) →
    NoDerivativeNegativeCycle G → (∀ x, ¬ fixed G x) →
    (∀ i j s, UnaryRow G i j s → s = false) → ∃ u vertices, InternalLocalNegativeCycle G u vertices

/-- An anchored formula refutation for every parameter proves the fixed-point
    theorem at that dimension, conditional on the internal anchor principle
    and the lower-dimensional theorem. -/
theorem anchored_formula_sound_with_extra (n : Nat) (states : List (Fin n → Bool))
    (cycles : List (Fin n × List (Fin n))) (fuel : Nat)
    (validCycles : ∀ c ∈ cycles, c.2.Nodup ∧ c.2.headD c.1 = c.1)
    (small : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x)
    (anchorPrinciple : InternalAnchorPrinciple n)
    (extra : List (Expr (InputAtom (Fin n))))
    (validExtra : ∀ H : Network (Fin n), NoDerivativeNegativeCycle H →
      ∀ e ∈ extra, e.evaluate (assignmentOfNetwork H) = true)
    (unsat : ∀ p : AnchorParameters n, (compileAssertions (anchoredExpressions p states cycles fuel ++ extra)).Unsat)
    (G : Network (Fin n)) (noCycle : NoDerivativeNegativeCycle G) : ∃ x, fixed G x := by
  classical
  apply finite_fixed_of_disjoint n small _ G noCycle
  intro original disjoint origNoCycle
  by_cases h : ∃ x, fixed original x
  · exact h
  · have origNoFixed : ∀ x, ¬ fixed original x := fun x fixed => h ⟨x,fixed⟩
    have conditions := finite_minimal_conditions original disjoint origNoCycle origNoFixed small
    obtain ⟨normal, normalDisjoint, normalNoCycle, normalNoFixed, normalized⟩ :=
      normalized_minimum_counterexample original conditions disjoint origNoCycle origNoFixed
    have normalConditions := finite_minimal_conditions normal normalDisjoint normalNoCycle normalNoFixed small
    obtain ⟨anchor⟩ := labeled_anchor_exists normal normalDisjoint normalNoCycle normalConditions.noPositiveLoop
      normalConditions.noNegativeLoop (anchorPrinciple normal normalDisjoint normalNoCycle normalNoFixed normalized)
    let H := relabelNetwork normal anchor.relabel
    have hDisjoint : ∀ a b, H.positive a b → ¬ H.negative a b := fun a b => normalDisjoint _ _
    have hNoCycle := relabel_no_negative_cycle normal anchor.relabel normalNoCycle
    have hNoFixed : ∀ x, ¬ fixed H x := fun x fixed => normalNoFixed _ (relabel_fixed normal anchor.relabel x fixed)
    have hConditions := finite_minimal_conditions H hDisjoint hNoCycle hNoFixed small
    have hNormalized : ∀ i j s, UnaryRow H i j s → s = false := by
      intro i j s row
      have mapped : UnaryRow normal (anchor.relabel.forward i) (anchor.relabel.forward j) s := by
        constructor <;> intro a
        · have eq := row.1 (anchor.relabel.backward a)
          have mappedEq : anchor.relabel.backward a = j ↔ a = anchor.relabel.forward j := by
            constructor
            · intro eq
              exact (anchor.relabel.rightInverse a).symm.trans (congrArg anchor.relabel.forward eq)
            · intro eq
              rw [eq,anchor.relabel.leftInverse]
          simpa [relabelNetwork, H, anchor.relabel.rightInverse, mappedEq] using eq
        · have eq := row.2 (anchor.relabel.backward a)
          have mappedEq : anchor.relabel.backward a = j ↔ a = anchor.relabel.forward j := by
            constructor
            · intro eq
              exact (anchor.relabel.rightInverse a).symm.trans (congrArg anchor.relabel.forward eq)
            · intro eq
              rw [eq,anchor.relabel.leftInverse]
          simpa [relabelNetwork, H, anchor.relabel.rightInverse, mappedEq] using eq
      exact normalized _ _ _ mapped
    have satisfied : ∀ e ∈ anchoredExpressions anchor.parameters states cycles fuel,
        e.evaluate (assignmentOfNetwork H) = true := by
      intro e member
      simp only [anchoredExpressions,List.mem_append] at member
      rcases member with (minimal | anchored) | shorter
      · exact minimal_assertions_valid H states cycles fuel validCycles hConditions hNormalized hDisjoint hNoCycle hNoFixed small e minimal
      · exact anchor_expressions_valid normal anchor hDisjoint e anchored
      · exact shorter_expression_valid normal anchor cycles validCycles e shorter
    have allSatisfied : ∀ e ∈ anchoredExpressions anchor.parameters states cycles fuel ++ extra,
        e.evaluate (assignmentOfNetwork H) = true := by
      intro e member
      rcases List.mem_append.mp member with basic | additional
      · exact satisfied e basic
      · exact validExtra H hNoCycle e additional
    exact False.elim (unsat_compilation_refutes _ (unsat anchor.parameters) ⟨_,allSatisfied⟩)


theorem anchored_formula_sound (n : Nat) (states : List (Fin n → Bool))
    (cycles : List (Fin n × List (Fin n))) (fuel : Nat)
    (validCycles : ∀ c ∈ cycles, c.2.Nodup ∧ c.2.headD c.1 = c.1)
    (small : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x)
    (anchorPrinciple : InternalAnchorPrinciple n)
    (unsat : ∀ p : AnchorParameters n, (anchoredFormula p states cycles fuel).Unsat)
    (G : Network (Fin n)) (noCycle : NoDerivativeNegativeCycle G) : ∃ x, fixed G x := by
  apply anchored_formula_sound_with_extra n states cycles fuel validCycles small anchorPrinciple []
    (fun _ _ _ member => False.elim (List.not_mem_nil member)) _ G noCycle
  intro p
  simpa [anchoredFormula] using unsat p

#print axioms anchor_expressions_valid
#print axioms anchored_formula_sound

end AndNet
