module

public import PositiveClosure
public import CycleEncoding
public import LocalRanking
public import CircuitEncoding
public import Std.Sat.CNF.Relabel

@[expose] public section

namespace AndNet

/-- One Boolean variable for each possible signed input of a row. -/
inductive InputAtom (V : Type) where
  | pos (source target : V)
  | neg (source target : V)
  | ancestor (source target : V)
  | face (fixed : List (V × Bool)) (vertex : V)
  | faceRank (fixed : List (V × Bool)) (bound : Nat) (vertex : V) (threshold : Nat)
  | faceColor (fixed : List (V × Bool)) (bound : Nat) (vertex : V)
  | threshold (sources : List V) (target : V) (ancestors : Bool) (count : Nat)
  | activationRank (data : V × Option V) (bound : Nat) (vertex : V) (threshold : Nat)
  | activationColor (data : V × Option V) (bound : Nat) (vertex : V)
  | unionRank (data : List (V × Option V)) (bound : Nat) (vertex : V) (threshold : Nat)
  | unionColor (data : List (V × Option V)) (bound : Nat) (vertex : V)
  | unionReach (data : List (V × Option V)) (source target : V) (parity : Bool)
  | zeroAlternateReach (clamped target : V)
  deriving DecidableEq, Hashable

def networkOfAssignment (assignment : InputAtom V → Bool) : Network V where
  positive j i := assignment (.pos j i) = true
  negative j i := assignment (.neg j i) = true

/-- The fixed coordinates and the free equations of a face witness. -/
def FaceChoice (G : Network V) (fixed : List (V × Bool)) (x : V → Prop) : Prop :=
  (∀ i b, (i,b) ∈ fixed → (x i ↔ b = true)) ∧
  (∀ i, (¬ ∃ b, (i,b) ∈ fixed) → (output G x i ↔ x i))

noncomputable def selectedFace (G : Network V) (fixed : List (V × Bool)) : V → Prop :=
  Classical.epsilon (FaceChoice G fixed)

noncomputable def selectedRanking (G : Network V) (fixed : List (V × Bool)) (bound : Nat) :
    (V → Nat) × (V → Bool) :=
  Classical.epsilon (fun labeling => RankColor
    (positiveLocal G (selectedFace G fixed)) (negativeLocal G (selectedFace G fixed))
    bound labeling.1 labeling.2)

/-- The positive inputs of one row, with an optional predecessor omitted. -/
def activationState (G : Network V) (data : V × Option V) (i : V) : Prop :=
  G.positive i data.1 ∧ data.2 ≠ some i

noncomputable def selectedActivationRanking (G : Network V) (data : V × Option V) (bound : Nat) :
    (V → Nat) × (V → Bool) :=
  Classical.epsilon (fun labeling => RankColor
    (positiveLocal G (activationState G data)) (negativeLocal G (activationState G data))
    bound labeling.1 labeling.2)

/-- Union of the required-positive inputs of several rows. -/
def unionActivationState (G : Network V) (data : List (V × Option V)) (i : V) : Prop :=
  ∃ key ∈ data, activationState G key i

noncomputable def selectedUnionRanking (G : Network V) (data : List (V × Option V)) (bound : Nat) :
    (V → Nat) × (V → Bool) :=
  Classical.epsilon (fun labeling => RankColor
    (positiveLocal G (unionActivationState G data)) (negativeLocal G (unionActivationState G data))
    bound labeling.1 labeling.2)

/-- Preserve the clamped row's positive inputs and optionally activate other
positive sources according to a chosen zero-face fixed point. -/
def optionalActivationState (G : Network V) (v : V) (x optional : V → Prop) (i : V) : Prop :=
  G.positive i v ∨ (optional i ∧ x i)

def alternatingLocalEdge (G : Network V) (x active : V → Prop) (a b : V) : Prop :=
  (positiveLocal G active a b ∧ (x a ↔ x b)) ∨ (negativeLocal G active a b ∧ (x a ↔ ¬ x b))

def optionalAlternatingReach (G : Network V) (v : V) (x optional : V → Prop) (i : V) : Prop :=
  Reach (alternatingLocalEdge G x (optionalActivationState G v x optional)) v i

def omittedPositiveSource (G : Network V) (v j : V) : Prop :=
  (∃ z, G.positive j z) ∧ ¬ G.positive j v

noncomputable def zeroFaceAlternateReach (G : Network V) (v i : V) : Prop :=
  optionalAlternatingReach G v (selectedFace G [(v,false)]) (omittedPositiveSource G v) i

noncomputable def assignmentOfNetwork (G : Network V) : InputAtom V → Bool := by
  classical
  exact fun atom => match atom with
    | .pos j i => decide (G.positive j i)
    | .neg j i => decide (G.negative j i)
    | .ancestor j i => decide (Reach G.positive j i)
    | .face fixed i => decide (selectedFace G fixed i)
    | .faceRank fixed bound i threshold => decide ((selectedRanking G fixed bound).1 i ≤ threshold)
    | .faceColor fixed bound i => (selectedRanking G fixed bound).2 i
    | .threshold sources i ancestors count =>
      decide (count ≤ (sources.filter (fun j => decide (if ancestors then Reach G.positive j i else G.negative j i))).length)
    | .activationRank data bound i threshold => decide ((selectedActivationRanking G data bound).1 i ≤ threshold)
    | .activationColor data bound i => (selectedActivationRanking G data bound).2 i
    | .unionRank data bound i threshold => decide ((selectedUnionRanking G data bound).1 i ≤ threshold)
    | .unionColor data bound i => (selectedUnionRanking G data bound).2 i
    | .unionReach data source target parity => decide (SignedWalk
        (positiveLocal G (unionActivationState G data)) (negativeLocal G (unionActivationState G data))
        source target parity)
    | .zeroAlternateReach v i => decide (zeroFaceAlternateReach G v i)

theorem assignment_network_inverse (G : Network V) : networkOfAssignment (assignmentOfNetwork G) = G := by
  classical
  cases G with
  | mk positive negative =>
    unfold networkOfAssignment assignmentOfNetwork
    congr <;> funext j i <;> simp

/-- The literals inconsistent with a fixed Boolean state are absent exactly
    when the row's conjunction evaluates to true. -/
def rowExpression (vertices : List V) (state : V → Bool) (i : V) : Expr (InputAtom V) :=
  Expr.all (vertices.map fun j => Expr.not (.atom (if state j then .neg j i else .pos j i)))

def propState (state : V → Bool) : V → Prop := fun i => state i = true

theorem row_expression_iff (assignment : InputAtom V → Bool) (vertices : List V)
    (complete : ∀ i, i ∈ vertices) (state : V → Bool) (i : V) :
    (rowExpression vertices state i).evaluate assignment = true ↔
      output (networkOfAssignment assignment) (propState state) i := by
  simp only [rowExpression, Expr.all_evaluate, List.all_map, List.all_eq_true, Function.comp_apply,
    Expr.evaluate, output, networkOfAssignment, propState]
  constructor
  · intro row
    constructor
    · intro j positive
      have value := row j (complete j)
      cases h : state j
      · simp [h, positive] at value
      · rfl
    · intro j negative h
      have value := row j (complete j)
      simp [h, negative] at value
  · rintro ⟨positive, negative⟩ j _
    cases h : state j
    · simp
      apply Bool.eq_false_iff.mpr
      intro present
      have falseState := positive j present
      simp [h] at falseState
    · simp
      apply Bool.eq_false_iff.mpr
      intro present
      exact negative j present h

/-- Each fixed-state exclusion is a disjunction of row mismatches. -/
def stateExpression (vertices : List V) (state : V → Bool) : Expr (InputAtom V) :=
  Expr.any (vertices.map fun i => if state i then Expr.not (rowExpression vertices state i) else rowExpression vertices state i)

theorem state_expression_iff (assignment : InputAtom V → Bool) (vertices : List V)
    (complete : ∀ i, i ∈ vertices) (state : V → Bool) :
    (stateExpression vertices state).evaluate assignment = true ↔
      ¬ fixed (networkOfAssignment assignment) (propState state) := by
  classical
  rw [stateExpression, Expr.any_evaluate, List.any_eq_true]
  constructor
  · rintro ⟨expression, member, evaluated⟩ fixedState
    obtain ⟨i, _, eq⟩ := List.mem_map.mp member
    subst expression
    have row := row_expression_iff assignment vertices complete state i
    cases h : state i
    · simp [h] at evaluated
      have value := (fixedState i).mp (row.mp evaluated)
      simp [propState, h] at value
    · simp [h, Expr.evaluate] at evaluated
      have value := row.mpr ((fixedState i).mpr h)
      simp [value] at evaluated
  · intro noFixed
    by_cases witness : ∃ i, ¬ (output (networkOfAssignment assignment) (propState state) i ↔ propState state i)
    · obtain ⟨i, mismatch⟩ := witness
      refine ⟨if state i then Expr.not (rowExpression vertices state i) else rowExpression vertices state i,
        List.mem_map.mpr ⟨i, complete i, rfl⟩, ?_⟩
      have row := row_expression_iff assignment vertices complete state i
      cases h : state i
      · have value : output (networkOfAssignment assignment) (propState state) i := by
          by_cases out : output (networkOfAssignment assignment) (propState state) i
          · exact out
          · exfalso
            apply mismatch
            simp [propState, h, out]
        simpa [h] using row.mpr value
      · simp [Expr.evaluate]
        by_cases out : (rowExpression vertices state i).evaluate assignment = true
        · exfalso
          apply mismatch
          simp [propState, h, row.mp out]
        · simpa using out
    · exfalso
      apply noFixed
      intro i
      by_cases eq : output (networkOfAssignment assignment) (propState state) i ↔ propState state i
      · exact eq
      · exact False.elim (witness ⟨i, eq⟩)

/-- A signed input cannot be both positive and negative. -/
def disjointExpression (j i : V) : Expr (InputAtom V) :=
  .not (.and (.atom (.pos j i)) (.atom (.neg j i)))

theorem disjoint_expression_iff (assignment : InputAtom V → Bool) (j i : V) :
    (disjointExpression j i).evaluate assignment = true ↔
      (networkOfAssignment assignment).positive j i → ¬ (networkOfAssignment assignment).negative j i := by
  cases p : assignment (.pos j i) <;> cases q : assignment (.neg j i) <;>
    simp [disjointExpression, Expr.evaluate, networkOfAssignment, p, q]

/-- A listed global signed edge must be present. -/
def edgeExpression (edge : V × V) : Expr (InputAtom V) :=
  .or (.atom (.pos edge.1 edge.2)) (.atom (.neg edge.1 edge.2))

def cyclePresentExpression (vertices : List V) (final : V) : Expr (InputAtom V) :=
  Expr.all ((walkEdges vertices final).map edgeExpression)

def pathParity (assignment : InputAtom V → Bool) (vertices : List V) (final : V) : Bool :=
  (walkEdges vertices final).foldr (fun edge parity => assignment (.neg edge.1 edge.2) ^^ parity) false

def cycleOddExpression (vertices : List V) (final : V) : Expr (InputAtom V) :=
  Expr.odd ((walkEdges vertices final).map fun e => .atom (.neg e.1 e.2))

theorem edge_expression_iff (assignment : InputAtom V → Bool) (a b : V) :
    (edgeExpression (a,b)).evaluate assignment = true ↔
      (networkOfAssignment assignment).positive a b ∨ (networkOfAssignment assignment).negative a b := by
  simp [edgeExpression, Expr.evaluate, networkOfAssignment]

theorem cycle_present_iff (assignment : InputAtom V → Bool) (vertices : List V) (final : V) :
    (cyclePresentExpression vertices final).evaluate assignment = true ↔
      ∀ a b, (a,b) ∈ walkEdges vertices final →
        (networkOfAssignment assignment).positive a b ∨ (networkOfAssignment assignment).negative a b := by
  simp only [cyclePresentExpression, Expr.all_evaluate, List.all_map, List.all_eq_true, Function.comp_apply]
  constructor
  · intro h a b member
    exact (edge_expression_iff assignment a b).mp (h (a,b) member)
  · rintro h ⟨a,b⟩ member
    exact (edge_expression_iff assignment a b).mpr (h a b member)

theorem cycle_odd_value (assignment : InputAtom V → Bool) (vertices : List V) (final : V) :
    (cycleOddExpression vertices final).evaluate assignment = pathParity assignment vertices final := by
  simp [cycleOddExpression, Expr.odd_evaluate, List.foldr_map, Expr.evaluate, pathParity]

/-- An actual signed walk exists whenever all consecutive edges are present,
    with sign parity determined by their negative-input variables. -/
theorem marked_walk_of_present (assignment : InputAtom V → Bool) (vertices : List V) (final : V)
    (present : ∀ a b, (a,b) ∈ walkEdges vertices final →
      (networkOfAssignment assignment).positive a b ∨ (networkOfAssignment assignment).negative a b) :
    MarkedWalk (networkOfAssignment assignment).positive (networkOfAssignment assignment).negative
      (vertices.headD final) final vertices (pathParity assignment vertices final) := by
  induction vertices with
  | nil => exact MarkedWalk.nil final
  | cons a rest ih =>
    have first := present a (rest.headD final) (by simp [walkEdges])
    have tail := ih (fun j i member => present j i (List.mem_cons_of_mem _ member))
    change MarkedWalk _ _ a final (a :: rest)
      (assignment (.neg a (rest.headD final)) ^^ pathParity assignment rest final)
    cases sign : assignment (.neg a (rest.headD final))
    · have absent : ¬ (networkOfAssignment assignment).negative a (rest.headD final) := by
        intro negative
        change assignment (.neg a (rest.headD final)) = true at negative
        rw [sign] at negative
        contradiction
      have positive := first.resolve_right absent
      simpa only [sign, Bool.false_xor] using MarkedWalk.pos positive tail
    · have negative : (networkOfAssignment assignment).negative a (rest.headD final) := sign
      simpa only [sign, Bool.true_xor] using MarkedWalk.neg negative tail

/-- The requirements from one source coordinate imposed by all edges of a
    potential cycle, excluding each edge's own predecessor. -/
def sourceConflictExpression [DecidableEq V] (vertices : List V) (final source : V) : Expr (InputAtom V) :=
  let off := (walkEdges vertices final).filter fun e => e.1 != source
  .and (Expr.any (off.map fun edge => .atom (.pos source edge.2)))
    (Expr.any (off.map fun edge => .atom (.neg source edge.2)))

theorem source_conflict_iff [DecidableEq V] (assignment : InputAtom V → Bool) (vertices : List V) (final source : V) :
    (sourceConflictExpression vertices final source).evaluate assignment = true ↔
      cycleConflict (networkOfAssignment assignment) vertices final source := by
  simp only [sourceConflictExpression, Expr.evaluate, Bool.and_eq_true, Expr.any_evaluate, List.any_eq_true,
    List.mem_map, List.mem_filter, bne_iff_ne, cycleConflict, requiredPositive, requiredNegative, networkOfAssignment]
  constructor
  · rintro ⟨⟨_, ⟨⟨a,b⟩, ⟨member, ne⟩, rfl⟩, positive⟩,
      ⟨_, ⟨⟨c,d⟩, ⟨member', ne'⟩, rfl⟩, negative⟩⟩
    exact ⟨⟨a,b,member,Ne.symm ne,positive⟩, ⟨c,d,member',Ne.symm ne',negative⟩⟩
  · rintro ⟨⟨a,b,member,ne,positive⟩,⟨c,d,member',ne',negative⟩⟩
    exact ⟨⟨.atom (.pos source b), ⟨(a,b), ⟨member,Ne.symm ne⟩, rfl⟩, positive⟩,
      ⟨.atom (.neg source d), ⟨(c,d), ⟨member',Ne.symm ne'⟩, rfl⟩, negative⟩⟩

/-- The exact cycle exclusion is the disjunction of an absent edge, positive
    sign parity, or at least one conflicting source. -/
def cycleExpression [DecidableEq V] (allVertices vertices : List V) (final : V) : Expr (InputAtom V) :=
  .or (.not (cyclePresentExpression vertices final))
    (.or (.not (cycleOddExpression vertices final))
      (Expr.any (allVertices.map (sourceConflictExpression vertices final))))

/-- Every genuine and-net without negative local cycles satisfies the
    cycle-expression clause for each potential simple closed walk. -/
theorem cycle_expression_valid [DecidableEq V] (assignment : InputAtom V → Bool)
    (allVertices vertices : List V) (final : V)
    (complete : ∀ i, i ∈ allVertices) (distinct : vertices.Nodup) (closed : vertices.headD final = final)
    (disjoint : ∀ a b, (networkOfAssignment assignment).positive a b → ¬ (networkOfAssignment assignment).negative a b)
    (noCycle : NoDerivativeNegativeCycle (networkOfAssignment assignment)) :
    (cycleExpression allVertices vertices final).evaluate assignment = true := by
  cases presentValue : (cyclePresentExpression vertices final).evaluate assignment
  · simp [cycleExpression, Expr.evaluate, presentValue]
  · cases oddValue : (cycleOddExpression vertices final).evaluate assignment
    · simp [cycleExpression, Expr.evaluate, presentValue, oddValue]
    · have present := (cycle_present_iff assignment vertices final).mp presentValue
      have cycle := marked_walk_of_present assignment vertices final present
      rw [closed, ← cycle_odd_value assignment vertices final, oddValue] at cycle
      obtain ⟨source, conflict⟩ := negative_cycle_has_conflict (networkOfAssignment assignment)
        disjoint noCycle final vertices distinct cycle
      have satisfied := (source_conflict_iff assignment vertices final source).mpr conflict
      simp [cycleExpression, Expr.evaluate, presentValue, oddValue, Expr.any_evaluate, List.any_eq_true]
      exact ⟨source, complete source, satisfied⟩

/-- A finite list of ordinary signed-input, no-fixed-state, and cycle
    assertions, with no unformalized minimality or symmetry assumptions. -/
def baseAssertions [DecidableEq V] (vertices : List V) (states : List (V → Bool))
    (cycles : List (V × List V)) : List (Expr (InputAtom V)) :=
  vertices.flatMap (fun j => vertices.map (disjointExpression j)) ++
    states.map (stateExpression vertices) ++
    cycles.map (fun cycle => cycleExpression vertices cycle.2 cycle.1)

def baseFormula [DecidableEq V] (vertices : List V) (states : List (V → Bool))
    (cycles : List (V × List V)) : Std.Sat.CNF (Expr (InputAtom V)) :=
  compileAssertions (baseAssertions vertices states cycles)

/-- Every fixed-point-free and-net without a negative local cycle satisfies
    the base assertions for arbitrary tested states and simple cycles. -/
theorem base_assertions_satisfied [DecidableEq V] (G : Network V) (vertices : List V)
    (states : List (V → Bool)) (cycles : List (V × List V))
    (complete : ∀ i, i ∈ vertices)
    (validCycles : ∀ c ∈ cycles, c.2.Nodup ∧ c.2.headD c.1 = c.1)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x) :
    ∀ expression ∈ baseAssertions vertices states cycles,
      expression.evaluate (assignmentOfNetwork G) = true := by
  intro expr member
  simp only [baseAssertions, List.mem_append, List.mem_flatMap, List.mem_map] at member
  rcases member with (⟨j, _, i, _, eq⟩ | ⟨state, _, eq⟩) | ⟨cycle, inCycles, eq⟩
  · subst expr
    apply (disjoint_expression_iff (assignmentOfNetwork G) j i).mpr
    rw [assignment_network_inverse]
    exact disjoint j i
  · subst expr
    apply (state_expression_iff (assignmentOfNetwork G) vertices complete state).mpr
    rw [assignment_network_inverse]
    exact noFixed _
  · subst expr
    have ⟨distinct, closed⟩ := validCycles cycle inCycles
    apply cycle_expression_valid (assignmentOfNetwork G) vertices cycle.2 cycle.1 complete distinct closed
    · rw [assignment_network_inverse]
      exact disjoint
    · rw [assignment_network_inverse]
      exact noCycle

/-- A checked refutation of the directly compiled formula proves the desired
    fixed-point property without assumptions on an optimized CNF generator. -/
theorem base_formula_refutes_counterexample [DecidableEq V] (vertices : List V)
    (states : List (V → Bool)) (cycles : List (V × List V))
    (complete : ∀ i, i ∈ vertices)
    (validCycles : ∀ c ∈ cycles, c.2.Nodup ∧ c.2.headD c.1 = c.1)
    (unsat : Std.Sat.CNF.Unsat (baseFormula vertices states cycles)) (G : Network V)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) : ∃ x, fixed G x := by
  classical
  by_cases h : ∃ x, fixed G x
  · exact h
  · have noFixed : ∀ x, ¬ fixed G x := fun x hx => h ⟨x,hx⟩
    have sat := base_assertions_satisfied G vertices states cycles complete validCycles disjoint noCycle noFixed
    exact False.elim (unsat_compilation_refutes _ unsat ⟨_, sat⟩)

#print axioms base_formula_refutes_counterexample
#print axioms cycle_expression_valid
#print axioms row_expression_iff
#print axioms state_expression_iff
#print axioms disjoint_expression_iff

end AndNet
