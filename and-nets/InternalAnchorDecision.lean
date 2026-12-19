module

public import AnchoredEncoding
public import FaceEncoding
public import SharedCircuit
public import CNFNumbering
public import RankedEncoding

@[expose] public section

namespace AndNet

/-- If no internally local negative cycle exists, every present negative
    simple cycle must be delocalized by one of its own vertices. -/
theorem internal_cycle_expression_valid [DecidableEq V] (G : Network V)
    (noInternal : ¬ ∃ u vertices, InternalLocalNegativeCycle G u vertices)
    (u : V) (vertices : List V) (distinct : vertices.Nodup) (closed : vertices.headD u = u) :
    (cycleExpression vertices vertices u).evaluate (assignmentOfNetwork G) = true := by
  classical
  cases presentValue : (cyclePresentExpression vertices u).evaluate (assignmentOfNetwork G)
  · simp [cycleExpression, Expr.evaluate, presentValue]
  · cases oddValue : (cycleOddExpression vertices u).evaluate (assignmentOfNetwork G)
    · simp [cycleExpression, Expr.evaluate, presentValue, oddValue]
    · have present := (cycle_present_iff (assignmentOfNetwork G) vertices u).mp presentValue
      have cycle := marked_walk_of_present (assignmentOfNetwork G) vertices u present
      rw [assignment_network_inverse, closed, ← cycle_odd_value (assignmentOfNetwork G) vertices u, oddValue] at cycle
      have conflict : ∃ j ∈ vertices, cycleConflict G vertices u j := by
        by_cases existsConflict : ∃ j ∈ vertices, cycleConflict G vertices u j
        · exact existsConflict
        · exact False.elim (noInternal ⟨u,vertices,distinct,cycle,
            fun j member h => existsConflict ⟨j,member,h⟩⟩)
      obtain ⟨j,member,found⟩ := conflict
      have value : (sourceConflictExpression vertices u j).evaluate (assignmentOfNetwork G) = true := by
        apply (source_conflict_iff (assignmentOfNetwork G) vertices u j).mpr
        rwa [assignment_network_inverse]
      simp [cycleExpression, Expr.evaluate, presentValue, oddValue, Expr.any_evaluate, List.any_eq_true]
      exact ⟨j,member,value⟩

/-- The additional assertions of a finite attempted counterexample to
    internally-local-cycle existence, on the chosen list of potential cycles. -/
def internalOnlyAssertions (cycles : List (Fin n × List (Fin n))) : List (Expr (InputAtom (Fin n))) :=
  cycles.map (fun c => cycleExpression c.2 c.2 c.1)

/-- A finite counterexample to the anchor principle would satisfy the
    normalized minimum-network constraints as well as all internal-only
    cycle conditions. No internally-local-cycle theorem is assumed here. -/
def internalAnchorAssertions (n maxCycle fuel faces : Nat) : List (Expr (InputAtom (Fin n))) :=
  minimalAssertions (List.finRange n) (finiteStates n) (boundedCycles n maxCycle) fuel ++
    finiteFaceAssertions n faces ++ internalOnlyAssertions (boundedCycles n maxCycle)

def internalAnchorFormula (n maxCycle fuel faces : Nat) : Std.Sat.CNF Nat :=
  numberFormula (compileSharedAssertions (internalAnchorAssertions n maxCycle fuel faces))

/-- A checked finite contradiction of the internal-only formula establishes
    the anchor premise needed by the dimension's entire anchored proof. -/
theorem internal_anchor_formula_sound (n maxCycle fuel faces : Nat)
    (unsat : (internalAnchorFormula n maxCycle fuel faces).Unsat)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    InternalAnchorPrinciple n := by
  classical
  intro G disjoint noCycle noFixed normalized
  by_cases existsInternal : ∃ u vertices, InternalLocalNegativeCycle G u vertices
  · exact existsInternal
  · exfalso
    have conditions := finite_minimal_conditions G disjoint noCycle noFixed smaller
    have satisfied : ∀ e ∈ internalAnchorAssertions n maxCycle fuel faces,
        e.evaluate (assignmentOfNetwork G) = true := by
      intro e member
      simp only [internalAnchorAssertions, List.mem_append] at member
      rcases member with (minimal | face) | internal
      · exact minimal_assertions_valid G (finiteStates n) (boundedCycles n maxCycle) fuel (boundedCycles_valid n maxCycle)
          conditions normalized disjoint noCycle noFixed smaller e minimal
      · exact finite_face_assertions_valid G faces noCycle smaller e face
      · obtain ⟨c, belongs, eq⟩ := List.mem_map.mp internal
        subst e
        obtain ⟨distinct,closed⟩ := boundedCycles_valid n maxCycle c belongs
        exact internal_cycle_expression_valid G existsInternal c.1 c.2 distinct closed
    exact unsat_compilation_refutes _ (shared_unsat_refutes _ ((numberFormula_unsat_iff _).mp unsat)) ⟨_,satisfied⟩

theorem internal_anchor_lrat_sound (n maxCycle fuel faces : Nat)
    (proof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (checked : Std.Tactic.BVDecide.LRAT.check proof (internalAnchorFormula n maxCycle fuel faces) = true)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    InternalAnchorPrinciple n :=
  internal_anchor_formula_sound n maxCycle fuel faces
    (Std.Tactic.BVDecide.LRAT.check_sound proof _ checked) smaller

def rankedInternalAnchorAssertions (n maxCycle fuel faces : Nat) : List (Expr (InputAtom (Fin n))) :=
  rankedAssertions n maxCycle fuel faces ++ internalOnlyAssertions (boundedCycles n maxCycle)

def rankedInternalAnchorFormula (n maxCycle fuel faces : Nat) : Std.Sat.CNF Nat :=
  numberFormula (compileSharedAssertions (rankedInternalAnchorAssertions n maxCycle fuel faces))

theorem ranked_internal_anchor_formula_sound (n maxCycle fuel faces : Nat)
    (unsat : (rankedInternalAnchorFormula n maxCycle fuel faces).Unsat)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    InternalAnchorPrinciple n := by
  classical
  intro G disjoint noCycle noFixed normalized
  by_cases existsInternal : ∃ u vertices, InternalLocalNegativeCycle G u vertices
  · exact existsInternal
  · exfalso
    have conditions := finite_minimal_conditions G disjoint noCycle noFixed smaller
    have satisfied : ∀ e ∈ rankedInternalAnchorAssertions n maxCycle fuel faces,
        e.evaluate (assignmentOfNetwork G) = true := by
      intro e member
      simp only [rankedInternalAnchorAssertions, List.mem_append] at member
      rcases member with ranked | internal
      · exact ranked_assertions_valid G maxCycle fuel faces conditions normalized disjoint noCycle noFixed smaller e ranked
      · obtain ⟨c, belongs, eq⟩ := List.mem_map.mp internal
        subst e
        obtain ⟨distinct,closed⟩ := boundedCycles_valid n maxCycle c belongs
        exact internal_cycle_expression_valid G existsInternal c.1 c.2 distinct closed
    exact unsat_compilation_refutes _ (shared_unsat_refutes _ ((numberFormula_unsat_iff _).mp unsat)) ⟨_,satisfied⟩

def internalAnchorMain (args : List String) : IO UInt32 := do
  let checkOnly := args.head? == some "--check"
  let mapOnly := args.head? == some "--map"
  let rest := if checkOnly || mapOnly then args.drop 1 else args
  let ranked := rest.head? == some "--ranked"
  let rest := if ranked then rest.drop 1 else rest
  match rest with
  | [dimension, maxCycle, fuel, faces, path] =>
    let some n := dimension.toNat? | throw (IO.userError "Expected dimension")
    let some k := maxCycle.toNat? | throw (IO.userError "Expected maximum cycle length")
    let some depth := fuel.toNat? | throw (IO.userError "Expected positive reachability depth")
    let some faceDepth := faces.toNat? | throw (IO.userError "Expected face depth")
    let assertions := if ranked then rankedInternalAnchorAssertions n k depth faceDepth else internalAnchorAssertions n k depth faceDepth
    let raw := compileSharedAssertions assertions
    if mapOnly then
      exportNetworkMap n raw path
      return 0
    let formula := numberFormula raw
    if checkOnly then
      if let .proved count _ ← StreamingLRAT.checkCertificate formula path then
        IO.println s!"Internal-anchor formal formula LRAT verified ({formula.clauses.size} clauses, {count} actions)"
        return 0
      IO.eprintln "LRAT verification failed"
      return 1
    else
      exportDIMACS formula path
      IO.println s!"{formula.numLiterals} variables, {formula.clauses.size} clauses"
      return 0
  | _ =>
    IO.eprintln "Usage: internal_anchor_decision [--check|--map] [--ranked] DIMENSION MAX_CYCLE REACH_DEPTH FACES FILE"
    return 2

#print axioms internal_anchor_formula_sound
#print axioms ranked_internal_anchor_formula_sound

end AndNet

