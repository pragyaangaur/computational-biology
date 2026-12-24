module

public import FiniteDecision
public import FaceEncoding
public import AnchoredEncoding
public import SharedCircuit
public import StrongEncoding
public import ExpandedEncoding
public import RankedEncoding
public import RankedAnchoredEncoding

@[expose] public section

namespace AndNet

open Std.Sat

def sharedFiniteFormula (n : Nat) : CNF Nat :=
  numberFormula (compileSharedAssertions (baseAssertions (List.finRange n) (finiteStates n) (finiteCycles n)))

def sharedMinimumFormula (n maxCycle fuel faces : Nat) : CNF Nat :=
  numberFormula (compileSharedAssertions (minimalAssertions (List.finRange n) (finiteStates n) (boundedCycles n maxCycle) fuel ++
    finiteFaceAssertions n faces))

def sharedAnchoredFormula (p : AnchorParameters n) (maxCycle fuel faces : Nat) : CNF Nat :=
  numberFormula (compileSharedAssertions (anchoredExpressions p (finiteStates n) (boundedCycles n maxCycle) fuel ++
    finiteFaceAssertions n faces))

theorem shared_finite_formula_sound (n : Nat) (unsat : (sharedFiniteFormula n).Unsat) (G : Network (Fin n))
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) : ∃ x, fixed G x := by
  exact base_formula_refutes_counterexample (List.finRange n) (finiteStates n) (finiteCycles n)
    List.mem_finRange (finiteCycles_valid n) (shared_unsat_refutes _ ((numberFormula_unsat_iff _).mp unsat)) G disjoint noCycle

theorem shared_minimum_formula_sound (n maxCycle fuel faces : Nat)
    (unsat : (sharedMinimumFormula n maxCycle fuel faces).Unsat)
    (smaller : ∀ m, m < n → ∀ G : Network (Fin m), NoDerivativeNegativeCycle G → ∃ x, fixed G x)
    (G : Network (Fin n)) (noCycle : NoDerivativeNegativeCycle G) : ∃ x, fixed G x := by
  exact minimal_formula_sound_with_extra n (finiteStates n) (boundedCycles n maxCycle) fuel (boundedCycles_valid n maxCycle)
    smaller (finiteFaceAssertions n faces) (fun H noCycle => finite_face_assertions_valid H faces noCycle smaller)
    (shared_unsat_refutes _ ((numberFormula_unsat_iff _).mp unsat)) G noCycle

theorem shared_anchored_formula_sound (n maxCycle fuel faces : Nat)
    (unsat : ∀ p : AnchorParameters n, (sharedAnchoredFormula p maxCycle fuel faces).Unsat)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x)
    (anchorPrinciple : InternalAnchorPrinciple n) (G : Network (Fin n)) (noCycle : NoDerivativeNegativeCycle G) : ∃ x, fixed G x := by
  apply anchored_formula_sound_with_extra n (finiteStates n) (boundedCycles n maxCycle) fuel (boundedCycles_valid n maxCycle)
    smaller anchorPrinciple (finiteFaceAssertions n faces) (fun H noCycle => finite_face_assertions_valid H faces noCycle smaller) _ G noCycle
  intro p
  exact shared_unsat_refutes _ ((numberFormula_unsat_iff _).mp (unsat p))

theorem shared_finite_lrat_sound (n : Nat) (proof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (checked : Std.Tactic.BVDecide.LRAT.check proof (sharedFiniteFormula n) = true) (G : Network (Fin n))
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) : ∃ x, fixed G x :=
  shared_finite_formula_sound n (Std.Tactic.BVDecide.LRAT.check_sound proof _ checked) G disjoint noCycle

theorem shared_minimum_lrat_sound (n maxCycle fuel faces : Nat) (proof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (checked : Std.Tactic.BVDecide.LRAT.check proof (sharedMinimumFormula n maxCycle fuel faces) = true)
    (smaller : ∀ m, m < n → ∀ G : Network (Fin m), NoDerivativeNegativeCycle G → ∃ x, fixed G x)
    (G : Network (Fin n)) (noCycle : NoDerivativeNegativeCycle G) : ∃ x, fixed G x :=
  shared_minimum_formula_sound n maxCycle fuel faces (Std.Tactic.BVDecide.LRAT.check_sound proof _ checked) smaller G noCycle

theorem shared_anchored_lrat_sound (n maxCycle fuel faces : Nat)
    (proofs : AnchorParameters n → Array Std.Tactic.BVDecide.LRAT.IntAction)
    (checked : ∀ p, Std.Tactic.BVDecide.LRAT.check (proofs p) (sharedAnchoredFormula p maxCycle fuel faces) = true)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x)
    (anchorPrinciple : InternalAnchorPrinciple n) (G : Network (Fin n)) (noCycle : NoDerivativeNegativeCycle G) : ∃ x, fixed G x :=
  shared_anchored_formula_sound n maxCycle fuel faces
    (fun p => Std.Tactic.BVDecide.LRAT.check_sound (proofs p) _ (checked p)) smaller anchorPrinciple G noCycle

def parseNat (s : String) : IO Nat :=
  match s.toNat? with
  | some n => pure n
  | none => throw (IO.userError s!"Expected a natural number, found {s}")

structure SharedFormulaInput where
  dimension : Nat
  assertions : List (Expr (InputAtom (Fin dimension)))
  path : String

def sharedFormulaArgs (args : List String) : IO SharedFormulaInput := do
  match args with
  | ["base", dimension, path] =>
    let n ← parseNat dimension
    return ⟨n,baseAssertions (List.finRange n) (finiteStates n) (finiteCycles n),path⟩
  | ["minimum", dimension, maxCycle, fuel, faces, path] =>
    let n ← parseNat dimension
    let k ← parseNat maxCycle
    let depth ← parseNat fuel
    let faceDepth ← parseNat faces
    return ⟨n,minimalAssertions (List.finRange n) (finiteStates n) (boundedCycles n k) depth ++ finiteFaceAssertions n faceDepth,path⟩
  | ["strong", dimension, maxCycle, fuel, faces, path] =>
    let n ← parseNat dimension
    let k ← parseNat maxCycle
    let depth ← parseNat fuel
    let faceDepth ← parseNat faces
    return ⟨n,strongAssertions n k depth faceDepth,path⟩
  | ["expanded", dimension, maxCycle, fuel, faces, path] =>
    let n ← parseNat dimension
    let k ← parseNat maxCycle
    let depth ← parseNat fuel
    let faceDepth ← parseNat faces
    return ⟨n,expandedAssertions n k depth faceDepth,path⟩
  | ["ranked", dimension, maxCycle, fuel, faces, path] =>
    let n ← parseNat dimension
    let k ← parseNat maxCycle
    let depth ← parseNat fuel
    let faceDepth ← parseNat faces
    return ⟨n,rankedAssertions n k depth faceDepth,path⟩
  | [mode, dimension, length, distance, maxCycle, fuel, faces, path] =>
    let n ← parseNat dimension
    let k ← parseNat length
    let d ← parseNat distance
    let limit ← parseNat maxCycle
    let depth ← parseNat fuel
    let faceDepth ← parseNat faces
    if h : 2 ≤ k ∧ k < n ∧ 0 < d ∧ d < k then
      let p : AnchorParameters n := ⟨k,d,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
      if mode == "compact-anchor" then
        return ⟨n,compactAnchoredAssertions p limit depth faceDepth,path⟩
      else if mode == "ordered-anchor" then
        return ⟨n,orderedAnchoredAssertions p limit depth faceDepth,path⟩
      else if mode == "ranked-anchor" then
        return ⟨n,rankedAnchoredAssertions p limit depth faceDepth,path⟩
      else if mode == "anchor" then
        return ⟨n,anchoredExpressions p (finiteStates n) (boundedCycles n limit) depth ++ finiteFaceAssertions n faceDepth,path⟩
      else throw (IO.userError "Unknown anchor mode")
    else throw (IO.userError "Invalid anchor dimensions")
  | _ => throw (IO.userError "Usage: shared_decision [--check|--map] {base N|minimum N MAX_CYCLE REACH_DEPTH FACES|strong N MAX_CYCLE REACH_DEPTH FACES|expanded N MAX_CYCLE REACH_DEPTH FACES|ranked N MAX_CYCLE REACH_DEPTH FACES|anchor N K D MAX_CYCLE REACH_DEPTH FACES} FILE")

def sharedMain (args : List String) : IO UInt32 := do
  let checkOnly := args.head? == some "--check"
  let mapOnly := args.head? == some "--map"
  let input ← sharedFormulaArgs (if checkOnly || mapOnly then args.drop 1 else args)
  let raw := compileSharedAssertions input.assertions
  let path := input.path
  if mapOnly then
    exportNetworkMap input.dimension raw path
    return 0
  let formula := numberFormula raw
  if checkOnly then
    if let .proved count _ ← StreamingLRAT.checkCertificate formula path then
      IO.println s!"Shared formal formula LRAT verified ({formula.clauses.size} clauses, {count} actions)"
      return 0
    IO.eprintln "LRAT verification failed"
    return 1
  else
    exportDIMACS formula path
    IO.println s!"{formula.numLiterals} variables, {formula.clauses.size} clauses"
    return 0

#print axioms shared_finite_formula_sound
#print axioms shared_minimum_formula_sound
#print axioms shared_anchored_formula_sound

end AndNet

