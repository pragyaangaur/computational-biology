module

public import StreamingLRAT

public import NetworkEncoding
public import FiniteReduction
public import CNFNumbering
public import Std.Sat.CNF.RelabelFin
public import Std.Tactic.BVDecide.LRAT.Checker
public import Std.Tactic.BVDecide.LRAT.Parser

@[expose] public section

namespace AndNet

open Std.Sat

/-- All Boolean words used to build the finite state's assignments. -/
def stateWords : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (stateWords n).map (false :: ·) ++ (stateWords n).map (true :: ·)

def finiteStates (n : Nat) : List (Fin n → Bool) :=
  (stateWords n).map fun word i => word.getD i.val false

/-- Enumerate distinct paths by removing each chosen vertex from the remaining
    pool. A cycle starts at its least vertex, so cyclic rotations are omitted. -/
def simpleWords [DecidableEq V] (vertices : List V) : Nat → List (List V)
  | 0 => [[]]
  | k+1 => vertices.flatMap fun j => (simpleWords (vertices.erase j) k).map (j :: ·)

def boundedCycles (n maxCycle : Nat) : List (Fin n × List (Fin n)) :=
  ((List.finRange n).flatMap fun start =>
    (List.range (min n maxCycle)).flatMap fun k =>
      (simpleWords ((List.finRange n).filter (fun j => start < j)) k).map (fun tail => (start, start :: tail))).filter
    (fun cycle => decide (cycle.2.Nodup ∧ cycle.2.headD cycle.1 = cycle.1))

theorem boundedCycles_valid (n maxCycle : Nat) : ∀ c ∈ boundedCycles n maxCycle, c.2.Nodup ∧ c.2.headD c.1 = c.1 := by
  intro c member
  exact of_decide_eq_true (List.mem_filter.mp member).2

def finiteCycles (n : Nat) : List (Fin n × List (Fin n)) := boundedCycles n n

theorem finiteCycles_valid (n : Nat) : ∀ c ∈ finiteCycles n, c.2.Nodup ∧ c.2.headD c.1 = c.1 :=
  boundedCycles_valid n n

/-- The direct, fully formalized CNF for a finite dimension. -/
def finiteFormula (n : Nat) : CNF Nat :=
  numberFormula (baseFormula (List.finRange n) (finiteStates n) (finiteCycles n))

/-- An unsatisfiability proof of the concrete formula establishes the entire
    fixed-point property in this dimension, with no additional reductions. -/
theorem finite_formula_sound (n : Nat) (unsat : (finiteFormula n).Unsat) (G : Network (Fin n))
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) : ∃ x, fixed G x :=
  base_formula_refutes_counterexample (List.finRange n) (finiteStates n) (finiteCycles n)
    List.mem_finRange (finiteCycles_valid n) ((numberFormula_unsat_iff _).mp unsat) G disjoint noCycle

/-- The soundness of Lean's independent LRAT checker supplies the exact
    unsatisfiability hypothesis of the direct finite theorem. -/
theorem finite_lrat_sound (n : Nat) (proof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (checked : Std.Tactic.BVDecide.LRAT.check proof (finiteFormula n) = true) (G : Network (Fin n))
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) : ∃ x, fixed G x := by
  exact finite_formula_sound n (Std.Tactic.BVDecide.LRAT.check_sound proof (finiteFormula n) checked) G disjoint noCycle

/-- A family of checked direct LRAT certificates through a dimension proves
    the fixed-point property for all smaller conjunction networks, including
    networks with contradictory literals representing constant rows. -/
theorem finite_lrat_range_sound (n : Nat)
    (proofs : ∀ m : Nat, m ≤ n → Array Std.Tactic.BVDecide.LRAT.IntAction)
    (checked : ∀ m bound, Std.Tactic.BVDecide.LRAT.check (proofs m bound) (finiteFormula m) = true) :
    ∀ m, m ≤ n → ∀ G : Network (Fin m), NoDerivativeNegativeCycle G → ∃ x, fixed G x := by
  apply finite_range_fixed n
  intro m bound G disjoint noCycle
  exact finite_lrat_sound m (proofs m bound) (checked m bound) G disjoint noCycle

/-- Export the exact formula occurring in `finite_formula_sound` to DIMACS. -/
def exportDIMACS (formula : CNF Nat) (path : System.FilePath) : IO Unit := do
  IO.FS.withFile path .write fun stream => do
    stream.putStrLn s!"p cnf {formula.numLiterals} {formula.clauses.size}"
    for clause in formula.clauses do
      let literals := clause.literals.map fun (index, positive) =>
        (if positive then "" else "-") ++ toString (index + 1)
      stream.putStrLn (String.intercalate " " (literals ++ ["0"]))

/-- Export original signed input IDs for exploratory decoding of SAT models.
The DIMACS generator and this map use the same proof-carrying numbering. -/
def exportNetworkMap (n : Nat) (formula : CNF (Expr (InputAtom (Fin n)))) (path : System.FilePath) : IO Unit := do
  let table := (formulaNumbering formula).table
  IO.FS.withFile path .write fun stream => do
    stream.putStrLn (toString n)
    for i in List.finRange n do
      for j in List.finRange n do
        let some p := table[Expr.atom (InputAtom.pos j i)]? | throw (IO.userError "Missing positive input")
        let some m := table[Expr.atom (InputAtom.neg j i)]? | throw (IO.userError "Missing negative input")
        stream.putStrLn s!"{p+1} {m+1}"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--check", dimension, path] =>
    let some n := dimension.toNat? | throw (IO.userError "Expected a natural dimension")
    let formula := finiteFormula n
    if let .proved count _ ← StreamingLRAT.checkCertificate formula path then
      IO.println s!"Direct formal formula LRAT verified ({formula.clauses.size} clauses, {count} actions)"
      return 0
    IO.eprintln "LRAT verification failed"
    return 1
  | [dimension, path] =>
    let some n := dimension.toNat? | throw (IO.userError "Expected a natural dimension")
    let formula := finiteFormula n
    exportDIMACS formula path
    IO.println s!"{n}: {formula.numLiterals} variables, {formula.clauses.size} clauses"
    return 0
  | _ =>
    IO.eprintln "Usage: finite_decision DIMENSION OUTPUT.cnf or finite_decision --check DIMENSION PROOF.lrat"
    return 2

#print axioms finite_lrat_range_sound
#print axioms finite_lrat_sound

end AndNet

