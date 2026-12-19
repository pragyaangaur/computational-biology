module

public import SharedCircuit

@[expose] public section

namespace AndNet

open Std.Sat

/-- Split a required conjunction into separate requirements. -/
def conjuncts : Expr A → List (Expr A)
  | .and left right => conjuncts left ++ conjuncts right
  | .constant true => []
  | expression => [expression]

/-- A required disjunction can be asserted as a single clause. -/
def disjuncts : Expr A → List (Expr A)
  | .or left right => disjuncts left ++ disjuncts right
  | .constant false => []
  | expression => [expression]

theorem conjuncts_evaluate (assignment : A → Bool) (e : Expr A) :
    (conjuncts e).all (Expr.evaluate assignment) = e.evaluate assignment := by
  induction e with
  | constant value => cases value <;> simp [conjuncts, Expr.evaluate]
  | and l r ihL ihR => simp [conjuncts, Expr.evaluate, ihL, ihR]
  | atom _ | not _ _ | or _ _ _ _ | xor _ _ _ _ => simp [conjuncts]

theorem disjuncts_evaluate (assignment : A → Bool) (e : Expr A) :
    (disjuncts e).any (Expr.evaluate assignment) = e.evaluate assignment := by
  induction e with
  | constant value => cases value <;> simp [disjuncts, Expr.evaluate]
  | or l r ihL ihR => simp [disjuncts, Expr.evaluate, ihL, ihR]
  | atom _ | not _ _ | and _ _ _ _ | xor _ _ _ _ => simp [disjuncts]

/-- A negated disjunct uses the original gate with negative polarity. -/
def signedDisjunct : Expr A → ExpressionLiteral A
  | .not arg => (arg,false)
  | expression => (expression,true)

theorem signed_disjunct_evaluate (assignment : A → Bool) (e : Expr A) :
    ((signedDisjunct e).1.evaluate assignment == (signedDisjunct e).2) = e.evaluate assignment := by
  cases e <;> simp [signedDisjunct, Expr.evaluate]

def visitLiterals [DecidableEq A] [Hashable A] (state : SharedBuild A)
    (literals : List (ExpressionLiteral A)) : SharedBuild A :=
  literals.foldl (fun s l => s.visit l.1) state

theorem visit_literals_sat [DecidableEq A] [Hashable A] (assignment : A → Bool)
    (state : SharedBuild A) (literals : List (ExpressionLiteral A))
    (sat : CNF.Sat (Expr.evaluate assignment) state.formula) :
    CNF.Sat (Expr.evaluate assignment) (visitLiterals state literals).formula := by
  induction literals generalizing state with
  | nil => exact sat
  | cons head tail ih =>
    change CNF.Sat (Expr.evaluate assignment) (visitLiterals (state.visit head.1) tail).formula
    exact ih _ (SharedBuild.visit_sat _ _ _ sat (compileGates_sat assignment head.1))

def assertFlatClause [DecidableEq A] [Hashable A] (state : SharedBuild A) (e : Expr A) : SharedBuild A :=
  let literals := (disjuncts e).map signedDisjunct
  let extended := visitLiterals state literals
  { extended with formula := extended.formula ++ clause literals }

theorem assert_flat_clause_sat [DecidableEq A] [Hashable A] (assignment : A → Bool)
    (state : SharedBuild A) (e : Expr A) (sat : CNF.Sat (Expr.evaluate assignment) state.formula)
    (value : e.evaluate assignment = true) :
    CNF.Sat (Expr.evaluate assignment) (assertFlatClause state e).formula := by
  unfold assertFlatClause
  apply CNF.sat_append.mpr
  refine ⟨visit_literals_sat assignment _ _ sat,?_⟩
  rw [sat_clause_iff]
  simpa [List.any_map, Function.comp_def, signed_disjunct_evaluate, disjuncts_evaluate] using value

def assertFlatConjuncts [DecidableEq A] [Hashable A] (state : SharedBuild A)
    (expressions : List (Expr A)) : SharedBuild A :=
  expressions.foldl assertFlatClause state

theorem assert_flat_conjuncts_sat [DecidableEq A] [Hashable A] (assignment : A → Bool)
    (state : SharedBuild A) (expressions : List (Expr A))
    (sat : CNF.Sat (Expr.evaluate assignment) state.formula)
    (values : ∀ e ∈ expressions, e.evaluate assignment = true) :
    CNF.Sat (Expr.evaluate assignment) (assertFlatConjuncts state expressions).formula := by
  induction expressions generalizing state with
  | nil => exact sat
  | cons e tail ih =>
    change CNF.Sat (Expr.evaluate assignment) (assertFlatConjuncts (assertFlatClause state e) tail).formula
    exact ih _ (assert_flat_clause_sat assignment state e sat (values _ (List.mem_cons_self ..)))
      (fun r member => values r (List.mem_cons_of_mem _ member))

/-- Assert the original formula using direct clauses for its outer conjunctions
and disjunctions, sharing internal gates across every clause. -/
def compileFlatAssertions [DecidableEq A] [Hashable A] (assertions : List (Expr A)) : CNF (Expr A) :=
  (assertFlatConjuncts (SharedBuild.empty A) (assertions.flatMap conjuncts)).formula

theorem compile_flat_assertions_sat [DecidableEq A] [Hashable A] (assignment : A → Bool)
    (assertions : List (Expr A)) (values : ∀ e ∈ assertions, e.evaluate assignment = true) :
    CNF.Sat (Expr.evaluate assignment) (compileFlatAssertions assertions) := by
  apply assert_flat_conjuncts_sat assignment _ _ (by simp [SharedBuild.empty])
  intro e member
  obtain ⟨original, belongs, conjunct⟩ := List.mem_flatMap.mp member
  have all : (conjuncts original).all (Expr.evaluate assignment) = true := by
    rw [conjuncts_evaluate]
    exact values original belongs
  exact (List.all_eq_true.mp all) e conjunct

theorem flat_unsat_refutes [DecidableEq A] [Hashable A] (assertions : List (Expr A))
    (unsat : CNF.Unsat (compileFlatAssertions assertions)) :
    ¬ ∃ assignment : A → Bool, ∀ e ∈ assertions, e.evaluate assignment = true := by
  rintro ⟨assignment,values⟩
  have sat := compile_flat_assertions_sat assignment assertions values
  unfold CNF.Sat at sat
  rw [unsat (Expr.evaluate assignment)] at sat
  contradiction

#print axioms flat_unsat_refutes

end AndNet
