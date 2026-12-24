module

public import Std.Sat.CNF.Sat

@[expose] public section

namespace AndNet

open Std.Sat

/-- Boolean expressions over the signed-edge variables of a network. -/
inductive Expr (A : Type) where
  | atom (input : A)
  | constant (value : Bool)
  | not (arg : Expr A)
  | or (left right : Expr A)
  | and (left right : Expr A)
  | xor (left right : Expr A)
  deriving DecidableEq, Hashable

def Expr.evaluate (assignment : A → Bool) : Expr A → Bool
  | .atom a => assignment a
  | .constant value => value
  | .not arg => !(arg.evaluate assignment)
  | .or left right => left.evaluate assignment || right.evaluate assignment
  | .and left right => left.evaluate assignment && right.evaluate assignment
  | .xor left right => left.evaluate assignment ^^ right.evaluate assignment

def Expr.any (expressions : List (Expr A)) : Expr A := expressions.foldr Expr.or (.constant false)
def Expr.all (expressions : List (Expr A)) : Expr A := expressions.foldr Expr.and (.constant true)
def Expr.odd (expressions : List (Expr A)) : Expr A := expressions.foldr Expr.xor (.constant false)

theorem Expr.any_evaluate (assignment : A → Bool) (expressions : List (Expr A)) :
    (Expr.any expressions).evaluate assignment = expressions.any (Expr.evaluate assignment) := by
  induction expressions <;> simp_all [Expr.any, Expr.evaluate]

theorem Expr.all_evaluate (assignment : A → Bool) (expressions : List (Expr A)) :
    (Expr.all expressions).evaluate assignment = expressions.all (Expr.evaluate assignment) := by
  induction expressions <;> simp_all [Expr.all, Expr.evaluate]

theorem Expr.odd_evaluate (assignment : A → Bool) (expressions : List (Expr A)) :
    (Expr.odd expressions).evaluate assignment = expressions.foldr (fun e parity => e.evaluate assignment ^^ parity) false := by
  induction expressions <;> simp_all [Expr.odd, Expr.evaluate]

/-- An expression itself names the gate representing its value. The semantic
    input assignment therefore induces a canonical assignment to all gates. -/
abbrev ExpressionLiteral (A : Type) := Expr A × Bool

def clause (literals : List (ExpressionLiteral A)) : CNF (Expr A) :=
  ⟨#[CNF.Clause.ofLiterals literals]⟩

/-- Clause evaluation in the standard Lean SAT representation agrees with
    the disjunction of the named literal values. -/
theorem expression_clause_eval (assignment : Expr A → Bool) (literals : List (ExpressionLiteral A)) :
    (CNF.Clause.ofLiterals literals).eval assignment = literals.any (fun l => assignment l.1 == l.2) := by
  induction literals with
  | nil =>
    have eq : CNF.Clause.ofLiterals ([] : List (ExpressionLiteral A)) = CNF.Clause.empty := by
      apply CNF.Clause.ext
      simp
    rw [eq]
    simp
  | cons head tail ih =>
    rcases head with ⟨atom, pol⟩
    rw [show (atom, pol) :: tail = [(atom, pol)] ++ tail by rfl,
      CNF.Clause.ofLiterals_append, CNF.Clause.eval_append, ih]
    have eq : CNF.Clause.ofLiterals [(atom, pol)] = CNF.Clause.empty.add atom pol := by
      apply CNF.Clause.ext
      simp
    rw [eq]
    simp

theorem sat_clause_iff (assignment : Expr A → Bool) (literals : List (ExpressionLiteral A)) :
    CNF.Sat assignment (clause literals) ↔ literals.any (fun l => assignment l.1 == l.2) = true := by
  simp [CNF.Sat, CNF.eval, clause, expression_clause_eval]

/-- Tseitin clauses for a gate and all of its descendant gates. Repeated
    subexpressions share their semantic names. -/
def compileGates : Expr A → CNF (Expr A)
  | .atom _ => .empty
  | .constant value => clause [(.constant value, value)]
  | .not arg => compileGates arg ++ clause [(.not arg, false), (arg, false)] ++
      clause [(.not arg, true), (arg, true)]
  | .or l r => compileGates l ++ compileGates r ++
      clause [(l, false), (.or l r, true)] ++ clause [(r, false), (.or l r, true)] ++
      clause [(.or l r, false), (l, true), (r, true)]
  | .and l r => compileGates l ++ compileGates r ++
      clause [(.and l r, false), (l, true)] ++ clause [(.and l r, false), (r, true)] ++
      clause [(.and l r, true), (l, false), (r, false)]
  | .xor l r => compileGates l ++ compileGates r ++
      clause [(l, true), (r, true), (.xor l r, false)] ++
      clause [(l, true), (r, false), (.xor l r, true)] ++
      clause [(l, false), (r, true), (.xor l r, true)] ++
      clause [(l, false), (r, false), (.xor l r, false)]

/-- Every gate definition is satisfied by the canonical semantic assignment. -/
theorem compileGates_sat (assignment : A → Bool) (expression : Expr A) :
    CNF.Sat (Expr.evaluate assignment) (compileGates expression) := by
  induction expression with
  | atom a => simp [compileGates]
  | constant value => simp [compileGates, sat_clause_iff, Expr.evaluate]
  | not arg ih =>
    simp only [compileGates, CNF.sat_append, ih, true_and, sat_clause_iff, List.any_cons, List.any_nil, Bool.or_false, Expr.evaluate]
    cases arg.evaluate assignment <;> decide
  | or l r ihL ihR =>
    simp only [compileGates, CNF.sat_append, ihL, ihR, true_and, sat_clause_iff, List.any_cons, List.any_nil, Bool.or_false, Expr.evaluate]
    cases l.evaluate assignment <;> cases r.evaluate assignment <;> decide
  | and l r ihL ihR =>
    simp only [compileGates, CNF.sat_append, ihL, ihR, true_and, sat_clause_iff, List.any_cons, List.any_nil, Bool.or_false, Expr.evaluate]
    cases l.evaluate assignment <;> cases r.evaluate assignment <;> decide
  | xor l r ihL ihR =>
    simp only [compileGates, CNF.sat_append, ihL, ihR, true_and, sat_clause_iff, List.any_cons, List.any_nil, Bool.or_false, Expr.evaluate]
    cases l.evaluate assignment <;> cases r.evaluate assignment <;> decide

/-- Conversely, every satisfying assignment to the gate clauses gives the
    expression its Boolean semantics on the original input atoms. -/
theorem compileGates_correct (assignment : Expr A → Bool) (expression : Expr A)
    (sat : CNF.Sat assignment (compileGates expression)) :
    assignment expression = expression.evaluate (fun a => assignment (.atom a)) := by
  induction expression with
  | atom a => rfl
  | constant value => simpa [compileGates, sat_clause_iff, Expr.evaluate] using sat
  | not arg ih =>
    simp only [compileGates, CNF.sat_append] at sat
    obtain ⟨⟨h, one⟩, two⟩ := sat
    have argValue := ih h
    simp only [Expr.evaluate, ← argValue]
    simp [sat_clause_iff] at one two
    cases a : assignment arg <;> cases out : assignment (.not arg) <;> simp_all
  | or l r ihL ihR =>
    simp only [compileGates, CNF.sat_append] at sat
    obtain ⟨⟨⟨⟨hL,hR⟩, one⟩, two⟩, three⟩ := sat
    have leftValue := ihL hL
    have rightValue := ihR hR
    simp only [Expr.evaluate, ← leftValue, ← rightValue]
    simp [sat_clause_iff] at one two three
    cases a : assignment l <;> cases b : assignment r <;> cases out : assignment (.or l r) <;> simp_all
  | and l r ihL ihR =>
    simp only [compileGates, CNF.sat_append] at sat
    obtain ⟨⟨⟨⟨hL,hR⟩, one⟩, two⟩, three⟩ := sat
    have leftValue := ihL hL
    have rightValue := ihR hR
    simp only [Expr.evaluate, ← leftValue, ← rightValue]
    simp [sat_clause_iff] at one two three
    cases a : assignment l <;> cases b : assignment r <;> cases out : assignment (.and l r) <;> simp_all
  | xor l r ihL ihR =>
    simp only [compileGates, CNF.sat_append] at sat
    obtain ⟨⟨⟨⟨⟨hL,hR⟩, one⟩, two⟩, three⟩, four⟩ := sat
    have leftValue := ihL hL
    have rightValue := ihR hR
    simp only [Expr.evaluate, ← leftValue, ← rightValue]
    simp [sat_clause_iff] at one two three four
    cases a : assignment l <;> cases b : assignment r <;> cases out : assignment (.xor l r) <;> simp_all

/-- Compile a list of assertions into CNF by asserting their output gates. -/
def compileAssertions : List (Expr A) → CNF (Expr A)
  | [] => .empty
  | expr :: rest => compileGates expr ++ clause [(expr, true)] ++ compileAssertions rest

/-- Any semantic model of the assertions is a model of their Boolean circuit
    compilation. Thus a checked CNF refutation also refutes the assertions. -/
theorem compileAssertions_sat (assignment : A → Bool) (assertions : List (Expr A))
    (satisfies : ∀ e ∈ assertions, e.evaluate assignment = true) :
    CNF.Sat (Expr.evaluate assignment) (compileAssertions assertions) := by
  induction assertions with
  | nil => simp [compileAssertions]
  | cons e rest ih =>
    simp only [compileAssertions, CNF.sat_append, compileGates_sat, true_and, sat_clause_iff, List.any_cons, List.any_nil, Bool.or_false]
    exact ⟨by simpa using satisfies e (List.mem_cons_self ..), ih fun e he => satisfies e (List.mem_cons_of_mem _ he)⟩

theorem unsat_compilation_refutes (assertions : List (Expr A))
    (unsat : CNF.Unsat (compileAssertions assertions)) :
    ¬ ∃ assignment : A → Bool, ∀ e ∈ assertions, e.evaluate assignment = true := by
  rintro ⟨assignment, satisfies⟩
  have sat := compileAssertions_sat assignment assertions satisfies
  unfold CNF.Sat at sat
  have contradiction := unsat (Expr.evaluate assignment)
  rw [contradiction] at sat
  contradiction

#print axioms compileGates_correct
#print axioms compileGates_sat
#print axioms unsat_compilation_refutes

end AndNet
