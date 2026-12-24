module

public import FlatAssertions

@[expose] public section

namespace AndNet

open Std.Sat

/-- Evaluate a signed circuit literal using the semantic input assignment. -/
def literalValue (assignment : A → Bool) (literal : ExpressionLiteral A) : Bool :=
  literal.1.evaluate assignment == literal.2

def negateLiteral (literal : ExpressionLiteral A) : ExpressionLiteral A := (literal.1,!literal.2)

theorem negate_literal_value (assignment : A → Bool) (literal : ExpressionLiteral A) :
    literalValue assignment (negateLiteral literal) = !(literalValue assignment literal) := by
  rcases literal with ⟨expression,sign⟩
  cases sign <;> cases h : expression.evaluate assignment <;> simp [literalValue, negateLiteral, h]

def implyEach (gate : ExpressionLiteral A) (literals : List (ExpressionLiteral A)) : CNF (Expr A) :=
  literals.foldr (fun literal formula => clause [gate,literal] ++ formula) .empty

theorem imply_each_sat (assignment : A → Bool) (gate : ExpressionLiteral A)
    (literals : List (ExpressionLiteral A))
    (satisfies : ∀ l ∈ literals, literalValue assignment gate = true ∨ literalValue assignment l = true) :
    CNF.Sat (Expr.evaluate assignment) (implyEach gate literals) := by
  induction literals with
  | nil => simp [implyEach]
  | cons head tail ih =>
    change CNF.Sat (Expr.evaluate assignment) (clause [gate,head] ++ implyEach gate tail)
    apply CNF.sat_append.mpr
    refine ⟨?_,ih (fun l member => satisfies l (List.mem_cons_of_mem _ member))⟩
    rw [sat_clause_iff]
    simpa [literalValue] using satisfies head (List.mem_cons_self ..)

/-- Encode the equivalence of a signed gate and a disjunction in one wide
clause and one binary clause for each input. -/
def naryDisjunction (gate : ExpressionLiteral A) (literals : List (ExpressionLiteral A)) : CNF (Expr A) :=
  implyEach gate (literals.map negateLiteral) ++ clause (negateLiteral gate :: literals)

theorem nary_disjunction_sat (assignment : A → Bool) (gate : ExpressionLiteral A)
    (literals : List (ExpressionLiteral A))
    (meaning : literalValue assignment gate = literals.any (literalValue assignment)) :
    CNF.Sat (Expr.evaluate assignment) (naryDisjunction gate literals) := by
  apply CNF.sat_append.mpr
  constructor
  · apply imply_each_sat
    intro negative member
    obtain ⟨literal,belongs,rfl⟩ := List.mem_map.mp member
    by_cases trueGate : literalValue assignment gate = true
    · exact Or.inl trueGate
    · apply Or.inr
      rw [negate_literal_value]
      have falseLiteral : literalValue assignment literal = false := by
        apply Bool.eq_false_iff.mpr
        intro trueLiteral
        exact trueGate (meaning.trans (List.any_eq_true.mpr ⟨literal,belongs,trueLiteral⟩))
      simp [falseLiteral]
  · rw [sat_clause_iff]
    change (literalValue assignment (negateLiteral gate) || literals.any (literalValue assignment)) = true
    rw [negate_literal_value, ← meaning]
    cases literalValue assignment gate <;> rfl

theorem signed_literals_any (assignment : A → Bool) (expressions : List (Expr A)) :
    (expressions.map signedDisjunct).any (literalValue assignment) = expressions.any (Expr.evaluate assignment) := by
  simp [List.any_map, Function.comp_def, literalValue, signed_disjunct_evaluate]

theorem negated_signed_literals_any (assignment : A → Bool) (expressions : List (Expr A)) :
    (expressions.map (fun e => negateLiteral (signedDisjunct e))).any (literalValue assignment) =
      !(expressions.all (Expr.evaluate assignment)) := by
  induction expressions with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, List.any_cons, List.all_cons, negate_literal_value, ih]
    change (!(literalValue assignment (signedDisjunct e)) || !(rest.all (Expr.evaluate assignment))) =
      !(e.evaluate assignment && rest.all (Expr.evaluate assignment))
    have equality : literalValue assignment (signedDisjunct e) = e.evaluate assignment :=
      signed_disjunct_evaluate assignment e
    rw [equality]
    cases e.evaluate assignment <;> cases rest.all (Expr.evaluate assignment) <;> rfl

/-- Use a single n-ary gate for a conjunction or disjunction. Internal
literals carry their signs without introducing separate negation gates. -/
def naryLocalClauses (expression : Expr A) : CNF (Expr A) :=
  match expression with
  | .or _ _ => naryDisjunction (expression,true) ((disjuncts expression).map signedDisjunct)
  | .and _ _ => naryDisjunction (expression,false) ((conjuncts expression).map (fun e => negateLiteral (signedDisjunct e)))
  | _ => localGateClauses expression

theorem nary_local_clauses_sat (assignment : A → Bool) (expression : Expr A) :
    CNF.Sat (Expr.evaluate assignment) (naryLocalClauses expression) := by
  cases expression with
  | or left right =>
    apply nary_disjunction_sat
    rw [signed_literals_any, disjuncts_evaluate]
    simp [literalValue]
  | and left right =>
    apply nary_disjunction_sat
    rw [negated_signed_literals_any, conjuncts_evaluate]
    simp [literalValue]
  | atom a => exact local_gate_sat_of_compile _ _ (compileGates_sat assignment (.atom a))
  | constant b => exact local_gate_sat_of_compile _ _ (compileGates_sat assignment (.constant b))
  | not e => exact local_gate_sat_of_compile _ _ (compileGates_sat assignment (.not e))
  | xor l r => exact local_gate_sat_of_compile _ _ (compileGates_sat assignment (.xor l r))

/-- Record a gate after visiting the subexpressions used by its clauses. -/
def SharedBuild.addNary [DecidableEq A] [Hashable A] (state : SharedBuild A) (expression : Expr A) : SharedBuild A :=
  ⟨state.seen.insert expression, state.formula ++ naryLocalClauses expression⟩

theorem SharedBuild.addNary_sat [DecidableEq A] [Hashable A] (assignment : A → Bool)
    (state : SharedBuild A) (expression : Expr A) (sat : CNF.Sat (Expr.evaluate assignment) state.formula) :
    CNF.Sat (Expr.evaluate assignment) (state.addNary expression).formula :=
  CNF.sat_append.mpr ⟨sat,nary_local_clauses_sat assignment expression⟩

/-- Compile needed gates, descending directly through associative chains
when they occur inside another gate of the same connective. -/
def visitNary [DecidableEq A] [Hashable A] (state : SharedBuild A) (expression : Expr A)
    (flatten : Option Bool := none) : SharedBuild A :=
  match expression with
  | .or left right =>
    if flatten = some true then visitNary (visitNary state left flatten) right flatten
    else if state.seen.contains expression then state
    else (visitNary (visitNary state left (some true)) right (some true)).addNary expression
  | .and left right =>
    if flatten = some false then visitNary (visitNary state left flatten) right flatten
    else if state.seen.contains expression then state
    else (visitNary (visitNary state left (some false)) right (some false)).addNary expression
  | .not arg =>
    if flatten.isSome then visitNary state arg none
    else if state.seen.contains expression then state
    else (visitNary state arg none).addNary expression
  | .xor left right =>
    if state.seen.contains expression then state
    else (visitNary (visitNary state left none) right none).addNary expression
  | .atom _ | .constant _ =>
    if state.seen.contains expression then state else state.addNary expression

theorem visit_nary_sat [DecidableEq A] [Hashable A] (assignment : A → Bool)
    (state : SharedBuild A) (expression : Expr A) (flatten : Option Bool)
    (sat : CNF.Sat (Expr.evaluate assignment) state.formula) :
    CNF.Sat (Expr.evaluate assignment) (visitNary state expression flatten).formula := by
  induction expression generalizing state flatten with
  | atom a =>
    simp only [visitNary]
    split
    · exact sat
    · exact SharedBuild.addNary_sat assignment _ _ sat
  | constant b =>
    simp only [visitNary]
    split
    · exact sat
    · exact SharedBuild.addNary_sat assignment _ _ sat
  | not arg ih =>
    simp only [visitNary]
    split
    · exact ih _ _ sat
    · split
      · exact sat
      · exact SharedBuild.addNary_sat assignment _ _ (ih _ _ sat)
  | or l r ihL ihR =>
    simp only [visitNary]
    split
    · exact ihR _ _ (ihL _ _ sat)
    · split
      · exact sat
      · exact SharedBuild.addNary_sat assignment _ _ (ihR _ _ (ihL _ _ sat))
  | and l r ihL ihR =>
    simp only [visitNary]
    split
    · exact ihR _ _ (ihL _ _ sat)
    · split
      · exact sat
      · exact SharedBuild.addNary_sat assignment _ _ (ihR _ _ (ihL _ _ sat))
  | xor l r ihL ihR =>
    simp only [visitNary]
    split
    · exact sat
    · exact SharedBuild.addNary_sat assignment _ _ (ihR _ _ (ihL _ _ sat))

def visitNaryLiterals [DecidableEq A] [Hashable A] (state : SharedBuild A)
    (literals : List (ExpressionLiteral A)) : SharedBuild A :=
  literals.foldl (fun s l => visitNary s l.1 none) state

theorem visit_nary_literals_sat [DecidableEq A] [Hashable A] (assignment : A → Bool)
    (state : SharedBuild A) (literals : List (ExpressionLiteral A))
    (sat : CNF.Sat (Expr.evaluate assignment) state.formula) :
    CNF.Sat (Expr.evaluate assignment) (visitNaryLiterals state literals).formula := by
  induction literals generalizing state with
  | nil => exact sat
  | cons head tail ih =>
    change CNF.Sat (Expr.evaluate assignment) (visitNaryLiterals (visitNary state head.1 none) tail).formula
    exact ih _ (visit_nary_sat assignment _ _ _ sat)

def assertNaryClause [DecidableEq A] [Hashable A] (state : SharedBuild A) (e : Expr A) : SharedBuild A :=
  let literals := (disjuncts e).map signedDisjunct
  let extended := visitNaryLiterals state literals
  { extended with formula := extended.formula ++ clause literals }

theorem assert_nary_clause_sat [DecidableEq A] [Hashable A] (assignment : A → Bool)
    (state : SharedBuild A) (e : Expr A) (sat : CNF.Sat (Expr.evaluate assignment) state.formula)
    (value : e.evaluate assignment = true) :
    CNF.Sat (Expr.evaluate assignment) (assertNaryClause state e).formula := by
  apply CNF.sat_append.mpr
  refine ⟨visit_nary_literals_sat assignment _ _ sat,?_⟩
  rw [sat_clause_iff]
  change ((disjuncts e).map signedDisjunct).any (literalValue assignment) = true
  rw [signed_literals_any, disjuncts_evaluate]
  exact value

def assertNaryConjuncts [DecidableEq A] [Hashable A] (state : SharedBuild A)
    (expressions : List (Expr A)) : SharedBuild A :=
  expressions.foldl assertNaryClause state

theorem assert_nary_conjuncts_sat [DecidableEq A] [Hashable A] (assignment : A → Bool)
    (state : SharedBuild A) (expressions : List (Expr A))
    (sat : CNF.Sat (Expr.evaluate assignment) state.formula)
    (values : ∀ e ∈ expressions, e.evaluate assignment = true) :
    CNF.Sat (Expr.evaluate assignment) (assertNaryConjuncts state expressions).formula := by
  induction expressions generalizing state with
  | nil => exact sat
  | cons e tail ih =>
    change CNF.Sat (Expr.evaluate assignment) (assertNaryConjuncts (assertNaryClause state e) tail).formula
    exact ih _ (assert_nary_clause_sat assignment state e sat (values _ (List.mem_cons_self ..)))
      (fun r member => values r (List.mem_cons_of_mem _ member))

def compileNaryAssertions [DecidableEq A] [Hashable A] (assertions : List (Expr A)) : CNF (Expr A) :=
  (assertNaryConjuncts (SharedBuild.empty A) (assertions.flatMap conjuncts)).formula

theorem compile_nary_assertions_sat [DecidableEq A] [Hashable A] (assignment : A → Bool)
    (assertions : List (Expr A)) (values : ∀ e ∈ assertions, e.evaluate assignment = true) :
    CNF.Sat (Expr.evaluate assignment) (compileNaryAssertions assertions) := by
  apply assert_nary_conjuncts_sat assignment _ _ (by simp [SharedBuild.empty])
  intro e member
  obtain ⟨original, belongs, conjunct⟩ := List.mem_flatMap.mp member
  have all : (conjuncts original).all (Expr.evaluate assignment) = true := by
    rw [conjuncts_evaluate]
    exact values original belongs
  exact (List.all_eq_true.mp all) e conjunct

theorem nary_unsat_refutes [DecidableEq A] [Hashable A] (assertions : List (Expr A))
    (unsat : CNF.Unsat (compileNaryAssertions assertions)) :
    ¬ ∃ assignment : A → Bool, ∀ e ∈ assertions, e.evaluate assignment = true := by
  rintro ⟨assignment,values⟩
  have sat := compile_nary_assertions_sat assignment assertions values
  unfold CNF.Sat at sat
  rw [unsat (Expr.evaluate assignment)] at sat
  contradiction

#print axioms nary_unsat_refutes

end AndNet
