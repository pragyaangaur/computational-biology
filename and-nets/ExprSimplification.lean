module

public import CircuitEncoding

@[expose] public section

namespace AndNet

def Expr.foldNot : Expr A → Expr A
  | .constant b => .constant (!b)
  | .not arg => arg
  | arg => .not arg

def Expr.foldAnd : Expr A → Expr A → Expr A
  | .constant false, _ => .constant false
  | _, .constant false => .constant false
  | .constant true, r => r
  | l, .constant true => l
  | l, r => .and l r

def Expr.foldOr : Expr A → Expr A → Expr A
  | .constant true, _ => .constant true
  | _, .constant true => .constant true
  | .constant false, r => r
  | l, .constant false => l
  | l, r => .or l r

def Expr.foldXor : Expr A → Expr A → Expr A
  | .constant false, r => r
  | l, .constant false => l
  | .constant true, r => r.foldNot
  | l, .constant true => l.foldNot
  | l, r => .xor l r

theorem Expr.foldNot_eval (assignment : A → Bool) (arg : Expr A) :
    arg.foldNot.evaluate assignment = !arg.evaluate assignment := by
  cases arg <;> simp [Expr.foldNot,Expr.evaluate]

theorem Expr.foldAnd_eval (assignment : A → Bool) (l r : Expr A) :
    (l.foldAnd r).evaluate assignment = (l.evaluate assignment && r.evaluate assignment) := by
  cases l <;> cases r <;> simp [Expr.foldAnd,Expr.evaluate] <;> split <;> simp_all [Expr.evaluate]

theorem Expr.foldOr_eval (assignment : A → Bool) (l r : Expr A) :
    (l.foldOr r).evaluate assignment = (l.evaluate assignment || r.evaluate assignment) := by
  cases l <;> cases r <;> simp [Expr.foldOr,Expr.evaluate] <;> split <;> simp_all [Expr.evaluate]

theorem Expr.foldXor_eval (assignment : A → Bool) (l r : Expr A) :
    (l.foldXor r).evaluate assignment = (l.evaluate assignment ^^ r.evaluate assignment) := by
  cases l <;> cases r <;> simp [Expr.foldXor,Expr.evaluate] <;> split <;> simp_all [Expr.evaluate,Expr.foldNot_eval]

/-- Fold literals known from a canonical network labeling before constructing
the shared Tseitin circuit. No auxiliary SAT truth assignment is assumed. -/
def Expr.simplifyWith (known : A → Option Bool) : Expr A → Expr A
  | .atom a => match known a with
    | some value => .constant value
    | none => .atom a
  | .constant b => .constant b
  | .not arg => (arg.simplifyWith known).foldNot
  | .and l r => (l.simplifyWith known).foldAnd (r.simplifyWith known)
  | .or l r => (l.simplifyWith known).foldOr (r.simplifyWith known)
  | .xor l r => (l.simplifyWith known).foldXor (r.simplifyWith known)

theorem Expr.simplify_with_eval (known : A → Option Bool) (assignment : A → Bool)
    (valid : ∀ a value, known a = some value → assignment a = value) (e : Expr A) :
    (e.simplifyWith known).evaluate assignment = e.evaluate assignment := by
  induction e with
  | atom a =>
    simp only [Expr.simplifyWith,Expr.evaluate]
    split
    · rename_i value found
      exact (valid a value found).symm
    · rfl
  | constant b => rfl
  | not arg ih => simp [Expr.simplifyWith,Expr.evaluate,Expr.foldNot_eval,ih]
  | and l r ihL ihR => simp [Expr.simplifyWith,Expr.evaluate,Expr.foldAnd_eval,ihL,ihR]
  | or l r ihL ihR => simp [Expr.simplifyWith,Expr.evaluate,Expr.foldOr_eval,ihL,ihR]
  | xor l r ihL ihR => simp [Expr.simplifyWith,Expr.evaluate,Expr.foldXor_eval,ihL,ihR]

#print axioms Expr.simplify_with_eval

end AndNet
