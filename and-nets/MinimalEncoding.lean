module

public import NetworkEncoding
public import UnaryNormalization
public import ContextReduction

@[expose] public section

namespace AndNet

/-- Edge-presence expressions evaluated at the actual signed input graph. -/
theorem edge_expr_network (G : Network V) (j i : V) :
    (edgeExpression (j,i)).evaluate (assignmentOfNetwork G) = true ↔ G.positive j i ∨ G.negative j i := by
  rw [edge_expression_iff, assignment_network_inverse]

def positiveAtom (j i : V) : Expr (InputAtom V) := .atom (.pos j i)
def negativeAtom (j i : V) : Expr (InputAtom V) := .atom (.neg j i)

theorem positive_atom_iff (G : Network V) (j i : V) :
    (positiveAtom j i).evaluate (assignmentOfNetwork G) = true ↔ G.positive j i := by
  classical
  simp [positiveAtom, Expr.evaluate, assignmentOfNetwork]

theorem negative_atom_iff (G : Network V) (j i : V) :
    (negativeAtom j i).evaluate (assignmentOfNetwork G) = true ↔ G.negative j i := by
  classical
  simp [negativeAtom, Expr.evaluate, assignmentOfNetwork]

def incomingExpression (vertices : List V) (i : V) : Expr (InputAtom V) :=
  Expr.any (vertices.map fun j => edgeExpression (j,i))

def negativeOutgoingExpression (vertices : List V) (j : V) : Expr (InputAtom V) :=
  Expr.any (vertices.map (negativeAtom j))

def positiveOutgoingExpression (vertices : List V) (j : V) : Expr (InputAtom V) :=
  Expr.any (vertices.map (positiveAtom j))

theorem incoming_expression_iff (G : Network V) (vertices : List V) (complete : ∀ i, i ∈ vertices) (i : V) :
    (incomingExpression vertices i).evaluate (assignmentOfNetwork G) = true ↔ ∃ j, G.positive j i ∨ G.negative j i := by
  simp [incomingExpression, Expr.any_evaluate, List.any_eq_true, edge_expr_network, complete]

theorem negative_outgoing_expression_iff (G : Network V) (vertices : List V) (complete : ∀ i, i ∈ vertices) (j : V) :
    (negativeOutgoingExpression vertices j).evaluate (assignmentOfNetwork G) = true ↔ ∃ i, G.negative j i := by
  simp [negativeOutgoingExpression, Expr.any_evaluate, List.any_eq_true, negative_atom_iff, complete]

theorem positive_outgoing_expression_iff (G : Network V) (vertices : List V) (complete : ∀ i, i ∈ vertices) (j : V) :
    (positiveOutgoingExpression vertices j).evaluate (assignmentOfNetwork G) = true ↔ ∃ i, G.positive j i := by
  simp [positiveOutgoingExpression, Expr.any_evaluate, List.any_eq_true, positive_atom_iff, complete]

/-- At least two distinct incoming source vertices. -/
def twoInputsExpression [DecidableEq V] (vertices : List V) (i : V) : Expr (InputAtom V) :=
  Expr.any (vertices.flatMap fun j => vertices.map fun k =>
    Expr.and (.constant (decide (j ≠ k))) (.and (edgeExpression (j,i)) (edgeExpression (k,i))))

theorem two_inputs_expression_iff [DecidableEq V] (G : Network V) (vertices : List V)
    (complete : ∀ i, i ∈ vertices) (i : V) :
    (twoInputsExpression vertices i).evaluate (assignmentOfNetwork G) = true ↔
      ∃ j k, j ≠ k ∧ (G.positive j i ∨ G.negative j i) ∧ (G.positive k i ∨ G.negative k i) := by
  simp [twoInputsExpression, Expr.any_evaluate, List.any_eq_true, Expr.evaluate,
    edge_expr_network, complete]

/-- With disjoint input signs, a nonempty row with no two distinct input
    vertices is necessarily unary. -/
theorem unary_of_single_input (G : Network V) (i : V)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (nonempty : ∃ j, G.positive j i ∨ G.negative j i)
    (noTwo : ¬ ∃ j k, j ≠ k ∧ (G.positive j i ∨ G.negative j i) ∧ (G.positive k i ∨ G.negative k i)) :
    ∃ j s, UnaryRow G i j s := by
  classical
  obtain ⟨j, edge⟩ := nonempty
  have same : ∀ k, G.positive k i ∨ G.negative k i → k = j := by
    intro k present
    by_cases eq : k = j
    · exact eq
    · exact False.elim (noTwo ⟨k,j,eq,present,edge⟩)
  rcases edge with positive | negative
  · refine ⟨j, false, ?_, ?_⟩
    · intro k
      exact ⟨fun p => ⟨same k (Or.inl p), rfl⟩, fun ⟨eq,_⟩ => eq ▸ positive⟩
    · intro k
      constructor
      · intro n
        have eq := same k (Or.inr n)
        subst k
        exact False.elim (disjoint j i positive n)
      · intro h
        exact False.elim (Bool.noConfusion h.2)
  · refine ⟨j, true, ?_, ?_⟩
    · intro k
      constructor
      · intro p
        have eq := same k (Or.inl p)
        subst k
        exact False.elim (disjoint j i p negative)
      · intro h
        exact False.elim (Bool.noConfusion h.2)
    · intro k
      exact ⟨fun n => ⟨same k (Or.inr n), rfl⟩, fun ⟨eq,_⟩ => eq ▸ negative⟩

def unaryOutgoingExpression [DecidableEq V] (vertices : List V) (i : V) : Expr (InputAtom V) :=
  .or (twoInputsExpression vertices i) (positiveOutgoingExpression vertices i)

def normalizedUnaryExpression [DecidableEq V] (vertices : List V) (j i : V) : Expr (InputAtom V) :=
  .or (.not (negativeAtom j i)) (twoInputsExpression vertices i)

theorem unary_outgoing_valid (G : Network (Fin n)) (conditions : FiniteMinimalConditions G)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b) (i : Fin n) :
    (unaryOutgoingExpression (List.finRange n) i).evaluate (assignmentOfNetwork G) = true := by
  classical
  simp only [unaryOutgoingExpression, Expr.evaluate, Bool.or_eq_true,
    two_inputs_expression_iff G _ List.mem_finRange, positive_outgoing_expression_iff G _ List.mem_finRange]
  by_cases two : ∃ j k, j ≠ k ∧ (G.positive j i ∨ G.negative j i) ∧ (G.positive k i ∨ G.negative k i)
  · exact Or.inl two
  · right
    obtain ⟨j, s, row⟩ := unary_of_single_input G i disjoint (conditions.nonemptyInputs i) two
    have ne : j ≠ i := by
      intro eq
      subst j
      cases s
      · exact conditions.noPositiveLoop i ((row.1 i).mpr ⟨rfl, rfl⟩)
      · exact conditions.noNegativeLoop i ((row.2 i).mpr ⟨rfl, rfl⟩)
    exact conditions.unaryPositiveOutgoing i ⟨j, ne⟩ s row.1 row.2

theorem normalized_unary_valid (G : Network (Fin n)) (conditions : FiniteMinimalConditions G)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (normalized : ∀ i j s, UnaryRow G i j s → s = false) (j i : Fin n) :
    (normalizedUnaryExpression (List.finRange n) j i).evaluate (assignmentOfNetwork G) = true := by
  classical
  simp only [normalizedUnaryExpression, Expr.evaluate, Bool.or_eq_true,
    two_inputs_expression_iff G _ List.mem_finRange]
  by_cases negative : G.negative j i
  · right
    by_cases two : ∃ a b, a ≠ b ∧ (G.positive a i ∨ G.negative a i) ∧ (G.positive b i ∨ G.negative b i)
    · exact two
    · exfalso
      obtain ⟨k, s, row⟩ := unary_of_single_input G i disjoint (conditions.nonemptyInputs i) two
      have sign := normalized i k s row
      exact Bool.noConfusion (sign.symm.trans ((row.2 j).mp negative).2)
  · left
    have value : (negativeAtom j i).evaluate (assignmentOfNetwork G) = false :=
      Bool.eq_false_iff.mpr (fun h => negative ((negative_atom_iff G j i).mp h))
    simp [value]

/-- A pair of rows is compatible when neither demands the opposite literal
    from the same input vertex. -/
def compatibleExpression (vertices : List V) (v i : V) : Expr (InputAtom V) :=
  Expr.all (vertices.map fun j => .not (.or
    (.and (positiveAtom j v) (negativeAtom j i))
    (.and (negativeAtom j v) (positiveAtom j i))))

theorem compatible_expression_iff (G : Network V) (vertices : List V) (complete : ∀ j, j ∈ vertices) (v i : V) :
    (compatibleExpression vertices v i).evaluate (assignmentOfNetwork G) = true ↔
      ∀ j, ¬ (G.positive j v ∧ G.negative j i) ∧ ¬ (G.negative j v ∧ G.positive j i) := by
  classical
  simp only [compatibleExpression, Expr.all_evaluate, List.all_map, List.all_eq_true, Function.comp_apply, Expr.evaluate]
  have perInput (j : V) : (!( (positiveAtom j v).evaluate (assignmentOfNetwork G) &&
      (negativeAtom j i).evaluate (assignmentOfNetwork G) ||
      (negativeAtom j v).evaluate (assignmentOfNetwork G) &&
      (positiveAtom j i).evaluate (assignmentOfNetwork G))) = true ↔
      ¬ (G.positive j v ∧ G.negative j i) ∧ ¬ (G.negative j v ∧ G.positive j i) := by
    cases a : (positiveAtom j v).evaluate (assignmentOfNetwork G) <;>
      cases b : (negativeAtom j i).evaluate (assignmentOfNetwork G) <;>
      cases c : (negativeAtom j v).evaluate (assignmentOfNetwork G) <;>
      cases d : (positiveAtom j i).evaluate (assignmentOfNetwork G) <;>
      simp [← positive_atom_iff G, ← negative_atom_iff G, a,b,c,d]
  constructor
  · intro h j
    exact (perInput j).mp (h j (complete j))
  · intro h j _
    exact (perInput j).mpr (h j)

def omittedExpression (v i j : V) : Expr (InputAtom V) :=
  .and (edgeExpression (j,v)) (.not (edgeExpression (j,i)))

theorem omitted_expression_iff (G : Network V) (v i j : V) :
    (omittedExpression v i j).evaluate (assignmentOfNetwork G) = true ↔
      (G.positive j v ∨ G.negative j v) ∧ ¬ (G.positive j i ∨ G.negative j i) := by
  simp only [omittedExpression, Expr.evaluate, Bool.and_eq_true, edge_expr_network]
  cases h : (edgeExpression (j,i)).evaluate (assignmentOfNetwork G) <;>
    simp [← edge_expr_network G j i, h]

def twoOmittedExpression [DecidableEq V] (vertices : List V) (v i : V) : Expr (InputAtom V) :=
  Expr.any (vertices.flatMap fun j => vertices.map fun k => .and (.constant (decide (j ≠ k)))
    (.and (omittedExpression v i j) (omittedExpression v i k)))

theorem two_omitted_expression_iff [DecidableEq V] (G : Network V) (vertices : List V)
    (complete : ∀ i, i ∈ vertices) (v i : V) :
    (twoOmittedExpression vertices v i).evaluate (assignmentOfNetwork G) = true ↔
      ∃ j k, j ≠ k ∧ (G.positive j v ∨ G.negative j v) ∧ ¬ (G.positive j i ∨ G.negative j i) ∧
        (G.positive k v ∨ G.negative k v) ∧ ¬ (G.positive k i ∨ G.negative k i) := by
  simp [twoOmittedExpression, Expr.any_evaluate, List.any_eq_true, Expr.evaluate,
    omitted_expression_iff, complete, and_assoc]

def contextExpression [DecidableEq V] (vertices : List V) (v : V) : Expr (InputAtom V) :=
  .or (positiveOutgoingExpression vertices v) (Expr.any (vertices.map fun i =>
    .and (negativeAtom v i) (.and (compatibleExpression vertices v i) (twoOmittedExpression vertices v i))))

theorem context_expression_valid (G : Network (Fin n)) (conditions : FiniteMinimalConditions G)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) (v : Fin n) :
    (contextExpression (List.finRange n) v).evaluate (assignmentOfNetwork G) = true := by
  classical
  simp only [contextExpression, Expr.evaluate, Bool.or_eq_true,
    positive_outgoing_expression_iff G _ List.mem_finRange, Expr.any_evaluate, List.any_eq_true,
    List.mem_map, List.mem_finRange, true_and]
  by_cases pos : ∃ i, G.positive v i
  · exact Or.inl pos
  · right
    have noPositive : ∀ i, ¬ G.positive v i := fun i edge => pos ⟨i,edge⟩
    obtain ⟨i,j,k,_,ne,edge,compatible,jInput,jOmit,kInput,kOmit⟩ :=
      minimal_context_two_missing_vertices G v disjoint noPositive (conditions.noNegativeLoop v)
        noCycle noFixed (smaller_dimensions_imply_proper_subtypes n smaller)
    refine ⟨_, ⟨i, rfl⟩, ?_⟩
    simp only [Expr.evaluate, Bool.and_eq_true, negative_atom_iff,
      compatible_expression_iff G _ List.mem_finRange, two_omitted_expression_iff G _ List.mem_finRange]
    exact ⟨edge, compatible, j,k,ne,jInput,jOmit,kInput,kOmit⟩

/-- For each nonempty proper vertex subset the global graph has at least one
    directed edge leaving it. Trivial subsets require no clause. -/
def cutExpression (vertices : List V) (state : V → Bool) : Expr (InputAtom V) :=
  if vertices.any state && vertices.any (fun i => !state i) then
    Expr.any (vertices.flatMap fun j => vertices.map fun i =>
      .and (.constant (state j && !state i)) (edgeExpression (j,i)))
  else .constant true

theorem cut_expression_valid (G : Network (Fin n)) (conditions : FiniteMinimalConditions G) (state : Fin n → Bool) :
    (cutExpression (List.finRange n) state).evaluate (assignmentOfNetwork G) = true := by
  classical
  unfold cutExpression
  split
  · rename_i proper
    simp only [Bool.and_eq_true] at proper
    obtain ⟨someIn, someOut⟩ := proper
    obtain ⟨u, _, uIn⟩ := List.any_eq_true.mp someIn
    obtain ⟨v, _, vOut⟩ := List.any_eq_true.mp someOut
    have ⟨j,i,jIn,iOut,edge⟩ := conditions.outgoingToComplement (fun i => state i = true)
      ⟨u,uIn⟩ ⟨v,by simpa using vOut⟩
    simp only [Expr.any_evaluate, List.any_eq_true, List.mem_flatMap, List.mem_map,
      List.mem_finRange, true_and]
    refine ⟨_, ⟨j,i,rfl⟩, ?_⟩
    simp [Expr.evaluate, edge_expr_network, jIn, iOut, edge]
  · rfl

/-- Bounded positive reachability, sufficient to express the positive
    ancestor restrictions without introducing arbitrary semantic atoms. -/
def positiveReachExpression [DecidableEq V] (vertices : List V) : Nat → V → V → Expr (InputAtom V)
  | 0, a, b => .constant (decide (a = b))
  | fuel+1, a, b => .or (.constant (decide (a = b))) (Expr.any (vertices.map fun k =>
      .and (positiveAtom a k) (positiveReachExpression vertices fuel k b)))

theorem positiveReach_expression_sound [DecidableEq V] (G : Network V) (vertices : List V)
    (fuel : Nat) (a b : V)
    (holds : (positiveReachExpression vertices fuel a b).evaluate (assignmentOfNetwork G) = true) :
    Reach G.positive a b := by
  induction fuel generalizing a b with
  | zero =>
    simp [positiveReachExpression, Expr.evaluate] at holds
    subst a
    exact Reach.refl b
  | succ fuel ih =>
    simp only [positiveReachExpression, Expr.evaluate, Bool.or_eq_true, decide_eq_true_eq,
      Expr.any_evaluate, List.any_eq_true, List.mem_map] at holds
    rcases holds with eq | ⟨expression, ⟨k,_,eq⟩, value⟩
    · subst a
      exact Reach.refl b
    · subst expression
      simp only [Expr.evaluate, Bool.and_eq_true, positive_atom_iff] at value
      exact Reach.cons value.1 (ih k b value.2)

def positiveClosureExpression [DecidableEq V] (vertices : List V) (fuel : Nat) (v j k : V) : Expr (InputAtom V) :=
  .not (.and (positiveReachExpression vertices fuel j v)
    (.and (positiveReachExpression vertices fuel k v) (negativeAtom k j)))

theorem positive_closure_expression_valid (G : Network (Fin n)) (conditions : FiniteMinimalConditions G)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (fuel : Nat) (v j k : Fin n) :
    (positiveClosureExpression (List.finRange n) fuel v j k).evaluate (assignmentOfNetwork G) = true := by
  classical
  have localNoCycle : NoNegativeCycle G := by
    intro x start vertices distinct cycle
    exact no_local_negative_walk_of_derivative G noCycle disjoint x start cycle.unmarked
  unfold positiveClosureExpression
  simp only [Expr.evaluate]
  have falseValue : ((positiveReachExpression (List.finRange n) fuel j v).evaluate (assignmentOfNetwork G) &&
      ((positiveReachExpression (List.finRange n) fuel k v).evaluate (assignmentOfNetwork G) &&
      (negativeAtom k j).evaluate (assignmentOfNetwork G))) = false := by
    apply Bool.eq_false_iff.mpr
    intro both
    simp only [Bool.and_eq_true, negative_atom_iff] at both
    obtain ⟨first, second, edge⟩ := both
    exact positive_closure_of_no_negative_cycle G v k j conditions.zeroFaces noFixed localNoCycle
      (positiveReach_expression_sound G _ fuel k v second) (positiveReach_expression_sound G _ fuel j v first) edge
  rw [falseValue]
  rfl

/-- The structural assertions justified by the finite minimality theorems. -/
def vertexExpressions [DecidableEq V] (vertices : List V) (i : V) : List (Expr (InputAtom V)) :=
  [.not (positiveAtom i i), .not (negativeAtom i i), incomingExpression vertices i,
    negativeOutgoingExpression vertices i, unaryOutgoingExpression vertices i, contextExpression vertices i]

def minimalAssertions [DecidableEq V] (vertices : List V) (states : List (V → Bool))
    (cycles : List (V × List V)) (fuel : Nat) : List (Expr (InputAtom V)) :=
  baseAssertions vertices states cycles ++ vertices.flatMap (vertexExpressions vertices) ++
    vertices.flatMap (fun i => vertices.map (fun j => normalizedUnaryExpression vertices j i)) ++
    states.map (cutExpression vertices) ++
    vertices.flatMap (fun v => vertices.flatMap (fun j => vertices.map (positiveClosureExpression vertices fuel v j)))

theorem vertex_expressions_valid (G : Network (Fin n)) (conditions : FiniteMinimalConditions G)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x)
    (i : Fin n) : ∀ e ∈ vertexExpressions (List.finRange n) i, e.evaluate (assignmentOfNetwork G) = true := by
  intro e member
  simp only [vertexExpressions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with eq | eq | eq | eq | eq | eq
  · subst e
    have absent : (positiveAtom i i).evaluate (assignmentOfNetwork G) = false := Bool.eq_false_iff.mpr
      (fun h => conditions.noPositiveLoop i ((positive_atom_iff G i i).mp h))
    simp [Expr.evaluate, absent]
  · subst e
    have absent : (negativeAtom i i).evaluate (assignmentOfNetwork G) = false := Bool.eq_false_iff.mpr
      (fun h => conditions.noNegativeLoop i ((negative_atom_iff G i i).mp h))
    simp [Expr.evaluate, absent]
  · subst e
    exact (incoming_expression_iff G _ List.mem_finRange i).mpr (conditions.nonemptyInputs i)
  · subst e
    exact (negative_outgoing_expression_iff G _ List.mem_finRange i).mpr (conditions.negativeOutgoing i)
  · subst e
    exact unary_outgoing_valid G conditions disjoint i
  · subst e
    exact context_expression_valid G conditions disjoint noCycle noFixed smaller i

/-- Every normalized, finite minimal counterexample satisfies the complete
    list of structural and tested-cycle expressions of the reduced formula. -/
theorem minimal_assertions_valid (G : Network (Fin n))
    (states : List (Fin n → Bool)) (cycles : List (Fin n × List (Fin n))) (fuel : Nat)
    (validCycles : ∀ c ∈ cycles, c.2.Nodup ∧ c.2.headD c.1 = c.1)
    (conditions : FiniteMinimalConditions G)
    (normalized : ∀ i j s, UnaryRow G i j s → s = false)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    ∀ e ∈ minimalAssertions (List.finRange n) states cycles fuel, e.evaluate (assignmentOfNetwork G) = true := by
  intro e member
  simp only [minimalAssertions, List.mem_append] at member
  rcases member with (((base | vertex) | unary) | cut) | closure
  · exact base_assertions_satisfied G (List.finRange n) states cycles List.mem_finRange validCycles disjoint noCycle noFixed e base
  · obtain ⟨i,_,member⟩ := List.mem_flatMap.mp vertex
    exact vertex_expressions_valid G conditions disjoint noCycle noFixed smaller i e member
  · obtain ⟨i,_,member⟩ := List.mem_flatMap.mp unary
    obtain ⟨j,_,eq⟩ := List.mem_map.mp member
    subst e
    exact normalized_unary_valid G conditions disjoint normalized j i
  · obtain ⟨state,_,eq⟩ := List.mem_map.mp cut
    subst e
    exact cut_expression_valid G conditions state
  · obtain ⟨v,_,member⟩ := List.mem_flatMap.mp closure
    obtain ⟨j,_,member'⟩ := List.mem_flatMap.mp member
    obtain ⟨k,_,eq⟩ := List.mem_map.mp member'
    subst e
    exact positive_closure_expression_valid G conditions disjoint noCycle noFixed fuel v j k

/-- The directly compiled minimum-counterexample formula, proved sound
    without choosing an internally local cycle or applying relabeling. -/
def minimalFormula (n : Nat) (states : List (Fin n → Bool)) (cycles : List (Fin n × List (Fin n)))
    (fuel : Nat) : Std.Sat.CNF (Expr (InputAtom (Fin n))) :=
  compileAssertions (minimalAssertions (List.finRange n) states cycles fuel)

theorem minimal_formula_sound_with_extra (n : Nat) (states : List (Fin n → Bool))
    (cycles : List (Fin n × List (Fin n))) (fuel : Nat)
    (validCycles : ∀ c ∈ cycles, c.2.Nodup ∧ c.2.headD c.1 = c.1)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x)
    (extra : List (Expr (InputAtom (Fin n))))
    (validExtra : ∀ H : Network (Fin n), NoDerivativeNegativeCycle H →
      ∀ e ∈ extra, e.evaluate (assignmentOfNetwork H) = true)
    (unsat : (compileAssertions (minimalAssertions (List.finRange n) states cycles fuel ++ extra)).Unsat)
    (G : Network (Fin n))
    (noCycle : NoDerivativeNegativeCycle G) : ∃ x, fixed G x := by
  classical
  apply finite_fixed_of_disjoint n smaller _ G noCycle
  intro G' disjoint noCycle'
  by_cases found : ∃ x, fixed G' x
  · exact found
  · have noFixed' : ∀ x, ¬ fixed G' x := fun x h => found ⟨x,h⟩
    have conditions := finite_minimal_conditions G' disjoint noCycle' noFixed' smaller
    obtain ⟨H, hDisjoint, hNoCycle, hNoFixed, normalized⟩ := normalized_minimum_counterexample G' conditions disjoint noCycle' noFixed'
    have hConditions := finite_minimal_conditions H hDisjoint hNoCycle hNoFixed smaller
    have satisfied := minimal_assertions_valid H states cycles fuel validCycles hConditions normalized hDisjoint hNoCycle hNoFixed smaller
    have allSatisfied : ∀ e ∈ minimalAssertions (List.finRange n) states cycles fuel ++ extra,
        e.evaluate (assignmentOfNetwork H) = true := by
      intro e member
      rcases List.mem_append.mp member with basic | additional
      · exact satisfied e basic
      · exact validExtra H hNoCycle e additional
    exact False.elim (unsat_compilation_refutes _ unsat ⟨_,allSatisfied⟩)


theorem minimal_formula_sound (n : Nat) (states : List (Fin n → Bool))
    (cycles : List (Fin n × List (Fin n))) (fuel : Nat)
    (validCycles : ∀ c ∈ cycles, c.2.Nodup ∧ c.2.headD c.1 = c.1)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x)
    (unsat : (minimalFormula n states cycles fuel).Unsat) (G : Network (Fin n))
    (noCycle : NoDerivativeNegativeCycle G) : ∃ x, fixed G x := by
  apply minimal_formula_sound_with_extra n states cycles fuel validCycles smaller []
    (fun _ _ _ member => False.elim (List.not_mem_nil member)) _ G noCycle
  simpa [minimalFormula] using unsat

#print axioms minimal_formula_sound
#print axioms positive_closure_expression_valid
#print axioms context_expression_valid
#print axioms cut_expression_valid
#print axioms unary_outgoing_valid
#print axioms normalized_unary_valid

end AndNet
