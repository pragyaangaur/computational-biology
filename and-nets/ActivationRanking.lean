module

public import FaceRanking

@[expose] public section

namespace AndNet

/-- Activate precisely the positive inputs of a chosen row, except for one
optional predecessor. Unlike a fixed Boolean word, this state may depend on
the graph, so the ranking variables are indexed by the chosen row. -/
def activationStateExpr (data : Fin n × Option (Fin n)) (i : Fin n) : Expr (InputAtom (Fin n)) :=
  if data.2 = some i then .constant false else positiveAtom i data.1

theorem activation_state_iff (G : Network (Fin n)) (data : Fin n × Option (Fin n)) (i : Fin n) :
    (activationStateExpr data i).evaluate (assignmentOfNetwork G) = true ↔ activationState G data i := by
  classical
  by_cases omitted : data.2 = some i
  · simp [activationStateExpr,activationState,omitted,Expr.evaluate]
  · simp [activationStateExpr,activationState,omitted,positive_atom_iff]

def activationRankAtom (data : V × Option V) (bound : Nat) (i : V) (threshold : Nat) :
    Expr (InputAtom V) := .atom (.activationRank data bound i threshold)

def activationColorAtom (data : V × Option V) (bound : Nat) (i : V) :
    Expr (InputAtom V) := .atom (.activationColor data bound i)

theorem activation_rank_iff (G : Network V) (data : V × Option V) (bound : Nat) (i : V) (threshold : Nat) :
    (activationRankAtom data bound i threshold).evaluate (assignmentOfNetwork G) = true ↔
      (selectedActivationRanking G data bound).1 i ≤ threshold := by
  classical
  simp [activationRankAtom, Expr.evaluate, assignmentOfNetwork]

theorem activation_color_value (G : Network V) (data : V × Option V) (bound : Nat) (i : V) :
    (activationColorAtom data bound i).evaluate (assignmentOfNetwork G) =
      (selectedActivationRanking G data bound).2 i := by
  classical
  rfl

theorem selected_activation_ranking_valid (G : Network (Fin n)) (data : Fin n × Option (Fin n))
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) :
    RankColor (positiveLocal G (activationState G data)) (negativeLocal G (activationState G data))
      n (selectedActivationRanking G data n).1 (selectedActivationRanking G data n).2 := by
  unfold selectedActivationRanking
  apply Classical.epsilon_spec (p := fun labeling : (Fin n → Nat) × (Fin n → Bool) =>
    RankColor (positiveLocal G (activationState G data)) (negativeLocal G (activationState G data))
      n labeling.1 labeling.2)
  obtain ⟨rank,color,valid⟩ := rank_color_exists (positiveLocal G (activationState G data))
    (negativeLocal G (activationState G data))
    (no_local_negative_walk_of_derivative G noCycle disjoint (activationState G data))
  exact ⟨(rank,color),valid⟩

def activationLocalRequirements (n : Nat) (data : Fin n × Option (Fin n)) (j i : Fin n) :
    Expr (InputAtom (Fin n)) := localRequirementsExpr n (activationStateExpr data) j i

theorem activation_local_requirements_iff (G : Network (Fin n)) (data : Fin n × Option (Fin n))
    (j i : Fin n) :
    (activationLocalRequirements n data j i).evaluate (assignmentOfNetwork G) = true ↔
      LocalRequirements G (activationState G data) j i :=
  local_requirements_expr_iff G (activationState G data) (activationStateExpr data) (activation_state_iff G data) j i

def activationActive (n : Nat) (data : Fin n × Option (Fin n)) (j i : Fin n) (negative : Bool) :
    Expr (InputAtom (Fin n)) :=
  .and (if negative then negativeAtom j i else positiveAtom j i) (activationLocalRequirements n data j i)

theorem activation_active_iff (G : Network (Fin n)) (data : Fin n × Option (Fin n))
    (j i : Fin n) (negative : Bool) :
    (activationActive n data j i negative).evaluate (assignmentOfNetwork G) = true ↔
      (if negative then negativeLocal G (activationState G data) j i else positiveLocal G (activationState G data) j i) := by
  cases negative <;>
    simp [activationActive,Expr.evaluate,positive_atom_iff,negative_atom_iff,activation_local_requirements_iff,
      LocalRequirements,positiveLocal,negativeLocal]

def activationRankingAssertions (n : Nat) (data : Fin n × Option (Fin n)) : List (Expr (InputAtom (Fin n))) :=
  graphRankingAssertions n (activationActive n data) (activationRankAtom data n) (activationColorAtom data n)

theorem activation_ranking_assertions_valid (G : Network (Fin n)) (data : Fin n × Option (Fin n))
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b) (noCycle : NoDerivativeNegativeCycle G) :
    ∀ e ∈ activationRankingAssertions n data, e.evaluate (assignmentOfNetwork G) = true :=
  graph_ranking_assertions_valid (assignmentOfNetwork G) (positiveLocal G (activationState G data))
    (negativeLocal G (activationState G data)) (selectedActivationRanking G data n).1 (selectedActivationRanking G data n).2
    (activationActive n data) (activationRankAtom data n) (activationColorAtom data n)
    (activation_active_iff G data) (activation_rank_iff G data n) (activation_color_value G data n)
    (selected_activation_ranking_valid G data disjoint noCycle)

/-- For a high-root-count case, these are the natural localization states
of every row with positive inputs, with each possible positive predecessor
omitted in turn. The all-inputs state is included as well. -/
def rootActivationAssertions (n roots : Nat) : List (Expr (InputAtom (Fin n))) :=
  ((List.finRange n).filter fun i => roots ≤ i.val).flatMap fun i =>
    (none :: (((List.finRange n).filter fun j => j.val < i.val).map some)).flatMap fun omitted =>
      activationRankingAssertions n (i,omitted)

theorem root_activation_assertions_valid (G : Network (Fin n)) (roots : Nat)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b) (noCycle : NoDerivativeNegativeCycle G) :
    ∀ e ∈ rootActivationAssertions n roots, e.evaluate (assignmentOfNetwork G) = true := by
  intro e member
  obtain ⟨i,_,rest⟩ := List.mem_flatMap.mp member
  obtain ⟨omitted,_,found⟩ := List.mem_flatMap.mp rest
  exact activation_ranking_assertions_valid G (i,omitted) disjoint noCycle e found

/-- The union of positive requirements imposed by several target rows. -/
def unionStateExpr (data : List (Fin n × Option (Fin n))) (i : Fin n) : Expr (InputAtom (Fin n)) :=
  Expr.any (data.map fun key => activationStateExpr key i)

theorem union_state_iff (G : Network (Fin n)) (data : List (Fin n × Option (Fin n))) (i : Fin n) :
    (unionStateExpr data i).evaluate (assignmentOfNetwork G) = true ↔ unionActivationState G data i := by
  simp [unionStateExpr,unionActivationState,Expr.any_evaluate,List.any_eq_true,activation_state_iff]

def unionRankAtom (data : List (V × Option V)) (bound : Nat) (i : V) (threshold : Nat) :
    Expr (InputAtom V) := .atom (.unionRank data bound i threshold)

def unionColorAtom (data : List (V × Option V)) (bound : Nat) (i : V) :
    Expr (InputAtom V) := .atom (.unionColor data bound i)

theorem union_rank_iff (G : Network V) (data : List (V × Option V)) (bound : Nat) (i : V) (threshold : Nat) :
    (unionRankAtom data bound i threshold).evaluate (assignmentOfNetwork G) = true ↔
      (selectedUnionRanking G data bound).1 i ≤ threshold := by
  classical
  simp [unionRankAtom, Expr.evaluate, assignmentOfNetwork]

theorem union_color_value (G : Network V) (data : List (V × Option V)) (bound : Nat) (i : V) :
    (unionColorAtom data bound i).evaluate (assignmentOfNetwork G) =
      (selectedUnionRanking G data bound).2 i := by
  classical
  rfl

theorem selected_union_ranking_valid (G : Network (Fin n)) (data : List (Fin n × Option (Fin n)))
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) :
    RankColor (positiveLocal G (unionActivationState G data)) (negativeLocal G (unionActivationState G data))
      n (selectedUnionRanking G data n).1 (selectedUnionRanking G data n).2 := by
  unfold selectedUnionRanking
  apply Classical.epsilon_spec (p := fun labeling : (Fin n → Nat) × (Fin n → Bool) =>
    RankColor (positiveLocal G (unionActivationState G data)) (negativeLocal G (unionActivationState G data))
      n labeling.1 labeling.2)
  obtain ⟨rank,color,valid⟩ := rank_color_exists (positiveLocal G (unionActivationState G data))
    (negativeLocal G (unionActivationState G data))
    (no_local_negative_walk_of_derivative G noCycle disjoint (unionActivationState G data))
  exact ⟨(rank,color),valid⟩

def unionLocalRequirements (n : Nat) (data : List (Fin n × Option (Fin n))) (j i : Fin n) :
    Expr (InputAtom (Fin n)) := localRequirementsExpr n (unionStateExpr data) j i

theorem union_local_requirements_iff (G : Network (Fin n)) (data : List (Fin n × Option (Fin n)))
    (j i : Fin n) :
    (unionLocalRequirements n data j i).evaluate (assignmentOfNetwork G) = true ↔
      LocalRequirements G (unionActivationState G data) j i :=
  local_requirements_expr_iff G (unionActivationState G data) (unionStateExpr data) (union_state_iff G data) j i

def unionActive (n : Nat) (data : List (Fin n × Option (Fin n))) (j i : Fin n) (negative : Bool) :
    Expr (InputAtom (Fin n)) :=
  .and (if negative then negativeAtom j i else positiveAtom j i) (unionLocalRequirements n data j i)

theorem union_active_iff (G : Network (Fin n)) (data : List (Fin n × Option (Fin n)))
    (j i : Fin n) (negative : Bool) :
    (unionActive n data j i negative).evaluate (assignmentOfNetwork G) = true ↔
      (if negative then negativeLocal G (unionActivationState G data) j i else positiveLocal G (unionActivationState G data) j i) := by
  cases negative <;>
    simp [unionActive,Expr.evaluate,positive_atom_iff,negative_atom_iff,union_local_requirements_iff,
      LocalRequirements,positiveLocal,negativeLocal]

def unionRankingAssertions (n : Nat) (data : List (Fin n × Option (Fin n))) : List (Expr (InputAtom (Fin n))) :=
  graphRankingAssertions n (unionActive n data) (unionRankAtom data n) (unionColorAtom data n)

theorem union_ranking_assertions_valid (G : Network (Fin n)) (data : List (Fin n × Option (Fin n)))
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b) (noCycle : NoDerivativeNegativeCycle G) :
    ∀ e ∈ unionRankingAssertions n data, e.evaluate (assignmentOfNetwork G) = true :=
  graph_ranking_assertions_valid (assignmentOfNetwork G) (positiveLocal G (unionActivationState G data))
    (negativeLocal G (unionActivationState G data)) (selectedUnionRanking G data n).1 (selectedUnionRanking G data n).2
    (unionActive n data) (unionRankAtom data n) (unionColorAtom data n)
    (union_active_iff G data) (union_rank_iff G data n) (union_color_value G data n)
    (selected_union_ranking_valid G data disjoint noCycle)

/-- At zero and at every union of the positive requirements of two
nonroot rows, checking the complete local graph excludes long cycles that
may need simultaneous activation of both rows. -/
def rootUnionAssertions (n roots : Nat) : List (Expr (InputAtom (Fin n))) :=
  unionRankingAssertions n [] ++
    ((List.finRange n).filter fun i => roots ≤ i.val).flatMap fun i =>
      ((List.finRange n).filter fun j => i.val < j.val).flatMap fun j =>
        (none :: (((List.finRange n).filter fun a => a.val < i.val).map some)).flatMap fun omitI =>
          (none :: (((List.finRange n).filter fun b => b.val < j.val).map some)).flatMap fun omitJ =>
            unionRankingAssertions n [(i,omitI),(j,omitJ)]

theorem root_union_assertions_valid (G : Network (Fin n)) (roots : Nat)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b) (noCycle : NoDerivativeNegativeCycle G) :
    ∀ e ∈ rootUnionAssertions n roots, e.evaluate (assignmentOfNetwork G) = true := by
  intro e member
  rcases List.mem_append.mp member with zero | pairs
  · exact union_ranking_assertions_valid G [] disjoint noCycle e zero
  · obtain ⟨i,_,rest⟩ := List.mem_flatMap.mp pairs
    obtain ⟨j,_,rest⟩ := List.mem_flatMap.mp rest
    obtain ⟨omitI,_,rest⟩ := List.mem_flatMap.mp rest
    obtain ⟨omitJ,_,found⟩ := List.mem_flatMap.mp rest
    exact union_ranking_assertions_valid G [(i,omitI),(j,omitJ)] disjoint noCycle e found

#print axioms root_union_assertions_valid

#print axioms root_activation_assertions_valid

end AndNet
