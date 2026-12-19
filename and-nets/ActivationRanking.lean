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

#print axioms root_activation_assertions_valid

end AndNet
