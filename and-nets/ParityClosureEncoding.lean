module

public import ActivationRanking

@[expose] public section

namespace AndNet

def unionReachAtom (data : List (V × Option V)) (source target : V) (parity : Bool) :
    Expr (InputAtom V) := .atom (.unionReach data source target parity)

theorem union_reach_iff (G : Network V) (data : List (V × Option V)) (source target : V) (parity : Bool) :
    (unionReachAtom data source target parity).evaluate (assignmentOfNetwork G) = true ↔
      SignedWalk (positiveLocal G (unionActivationState G data))
        (negativeLocal G (unionActivationState G data)) source target parity := by
  classical
  simp [unionReachAtom,Expr.evaluate,assignmentOfNetwork]

/-- Parity reachability is closed under prepending any active signed edge.
An odd closed walk is prohibited. These Horn-style implications provide an
alternative to numeric SCC ranks at graph-dependent states. -/
def unionParityAssertions (n : Nat) (data : List (Fin n × Option (Fin n))) : List (Expr (InputAtom (Fin n))) :=
  ((List.finRange n).flatMap fun i =>
    [unionReachAtom data i i false,.not (unionReachAtom data i i true)]) ++
  ((List.finRange n).flatMap fun a => (List.finRange n).flatMap fun b =>
    [false,true].flatMap fun negative => (List.finRange n).flatMap fun k =>
      [false,true].map fun parity =>
        .or (.not (unionActive n data a b negative))
          (.or (.not (unionReachAtom data b k parity))
            (unionReachAtom data a k (if negative then !parity else parity))))

theorem union_parity_assertions_valid (G : Network (Fin n)) (data : List (Fin n × Option (Fin n)))
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b) (noCycle : NoDerivativeNegativeCycle G) :
    ∀ e ∈ unionParityAssertions n data, e.evaluate (assignmentOfNetwork G) = true := by
  classical
  intro e member
  rcases List.mem_append.mp member with diagonal | transitions
  · obtain ⟨i,_,rest⟩ := List.mem_flatMap.mp diagonal
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rest
    rcases rest with rfl | rfl
    · exact (union_reach_iff G data i i false).mpr (SignedWalk.nil i)
    · have absent : (unionReachAtom data i i true).evaluate (assignmentOfNetwork G) = false :=
        Bool.eq_false_iff.mpr (fun h => no_local_negative_walk_of_derivative G noCycle disjoint
          (unionActivationState G data) i ((union_reach_iff G data i i true).mp h))
      simp [Expr.evaluate,absent]
  · obtain ⟨a,_,rest⟩ := List.mem_flatMap.mp transitions
    obtain ⟨b,_,rest⟩ := List.mem_flatMap.mp rest
    obtain ⟨negative,_,rest⟩ := List.mem_flatMap.mp rest
    obtain ⟨k,_,rest⟩ := List.mem_flatMap.mp rest
    obtain ⟨parity,_,rfl⟩ := List.mem_map.mp rest
    simp only [Expr.evaluate,Bool.or_eq_true]
    by_cases active : (unionActive n data a b negative).evaluate (assignmentOfNetwork G) = true
    · apply Or.inr
      by_cases path : (unionReachAtom data b k parity).evaluate (assignmentOfNetwork G) = true
      · apply Or.inr
        have tail := (union_reach_iff G data b k parity).mp path
        have edge := (union_active_iff G data a b negative).mp active
        apply (union_reach_iff G data a k (if negative then !parity else parity)).mpr
        cases negative
        · exact SignedWalk.pos edge tail
        · exact SignedWalk.neg edge tail
      · apply Or.inl
        rw [Bool.eq_false_iff.mpr path]
        rfl
    · apply Or.inl
      rw [Bool.eq_false_iff.mpr active]
      rfl

/-- Test zero, each one-row activation state, and every two-row union.
For exactly two nonroots this is a complete localization family. -/
def rootParityAssertions (n roots : Nat) : List (Expr (InputAtom (Fin n))) :=
  unionParityAssertions n [] ++
  (((List.finRange n).filter fun i => roots ≤ i.val).flatMap fun i =>
    (none :: (((List.finRange n).filter fun a => a.val < i.val).map some)).flatMap fun omitI =>
      unionParityAssertions n [(i,omitI)] ++
      (((List.finRange n).filter fun j => i.val < j.val).flatMap fun j =>
        (none :: (((List.finRange n).filter fun b => b.val < j.val).map some)).flatMap fun omitJ =>
          unionParityAssertions n [(i,omitI),(j,omitJ)]))

theorem root_parity_assertions_valid (G : Network (Fin n)) (roots : Nat)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b) (noCycle : NoDerivativeNegativeCycle G) :
    ∀ e ∈ rootParityAssertions n roots, e.evaluate (assignmentOfNetwork G) = true := by
  intro e member
  rcases List.mem_append.mp member with zero | nonzero
  · exact union_parity_assertions_valid G [] disjoint noCycle e zero
  · obtain ⟨i,_,rest⟩ := List.mem_flatMap.mp nonzero
    obtain ⟨omitI,_,rest⟩ := List.mem_flatMap.mp rest
    rcases List.mem_append.mp rest with single | pairs
    · exact union_parity_assertions_valid G [(i,omitI)] disjoint noCycle e single
    · obtain ⟨j,_,rest⟩ := List.mem_flatMap.mp pairs
      obtain ⟨omitJ,_,found⟩ := List.mem_flatMap.mp rest
      exact union_parity_assertions_valid G [(i,omitI),(j,omitJ)] disjoint noCycle e found

#print axioms root_parity_assertions_valid

end AndNet
