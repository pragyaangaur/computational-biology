module

public import LocalRanking
public import FiniteReduction

@[expose] public section

namespace AndNet

theorem minimum_global_reach (G : Network (Fin n)) (conditions : FiniteMinimalConditions G) :
    ∀ u v, Reach (unsignedEdge G.positive G.negative) u v := by
  classical
  intro u v
  by_cases reachable : Reach (unsignedEdge G.positive G.negative) u v
  · exact reachable
  · exfalso
    let S := fun i => Reach (unsignedEdge G.positive G.negative) u i
    obtain ⟨j,i,inS,outside,edge⟩ := conditions.outgoingToComplement S ⟨u,Reach.refl u⟩ ⟨v,reachable⟩
    exact outside (Reach.trans inS (Reach.cons edge (Reach.refl i)))

/-- A strongly connected negative-only network without negative closed local
walks has a fixed point, obtained by the two-coloring of its signed SCC. -/
theorem minimum_has_positive_edge (G : Network (Fin n))
    (conditions : FiniteMinimalConditions G)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x) :
    ∃ j i, G.positive j i := by
  classical
  by_cases positive : ∃ j i, G.positive j i
  · exact positive
  · exfalso
    have absent : ∀ j i, ¬ G.positive j i := fun j i edge => positive ⟨j,i,edge⟩
    let zero : Fin n → Prop := fun _ => False
    have localNegative : ∀ j i, G.negative j i → negativeLocal G zero j i := by
      intro j i edge
      exact ⟨edge,fun k _ pos => absent k i pos,fun _ _ _ h => h⟩
    have noClosed : ∀ u, ¬ SignedWalk G.positive G.negative u u true := by
      intro u walk
      apply no_local_negative_walk_of_derivative G noCycle disjoint zero u
      exact walk.map_edges (fun j i pos => False.elim (absent j i pos)) localNegative
    let color := localColor G.positive G.negative
    have opposite : ∀ j i, G.negative j i → (!(color j)) = color i := by
      intro j i edge
      have same : Component (unsignedEdge G.positive G.negative) j i :=
        ⟨minimum_global_reach G conditions j i,minimum_global_reach G conditions i j⟩
      exact (local_color_edge G.positive G.negative noClosed j i same).2 edge
    let x : Fin n → Prop := fun i => color i = true
    apply noFixed x
    intro i
    constructor
    · intro out
      obtain ⟨j,input⟩ := conditions.nonemptyInputs i
      rcases input with p | edge
      · exact False.elim (absent j i p)
      · have neg := opposite j i edge
        by_cases trueI : x i
        · exact trueI
        · exfalso
          have falseI : color i = false := Bool.eq_false_iff.mpr trueI
          have trueJ : color j = true := by
            rw [falseI] at neg
            cases h : color j <;> simp_all
          exact out.2 j edge trueJ
    · intro trueI
      constructor
      · intro j edge
        exact False.elim (absent j i edge)
      · intro j edge trueJ
        have neg := opposite j i edge
        change color i = true at trueI
        change color j = true at trueJ
        rw [trueI,trueJ] at neg
        contradiction

#print axioms minimum_global_reach
#print axioms minimum_has_positive_edge

end AndNet
