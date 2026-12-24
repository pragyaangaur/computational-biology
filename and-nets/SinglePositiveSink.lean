module

public import FaceEncoding

@[expose] public section

namespace AndNet

/-- In a minimum counterexample the nontrivial positive dependency graph
cannot have a unique sink. More precisely, if every target of a positive
edge has a positive path to one vertex, the network has a fixed point. -/
theorem single_positive_sink_fixed (G : Network (Fin n)) (v : Fin n)
    (single : ∀ j i, G.positive j i → Reach G.positive i v)
    (positiveAcyclic : acyclic G.positive)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m),
      NoDerivativeNegativeCycle H → ∃ x, fixed H x) : ∃ x, fixed G x := by
  classical
  by_cases found : ∃ x, fixed G x
  · exact found
  · exfalso
    obtain ⟨x,clamped,freeX⟩ := finite_face_fixed G (fun i => i = v) (fun _ => False)
      ⟨v,rfl⟩ noCycle smaller
    have zeroV : ¬ x v := fun trueV => (clamped v rfl).mp trueV
    have outV : output G x v := by
      apply Classical.byContradiction
      intro absent
      apply found
      refine ⟨x,fun i => ?_⟩
      by_cases eq : i = v
      · subst i
        exact ⟨fun h => False.elim (absent h),fun h => False.elim (zeroV h)⟩
      · exact freeX i eq

    -- The strict positive ancestors of v must all be active at the zero-face
    -- fixed point. Use precisely these coordinates for the localization state.
    let active : Fin n → Prop := fun i => i ≠ v ∧ Reach G.positive i v
    have noOutgoing : ∀ i, ¬ G.positive v i :=
      fun i positive => positiveAcyclic v i positive (single v i positive)
    have activeInput : ∀ j i, G.positive j i → active j := by
      intro j i positive
      refine ⟨?_,Reach.cons positive (single j i positive)⟩
      intro eq
      subst j
      exact noOutgoing i positive
    have outOfTrue : ∀ i, x i → output G x i := by
      intro i trueI
      by_cases eq : i = v
      · subst i
        exact outV
      · exact (freeX i eq).mpr trueI
    have reverseOut : ∀ a b, Reach G.positive a b → output G x b → output G x a := by
      intro a b path
      induction path with
      | refl => intro out; exact out
      | @cons a b c positive path ih =>
        intro out
        exact outOfTrue a ((ih out).1 a positive)
    have ancestorOut : ∀ i, Reach G.positive i v → output G x i :=
      fun i reach => reverseOut i v reach outV
    have activeTrue : ∀ i, active i → x i :=
      fun i ancestor => (freeX i ancestor.1).mp (ancestorOut i ancestor.2)

    -- Every positive path to v is simultaneously local at this state.
    -- Negative inputs to its vertices are local there as well.
    have localPositive : ∀ a b, G.positive a b → Reach G.positive b v → positiveLocal G active a b := by
      intro a b positive reach
      exact ⟨positive,fun j _ edge => activeInput j b edge,
        fun j _ negative present => (ancestorOut b reach).2 j negative (activeTrue j present)⟩
    have localNegative : ∀ a b, G.negative a b → Reach G.positive b v → negativeLocal G active a b := by
      intro a b negative reach
      exact ⟨negative,fun j _ positive => activeInput j b positive,
        fun j _ edge present => (ancestorOut b reach).2 j edge (activeTrue j present)⟩
    have localPositivePath : ∀ a b, Reach G.positive a b → Reach G.positive b v →
        SignedWalk (positiveLocal G active) (negativeLocal G active) a b false := by
      intro a b path
      induction path with
      | refl => intro _; exact SignedWalk.nil _
      | @cons a b c positive path ih =>
        intro onward
        exact SignedWalk.pos (localPositive a b positive (Reach.trans path onward)) (ih onward)

    -- Alternating changes from v can only pass through vertices outside its
    -- positive ancestry. Any return to an input of that ancestry would close
    -- a negative local walk.
    let edge : Fin n → Fin n → Prop := fun a b =>
      ¬ Reach G.positive b v ∧ G.negative a b ∧ (x a ↔ ¬ x b) ∧
        ∀ p, active p → ¬ G.negative p b
    have localEdge : ∀ a b, edge a b → negativeLocal G active a b := by
      intro a b arc
      exact ⟨arc.2.1,fun j _ positive => False.elim (arc.1 (single j b positive)),
        fun j _ negative present => arc.2.2.2 j present negative⟩
    have close : ∀ a b, Reach edge a b →
        SignedWalk (positiveLocal G active) (negativeLocal G active) b v (!decide (x b)) →
        SignedWalk (positiveLocal G active) (negativeLocal G active) a v (!decide (x a)) := by
      intro a b path
      induction path with
      | refl => intro tail; exact tail
      | @cons a b c arc path ih =>
        intro tail
        have opposite : decide (x a) = !(decide (x b)) := by
          apply Bool.eq_iff_iff.mpr
          simpa using arc.2.2.1
        rw [opposite]
        exact SignedWalk.neg (localEdge a b arc) (ih tail)
    have noActiveReach : ∀ i, active i → ¬ Reach edge v i := by
      intro i ancestor path
      have last := localPositivePath i v ancestor.2 (Reach.refl v)
      have tail : SignedWalk (positiveLocal G active) (negativeLocal G active) i v (!decide (x i)) := by
        simpa [activeTrue i ancestor] using last
      have cycle := close v i path tail
      exact no_local_negative_walk_of_derivative G noCycle disjoint active v
        (by simpa [zeroV] using cycle)
    have noNegativeReach : ∀ i b, Reach G.positive b v → G.negative i b → ¬ Reach edge v i := by
      intro i b reach negative path
      have last : SignedWalk (positiveLocal G active) (negativeLocal G active) i v true :=
        SignedWalk.neg (localNegative i b negative reach) (localPositivePath b v reach (Reach.refl v))
      have tail : SignedWalk (positiveLocal G active) (negativeLocal G active) i v (!decide (x i)) := by
        simpa [(ancestorOut b reach).2 i negative] using last
      have cycle := close v i path tail
      exact no_local_negative_walk_of_derivative G noCycle disjoint active v
        (by simpa [zeroV] using cycle)

    let clamp : Fin n → Prop := fun i => i = v ∨ ¬ Reach edge v i
    let values : Fin n → Prop := fun i => i = v ∨ x i
    obtain ⟨y,clampedY,freeY⟩ := finite_face_fixed G clamp values ⟨v,Or.inl rfl⟩ noCycle smaller
    have trueV : y v := (clampedY v (Or.inl rfl)).mpr (Or.inl rfl)
    have yA : ∀ i, active i → y i := by
      intro i ancestor
      exact (clampedY i (Or.inr (noActiveReach i ancestor))).mpr (Or.inr (activeTrue i ancestor))
    have yN : ∀ i b, Reach G.positive b v → G.negative i b → ¬ y i := by
      intro i b reach negative present
      rcases (clampedY i (Or.inr (noNegativeReach i b reach negative))).mp present with eq | original
      · subst i
        exact noNegativeReach v b reach negative (Reach.refl v)
      · exact (ancestorOut b reach).2 i negative original
    have ancestorOutY : ∀ i, Reach G.positive i v → output G y i := by
      intro i reach
      exact ⟨fun j positive => yA j (activeInput j i positive),fun j negative => yN j i reach negative⟩
    have unchanged : ∀ i, ¬ Reach edge v i → (y i ↔ x i) := by
      intro i outside
      have ne : i ≠ v := by
        intro eq
        subst i
        exact outside (Reach.refl v)
      constructor
      · intro trueY
        rcases (clampedY i (Or.inr outside)).mp trueY with eq | original
        · exact False.elim (ne eq)
        · exact original
      · intro trueX
        exact (clampedY i (Or.inr outside)).mpr (Or.inr trueX)
    have changed : ∀ i, (¬ (y i ↔ x i)) → Reach edge v i := by
      intro i different
      apply Classical.byContradiction
      intro outside
      exact different (unchanged i outside)

    apply found
    refine ⟨y,fun i => ?_⟩
    by_cases ancestor : Reach G.positive i v
    · have yi : y i := by
        by_cases eq : i = v
        · subst i
          exact trueV
        · exact yA i ⟨eq,ancestor⟩
      exact ⟨fun _ => yi,fun _ => ancestorOutY i ancestor⟩
    · have ne : i ≠ v := by
        intro eq
        subst i
        exact ancestor (Reach.refl v)
      by_cases reachable : Reach edge v i
      · exact freeY i (fun h => h.elim ne (fun absent => absent reachable))
      · have same := unchanged i reachable
        constructor
        · intro outY
          apply same.mpr
          apply (freeX i ne).mp
          constructor
          · intro j positive
            exact False.elim (ancestor (single j i positive))
          · intro j negative trueX
            have falseY := outY.2 j negative
            have reachesJ := changed j (fun h => falseY (h.mpr trueX))
            have zeroI : ¬ x i := fun trueI => ((freeX i ne).mpr trueI).2 j negative trueX
            have step : edge j i :=
              ⟨ancestor,negative,⟨fun _ => zeroI,fun _ => trueX⟩,
                fun p present neg => outY.2 p neg (yA p present)⟩
            exact reachable (Reach.trans reachesJ (Reach.cons step (Reach.refl i)))
        · intro trueY
          have trueX := same.mp trueY
          have outX := (freeX i ne).mpr trueX
          constructor
          · intro j positive
            exact False.elim (ancestor (single j i positive))
          · intro j negative trueJ
            have falseX := outX.2 j negative
            have reachesJ := changed j (fun h => falseX (h.mp trueJ))
            have step : edge j i :=
              ⟨ancestor,negative,⟨fun h => False.elim (falseX h),fun h => False.elim (h trueX)⟩,
                fun p present neg => outX.2 p neg (activeTrue p present)⟩
            exact reachable (Reach.trans reachesJ (Reach.cons step (Reach.refl i)))

#print axioms single_positive_sink_fixed

end AndNet
