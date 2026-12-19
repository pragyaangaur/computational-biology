module

public import FaceEncoding

@[expose] public section

namespace AndNet

/-- A minimum counterexample cannot have one row containing every source
of a positive edge. The proof takes a fixed point of that row's zero face,
then changes only vertices reachable along alternating negative dependencies.
All positive inputs remain true throughout this extension. -/
theorem universal_positive_input_row_fixed (G : Network (Fin n)) (v : Fin n)
    (cover : ∀ j i, G.positive j i → G.positive j v)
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

    -- Only the positive predecessors of v are true in the localization state.
    let active : Fin n → Prop := fun i => G.positive i v
    let edge : Fin n → Fin n → Prop := fun a b =>
      b ≠ v ∧ G.negative a b ∧ (x a ↔ ¬ x b) ∧
        ∀ p, G.positive p v → ¬ G.negative p b
    have localEdge : ∀ a b, edge a b → negativeLocal G active a b := by
      intro a b arc
      exact ⟨arc.2.1,fun j _ positive => cover j b positive,
        fun j _ negative positive => arc.2.2.2 j positive negative⟩

    -- Along an alternating path every edge reverses the original state bit.
    -- A final edge into v can therefore close an odd, entirely local walk.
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

    have noPositiveReach : ∀ i, G.positive i v → ¬ Reach edge v i := by
      intro i positive path
      have closingEdge : positiveLocal G active i v :=
        ⟨positive,fun _ _ e => e,fun j _ negative pos => disjoint j v pos negative⟩
      have last : SignedWalk (positiveLocal G active) (negativeLocal G active) i v false :=
        SignedWalk.pos closingEdge (SignedWalk.nil v)
      have tail : SignedWalk (positiveLocal G active) (negativeLocal G active) i v (!decide (x i)) := by
        simpa [outV.1 i positive] using last
      have cycle := close v i path tail
      exact no_local_negative_walk_of_derivative G noCycle disjoint active v
        (by simpa [zeroV] using cycle)

    have noNegativeReach : ∀ i, G.negative i v → ¬ Reach edge v i := by
      intro i negative path
      have closingEdge : negativeLocal G active i v :=
        ⟨negative,fun _ _ e => e,fun j _ neg pos => disjoint j v pos neg⟩
      have last : SignedWalk (positiveLocal G active) (negativeLocal G active) i v true :=
        SignedWalk.neg closingEdge (SignedWalk.nil v)
      have tail : SignedWalk (positiveLocal G active) (negativeLocal G active) i v (!decide (x i)) := by
        simpa [outV.2 i negative] using last
      have cycle := close v i path tail
      exact no_local_negative_walk_of_derivative G noCycle disjoint active v
        (by simpa [zeroV] using cycle)

    let clamp : Fin n → Prop := fun i => i = v ∨ ¬ Reach edge v i
    let values : Fin n → Prop := fun i => i = v ∨ x i
    obtain ⟨y,clampedY,freeY⟩ := finite_face_fixed G clamp values ⟨v,Or.inl rfl⟩ noCycle smaller
    have trueV : y v := (clampedY v (Or.inl rfl)).mpr (Or.inl rfl)
    have yP : ∀ i, G.positive i v → y i := by
      intro i positive
      exact (clampedY i (Or.inr (noPositiveReach i positive))).mpr (Or.inr (outV.1 i positive))
    have yN : ∀ i, G.negative i v → ¬ y i := by
      intro i negative present
      rcases (clampedY i (Or.inr (noNegativeReach i negative))).mp present with eq | original
      · subst i
        exact noNegativeReach v negative (Reach.refl v)
      · exact outV.2 i negative original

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
    by_cases eq : i = v
    · subst i
      exact ⟨fun _ => trueV,fun _ => ⟨yP,yN⟩⟩
    · by_cases reachable : Reach edge v i
      · exact freeY i (fun h => h.elim eq (fun absent => absent reachable))
      · have same := unchanged i reachable
        constructor
        · intro outY
          apply same.mpr
          apply (freeX i eq).mp
          constructor
          · intro j positive
            exact outV.1 j (cover j i positive)
          · intro j negative trueX
            have falseY := outY.2 j negative
            have reachesJ := changed j (fun h => falseY (h.mpr trueX))
            have zeroI : ¬ x i := fun trueI => ((freeX i eq).mpr trueI).2 j negative trueX
            have step : edge j i :=
              ⟨eq,negative,⟨fun _ => zeroI,fun _ => trueX⟩,
                fun p positive neg => outY.2 p neg (yP p positive)⟩
            exact reachable (Reach.trans reachesJ (Reach.cons step (Reach.refl i)))
        · intro trueY
          have trueX := same.mp trueY
          have outX := (freeX i eq).mpr trueX
          constructor
          · intro j positive
            exact yP j (cover j i positive)
          · intro j negative trueJ
            have falseX := outX.2 j negative
            have reachesJ := changed j (fun h => falseX (h.mp trueJ))
            have step : edge j i :=
              ⟨eq,negative,⟨fun h => False.elim (falseX h),fun h => False.elim (h trueX)⟩,
                fun p positive neg => outX.2 p neg (outV.1 p positive)⟩
            exact reachable (Reach.trans reachesJ (Reach.cons step (Reach.refl i)))

/-- The single-positive-target theorem is the special case in which that
vertex receives every positive edge. -/
theorem single_positive_target_fixed (G : Network (Fin n)) (v : Fin n)
    (single : ∀ j i, G.positive j i → i = v)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m),
      NoDerivativeNegativeCycle H → ∃ x, fixed H x) : ∃ x, fixed G x :=
  universal_positive_input_row_fixed G v (fun j i positive => single j i positive ▸ positive)
    disjoint noCycle smaller

#print axioms universal_positive_input_row_fixed
#print axioms single_positive_target_fixed

end AndNet
