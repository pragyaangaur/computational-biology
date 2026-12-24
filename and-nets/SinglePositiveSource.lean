module

public import FaceEncoding

@[expose] public section

namespace AndNet

/-- A minimum counterexample cannot have every positive edge leaving one
coordinate. All such positive edges are local at zero, and the alternating
reachable changes from this source can be confined to a proper face. -/
theorem single_positive_source_fixed (G : Network (Fin n)) (v : Fin n)
    (single : ∀ j i, G.positive j i → j = v)
    (noPositiveLoop : ¬ G.positive v v)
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

    let zero : Fin n → Prop := fun _ => False
    let edge : Fin n → Fin n → Prop := fun a b =>
      (positiveLocal G zero a b ∧ (x a ↔ x b)) ∨
        (negativeLocal G zero a b ∧ (x a ↔ ¬ x b))

    have close : ∀ a b, Reach edge a b →
        SignedWalk (positiveLocal G zero) (negativeLocal G zero) b v (!decide (x b)) →
        SignedWalk (positiveLocal G zero) (negativeLocal G zero) a v (!decide (x a)) := by
      intro a b path
      induction path with
      | refl => intro tail; exact tail
      | @cons a b c arc path ih =>
        intro tail
        rcases arc with ⟨positive,same⟩ | ⟨negative,opposite⟩
        · have bits : decide (x a) = decide (x b) := by
            apply Bool.eq_iff_iff.mpr
            simpa using same
          rw [bits]
          exact SignedWalk.pos positive (ih tail)
        · have bits : decide (x a) = !(decide (x b)) := by
            apply Bool.eq_iff_iff.mpr
            simpa using opposite
          rw [bits]
          exact SignedWalk.neg negative (ih tail)

    have noPositiveV : ∀ j, ¬ G.positive j v := by
      intro j positive
      have same := single j v positive
      subst j
      exact noPositiveLoop positive

    have noNegativeReach : ∀ i, G.negative i v → ¬ Reach edge v i := by
      intro i negative path
      have closingEdge : negativeLocal G zero i v :=
        ⟨negative,fun j _ pos => False.elim (noPositiveV j pos),fun _ _ _ h => h⟩
      have last : SignedWalk (positiveLocal G zero) (negativeLocal G zero) i v true :=
        SignedWalk.neg closingEdge (SignedWalk.nil v)
      have tail : SignedWalk (positiveLocal G zero) (negativeLocal G zero) i v (!decide (x i)) := by
        simpa [outV.2 i negative] using last
      have cycle := close v i path tail
      exact no_local_negative_walk_of_derivative G noCycle disjoint zero v
        (by simpa [zeroV] using cycle)

    have targetReach : ∀ i, G.positive v i → Reach edge v i := by
      intro i positive
      have different : i ≠ v := by
        intro eq
        subst i
        exact noPositiveLoop positive
      have zeroI : ¬ x i := fun trueI => zeroV (((freeX i different).mpr trueI).1 v positive)
      have active : positiveLocal G zero v i :=
        ⟨positive,fun j ne pos => False.elim (ne (single j i pos)),fun _ _ _ h => h⟩
      have step : edge v i := Or.inl ⟨active,
        ⟨fun h => False.elim (zeroV h),fun h => False.elim (zeroI h)⟩⟩
      exact Reach.cons step (Reach.refl i)

    let clamp : Fin n → Prop := fun i => i = v ∨ ¬ Reach edge v i
    let values : Fin n → Prop := fun i => i = v ∨ x i
    obtain ⟨y,clampedY,freeY⟩ := finite_face_fixed G clamp values ⟨v,Or.inl rfl⟩ noCycle smaller
    have trueV : y v := (clampedY v (Or.inl rfl)).mpr (Or.inl rfl)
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
      exact ⟨fun _ => trueV,fun _ => ⟨fun j pos => False.elim (noPositiveV j pos),yN⟩⟩
    · by_cases reachable : Reach edge v i
      · exact freeY i (fun h => h.elim eq (fun absent => absent reachable))
      · have noPositiveI : ∀ j, ¬ G.positive j i := by
          intro j pos
          have jEq := single j i pos
          subst j
          exact reachable (targetReach i pos)
        have localNegative : ∀ j, G.negative j i → negativeLocal G zero j i :=
          fun j neg => ⟨neg,fun k _ pos => False.elim (noPositiveI k pos),fun _ _ _ h => h⟩
        have same := unchanged i reachable
        constructor
        · intro outY
          apply same.mpr
          apply (freeX i eq).mp
          constructor
          · intro j positive
            exact False.elim (noPositiveI j positive)
          · intro j negative trueX
            have falseY := outY.2 j negative
            have reachesJ := changed j (fun h => falseY (h.mpr trueX))
            have zeroI : ¬ x i := fun trueI => ((freeX i eq).mpr trueI).2 j negative trueX
            have step : edge j i := Or.inr ⟨localNegative j negative,
              ⟨fun _ => zeroI,fun _ => trueX⟩⟩
            exact reachable (Reach.trans reachesJ (Reach.cons step (Reach.refl i)))
        · intro trueY
          have trueX := same.mp trueY
          have outX := (freeX i eq).mpr trueX
          constructor
          · intro j positive
            exact False.elim (noPositiveI j positive)
          · intro j negative trueJ
            have falseX := outX.2 j negative
            have reachesJ := changed j (fun h => falseX (h.mp trueJ))
            have step : edge j i := Or.inr ⟨localNegative j negative,
              ⟨fun h => False.elim (falseX h),fun h => False.elim (h trueX)⟩⟩
            exact reachable (Reach.trans reachesJ (Reach.cons step (Reach.refl i)))

#print axioms single_positive_source_fixed

end AndNet
