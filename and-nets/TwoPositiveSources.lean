module

public import FaceEncoding
public import SinglePositiveTarget

@[expose] public section

namespace AndNet

/-- If all positive inputs originate at no more than two coordinates and
no row has more than one positive input, a minimum counterexample is
impossible. The localization state contains one preserved positive source
and, when initially true, the other positive source. -/
theorem two_positive_sources_unary_targets_fixed (G : Network (Fin n)) (p q v : Fin n)
    (inputV : G.positive q v)
    (sources : ∀ j i, G.positive j i → j = p ∨ j = q)
    (unary : ∀ i j k, G.positive j i → G.positive k i → j = k)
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
    have trueQ := outV.1 q inputV

    let active : Fin n → Prop := fun i => i = q ∨ (i = p ∧ x p)
    have activeTrue : ∀ i, active i → x i := by
      rintro i (eq | ⟨eq,trueP⟩)
      · subst i
        exact trueQ
      · subst i
        exact trueP
    have sourceActive : ∀ j i, G.positive j i → x j → active j := by
      intro j i positive trueJ
      rcases sources j i positive with eq | eq
      · subst j
        exact Or.inr ⟨rfl,trueJ⟩
      · exact Or.inl eq
    let edge : Fin n → Fin n → Prop := fun a b =>
      (positiveLocal G active a b ∧ (x a ↔ x b)) ∨
        (negativeLocal G active a b ∧ (x a ↔ ¬ x b))

    have close : ∀ a b, Reach edge a b →
        SignedWalk (positiveLocal G active) (negativeLocal G active) b v (!decide (x b)) →
        SignedWalk (positiveLocal G active) (negativeLocal G active) a v (!decide (x a)) := by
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

    have noQReach : ¬ Reach edge v q := by
      intro path
      have closing : positiveLocal G active q v :=
        ⟨inputV,fun j ne positive => False.elim (ne (unary v j q positive inputV)),
          fun j _ negative present => outV.2 j negative (activeTrue j present)⟩
      have last : SignedWalk (positiveLocal G active) (negativeLocal G active) q v false :=
        SignedWalk.pos closing (SignedWalk.nil v)
      have tail : SignedWalk (positiveLocal G active) (negativeLocal G active) q v (!decide (x q)) := by
        simpa [trueQ] using last
      have cycle := close v q path tail
      exact no_local_negative_walk_of_derivative G noCycle disjoint active v
        (by simpa [zeroV] using cycle)
    have noNegativeReach : ∀ i, G.negative i v → ¬ Reach edge v i := by
      intro i negative path
      have closing : negativeLocal G active i v :=
        ⟨negative,fun j _ positive => sourceActive j v positive (outV.1 j positive),
          fun j _ neg present => outV.2 j neg (activeTrue j present)⟩
      have last : SignedWalk (positiveLocal G active) (negativeLocal G active) i v true :=
        SignedWalk.neg closing (SignedWalk.nil v)
      have tail : SignedWalk (positiveLocal G active) (negativeLocal G active) i v (!decide (x i)) := by
        simpa [outV.2 i negative] using last
      have cycle := close v i path tail
      exact no_local_negative_walk_of_derivative G noCycle disjoint active v
        (by simpa [zeroV] using cycle)

    let clamp : Fin n → Prop := fun i => i = v ∨ ¬ Reach edge v i
    let values : Fin n → Prop := fun i => i = v ∨ x i
    obtain ⟨y,clampedY,freeY⟩ := finite_face_fixed G clamp values ⟨v,Or.inl rfl⟩ noCycle smaller
    have trueV : y v := (clampedY v (Or.inl rfl)).mpr (Or.inl rfl)
    have yQ : y q := (clampedY q (Or.inr noQReach)).mpr (Or.inr trueQ)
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
      refine ⟨fun _ => trueV,fun _ => ⟨?_,yN⟩⟩
      intro j positive
      have same := unary v j q positive inputV
      simpa [same] using yQ
    · by_cases reachable : Reach edge v i
      · exact freeY i (fun h => h.elim eq (fun absent => absent reachable))
      · have same := unchanged i reachable
        constructor
        · intro outY
          apply same.mpr
          apply (freeX i eq).mp
          have positiveBefore : ∀ j, G.positive j i → x j := by
            intro j positive
            by_cases trueJ : x j
            · exact trueJ
            · exfalso
              have jEq : j = p := (sources j i positive).resolve_right (fun h => trueJ (h.symm ▸ trueQ))
              have zeroP : ¬ x p := fun h => trueJ (jEq.symm ▸ h)
              have activeY : ∀ t, active t → y t := by
                rintro t (equal | ⟨_,trueP⟩)
                · subst t
                  exact yQ
                · exact False.elim (zeroP trueP)
              have trueY := outY.1 j positive
              have reachesJ := changed j (fun h => trueJ (h.mp trueY))
              have zeroI : ¬ x i := fun h => trueJ (((freeX i eq).mpr h).1 j positive)
              have localArc : positiveLocal G active j i :=
                ⟨positive,fun k ne other => False.elim (ne (unary i k j other positive)),
                  fun k _ negative present => outY.2 k negative (activeY k present)⟩
              have step : edge j i := Or.inl ⟨localArc,
                ⟨fun h => False.elim (trueJ h),fun h => False.elim (zeroI h)⟩⟩
              exact reachable (Reach.trans reachesJ (Reach.cons step (Reach.refl i)))
          refine ⟨positiveBefore,?_⟩
          intro j negative trueX
          -- If the optional second active source is a negative blocker of i,
          -- use it as the changed predecessor. Otherwise any changed blocker
          -- is local at the chosen state.
          have blocker : ∃ k, G.negative k i ∧ x k ∧ ¬ y k ∧
              ∀ t, active t → G.negative t i → t = k := by
            by_cases pBlock : G.negative p i ∧ x p
            · refine ⟨p,pBlock.1,pBlock.2,outY.2 p pBlock.1,?_⟩
              intro t present negativeT
              rcases present with equal | ⟨equal,_⟩
              · subst t
                exact False.elim (outY.2 q negativeT yQ)
              · exact equal
            · refine ⟨j,negative,trueX,outY.2 j negative,?_⟩
              intro t present negativeT
              rcases present with equal | ⟨equal,trueP⟩
              · subst t
                exact False.elim (outY.2 q negativeT yQ)
              · subst t
                exact False.elim (pBlock ⟨negativeT,trueP⟩)
          obtain ⟨k,negativeK,trueK,falseY,unique⟩ := blocker
          have reachesK := changed k (fun h => falseY (h.mpr trueK))
          have zeroI : ¬ x i := fun h => ((freeX i eq).mpr h).2 k negativeK trueK
          have localArc : negativeLocal G active k i :=
            ⟨negativeK,fun t _ positive => sourceActive t i positive (positiveBefore t positive),
              fun t ne neg present => ne (unique t present neg)⟩
          have step : edge k i := Or.inr ⟨localArc,⟨fun _ => zeroI,fun _ => trueK⟩⟩
          exact reachable (Reach.trans reachesK (Reach.cons step (Reach.refl i)))
        · intro trueY
          have trueX := same.mp trueY
          have outX := (freeX i eq).mpr trueX
          constructor
          · intro j positive
            by_cases trueJ : y j
            · exact trueJ
            · exfalso
              have original := outX.1 j positive
              have reachesJ := changed j (fun h => trueJ (h.mpr original))
              have localArc : positiveLocal G active j i :=
                ⟨positive,fun k ne other => False.elim (ne (unary i k j other positive)),
                  fun k _ negative present => outX.2 k negative (activeTrue k present)⟩
              have step : edge j i := Or.inl ⟨localArc,⟨fun _ => trueX,fun _ => original⟩⟩
              exact reachable (Reach.trans reachesJ (Reach.cons step (Reach.refl i)))
          · intro j negative trueJ
            have falseX := outX.2 j negative
            have reachesJ := changed j (fun h => falseX (h.mp trueJ))
            have localArc : negativeLocal G active j i :=
              ⟨negative,fun k _ positive => sourceActive k i positive (outX.1 k positive),
                fun k _ neg present => outX.2 k neg (activeTrue k present)⟩
            have step : edge j i := Or.inr ⟨localArc,
              ⟨fun h => False.elim (falseX h),fun h => False.elim (h trueX)⟩⟩
            exact reachable (Reach.trans reachesJ (Reach.cons step (Reach.refl i)))

/-- Two positive sources cannot support a minimum counterexample. Either
some row contains both sources, in which case it is a universal-positive-
input row, or every row has at most one positive input. -/
theorem two_positive_sources_fixed (G : Network (Fin n)) (p q v : Fin n)
    (inputV : G.positive q v)
    (sources : ∀ j i, G.positive j i → j = p ∨ j = q)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m),
      NoDerivativeNegativeCycle H → ∃ x, fixed H x) : ∃ x, fixed G x := by
  classical
  by_cases both : ∃ i, G.positive p i ∧ G.positive q i
  · obtain ⟨i,posP,posQ⟩ := both
    apply universal_positive_input_row_fixed G i _ disjoint noCycle smaller
    intro j k positive
    rcases sources j k positive with eq | eq
    · subst j
      exact posP
    · subst j
      exact posQ
  · have unary : ∀ i j k, G.positive j i → G.positive k i → j = k := by
      intro i j k first second
      rcases sources j i first with rfl | rfl <;> rcases sources k i second with rfl | rfl
      · rfl
      · exact False.elim (both ⟨i,first,second⟩)
      · exact False.elim (both ⟨i,second,first⟩)
      · rfl
    exact two_positive_sources_unary_targets_fixed G p q v inputV sources unary disjoint noCycle smaller

#print axioms two_positive_sources_fixed
#print axioms two_positive_sources_unary_targets_fixed

end AndNet
