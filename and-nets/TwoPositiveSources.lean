module

public import FaceEncoding
public import SinglePositiveTarget

@[expose] public section

namespace AndNet

/-- A row's positive inputs can be preserved while extending its zero-face
fixed point if every other positive source is optional and every row has at
most one signed incoming edge from optional sources. -/
theorem isolated_optional_sources_fixed (G : Network (Fin n)) (v : Fin n)
    (optional : Fin n → Prop)
    (cover : ∀ j i, G.positive j i → optional j ∨ G.positive j v)
    (unique : ∀ i j k, optional j → optional k →
      (G.positive j i ∨ G.negative j i) → (G.positive k i ∨ G.negative k i) → j = k)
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
    let active : Fin n → Prop := fun i => G.positive i v ∨ (optional i ∧ x i)
    have activeTrue : ∀ i, active i → x i := by
      rintro i (positive | ⟨_,trueI⟩)
      · exact outV.1 i positive
      · exact trueI
    have sourceActive : ∀ j i, G.positive j i → x j → active j := by
      intro j i positive trueJ
      rcases cover j i positive with opt | input
      · exact Or.inr ⟨opt,trueJ⟩
      · exact Or.inl input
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

    have noPositiveReach : ∀ i, G.positive i v → ¬ Reach edge v i := by
      intro i positive path
      have closing : positiveLocal G active i v :=
        ⟨positive,fun j _ input => Or.inl input,
          fun j _ negative present => outV.2 j negative (activeTrue j present)⟩
      have last : SignedWalk (positiveLocal G active) (negativeLocal G active) i v false :=
        SignedWalk.pos closing (SignedWalk.nil v)
      have tail : SignedWalk (positiveLocal G active) (negativeLocal G active) i v (!decide (x i)) := by
        simpa [outV.1 i positive] using last
      have cycle := close v i path tail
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
          have positiveBefore : ∀ j, G.positive j i → x j := by
            intro j positive
            by_cases trueJ : x j
            · exact trueJ
            · exfalso
              have optJ : optional j := (cover j i positive).resolve_right (fun input => trueJ (outV.1 j input))
              have trueY := outY.1 j positive
              have reachesJ := changed j (fun h => trueJ (h.mp trueY))
              have zeroI : ¬ x i := fun h => trueJ (((freeX i eq).mpr h).1 j positive)
              have localArc : positiveLocal G active j i := by
                refine ⟨positive,?_,?_⟩
                · intro k ne other
                  rcases cover k i other with opt | input
                  · exact False.elim (ne (unique i k j opt optJ (Or.inl other) (Or.inl positive)))
                  · exact Or.inl input
                · intro k ne negative present
                  rcases present with input | ⟨opt,_⟩
                  · exact outY.2 k negative (yP k input)
                  · exact ne (unique i k j opt optJ (Or.inr negative) (Or.inl positive))
              have step : edge j i := Or.inl ⟨localArc,
                ⟨fun h => False.elim (trueJ h),fun h => False.elim (zeroI h)⟩⟩
              exact reachable (Reach.trans reachesJ (Reach.cons step (Reach.refl i)))
          refine ⟨positiveBefore,?_⟩
          intro j negative trueX
          -- Use an optional active negative blocker if one exists. The
          -- uniqueness hypothesis excludes any other such blocker.
          have blocker : ∃ k, G.negative k i ∧ x k ∧ ¬ y k ∧
              ∀ t, active t → G.negative t i → t = k := by
            by_cases optBlock : ∃ k, optional k ∧ G.negative k i ∧ x k
            · obtain ⟨k,opt,neg,trueK⟩ := optBlock
              refine ⟨k,neg,trueK,outY.2 k neg,?_⟩
              intro t present negativeT
              rcases present with input | ⟨other,_⟩
              · exact False.elim (outY.2 t negativeT (yP t input))
              · exact unique i t k other opt (Or.inr negativeT) (Or.inr neg)
            · refine ⟨j,negative,trueX,outY.2 j negative,?_⟩
              intro t present negativeT
              rcases present with input | ⟨opt,trueT⟩
              · exact False.elim (outY.2 t negativeT (yP t input))
              · exact False.elim (optBlock ⟨t,opt,negativeT,trueT⟩)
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
                ⟨positive,fun k _ other => sourceActive k i other (outX.1 k other),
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

/-- A row containing all but at most one positive source satisfies the
optional-source condition with a singleton optional set. -/
theorem one_excluded_positive_source_row_fixed (G : Network (Fin n)) (p v : Fin n)
    (cover : ∀ j i, G.positive j i → j = p ∨ G.positive j v)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m),
      NoDerivativeNegativeCycle H → ∃ x, fixed H x) : ∃ x, fixed G x :=
  isolated_optional_sources_fixed G v (fun j => j = p) cover
    (fun _ _ _ ej ek _ _ => ej.trans ek.symm) disjoint noCycle smaller

#print axioms isolated_optional_sources_fixed

/-- Two positive sources cannot support a minimum counterexample: any row
receiving one of them omits at most the other source. -/
theorem two_positive_sources_fixed (G : Network (Fin n)) (p q v : Fin n)
    (inputV : G.positive q v)
    (sources : ∀ j i, G.positive j i → j = p ∨ j = q)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m),
      NoDerivativeNegativeCycle H → ∃ x, fixed H x) : ∃ x, fixed G x := by
  apply one_excluded_positive_source_row_fixed G p v _ disjoint noCycle smaller
  intro j i positive
  rcases sources j i positive with eq | eq
  · exact Or.inl eq
  · subst j
    exact Or.inr inputV

/-- The earlier unary-positive-target reduction is a special case. -/
theorem two_positive_sources_unary_targets_fixed (G : Network (Fin n)) (p q v : Fin n)
    (inputV : G.positive q v)
    (sources : ∀ j i, G.positive j i → j = p ∨ j = q)
    (_unary : ∀ i j k, G.positive j i → G.positive k i → j = k)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m),
      NoDerivativeNegativeCycle H → ∃ x, fixed H x) : ∃ x, fixed G x :=
  two_positive_sources_fixed G p q v inputV sources disjoint noCycle smaller

#print axioms one_excluded_positive_source_row_fixed
#print axioms two_positive_sources_fixed
#print axioms two_positive_sources_unary_targets_fixed

end AndNet
