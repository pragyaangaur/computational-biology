module

public import Std

@[expose] public section

namespace AndNet

structure Network (V : Type) where
  positive : V → V → Prop
  negative : V → V → Prop

def output (G : Network V) (x : V → Prop) (i : V) : Prop :=
  (∀ j, G.positive j i → x j) ∧ (∀ j, G.negative j i → ¬ x j)

def fixed (G : Network V) (x : V → Prop) : Prop :=
  ∀ i, output G x i ↔ x i

def positiveLocal (G : Network V) (x : V → Prop) (j i : V) : Prop :=
  G.positive j i ∧ (∀ k, k ≠ j → G.positive k i → x k) ∧
    (∀ k, k ≠ j → G.negative k i → ¬ x k)

def negativeLocal (G : Network V) (x : V → Prop) (j i : V) : Prop :=
  G.negative j i ∧ (∀ k, k ≠ j → G.positive k i → x k) ∧
    (∀ k, k ≠ j → G.negative k i → ¬ x k)

/-- Literal requirements imposed by activating a family of directed edges. -/
def requiredPositive (G : Network V) (arcs : V → V → Prop) (k : V) : Prop :=
  ∃ j i, arcs j i ∧ k ≠ j ∧ G.positive k i

def requiredNegative (G : Network V) (arcs : V → V → Prop) (k : V) : Prop :=
  ∃ j i, arcs j i ∧ k ≠ j ∧ G.negative k i

/-- The delocalizing-triple criterion for any chosen family of global edges.
    All edges can be active simultaneously exactly when their off-predecessor
    literal requirements have no conflict. -/
theorem simultaneous_localization_iff (G : Network V) (arcs : V → V → Prop)
    (present : ∀ j i, arcs j i → G.positive j i ∨ G.negative j i) :
    (∃ x : V → Prop, ∀ j i, arcs j i → positiveLocal G x j i ∨ negativeLocal G x j i) ↔
    ¬ ∃ k, requiredPositive G arcs k ∧ requiredNegative G arcs k := by
  constructor
  · rintro ⟨x, active⟩ ⟨k, ⟨j₁, i₁, arc₁, ne₁, p⟩, ⟨j₂, i₂, arc₂, ne₂, n⟩⟩
    have trueK : x k := by
      rcases active j₁ i₁ arc₁ with h | h
      · exact h.2.1 k ne₁ p
      · exact h.2.1 k ne₁ p
    have falseK : ¬ x k := by
      rcases active j₂ i₂ arc₂ with h | h
      · exact h.2.2 k ne₂ n
      · exact h.2.2 k ne₂ n
    exact falseK trueK
  · intro noConflict
    let x : V → Prop := requiredPositive G arcs
    refine ⟨x, ?_⟩
    intro j i arc
    have pos : ∀ k, k ≠ j → G.positive k i → x k :=
      fun k ne p => ⟨j, i, arc, ne, p⟩
    have neg : ∀ k, k ≠ j → G.negative k i → ¬ x k :=
      fun k ne n trueK => noConflict ⟨k, trueK, j, i, arc, ne, n⟩
    rcases present j i arc with h | h
    · exact Or.inl ⟨h, pos, neg⟩
    · exact Or.inr ⟨h, pos, neg⟩

/-- Change just one Boolean coordinate. -/
noncomputable def flip (x : V → Prop) (j : V) : V → Prop := by
  classical
  exact fun k => if k = j then ¬ x k else x k

/-- With disjoint input signs, a positive local edge means the target output
    agrees with the source coordinate. -/
theorem positive_local_output (G : Network V) (x : V → Prop) (j i : V)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (localEdge : positiveLocal G x j i) : output G x i ↔ x j := by
  classical
  constructor
  · intro out
    exact out.1 j localEdge.1
  · intro xj
    constructor
    · intro k arc
      by_cases eq : k = j
      · subst k; exact xj
      · exact localEdge.2.1 k eq arc
    · intro k arc
      by_cases eq : k = j
      · subst k; exact False.elim (disjoint j i localEdge.1 arc)
      · exact localEdge.2.2 k eq arc

/-- A negative local edge means the target output is opposite to its source. -/
theorem negative_local_output (G : Network V) (x : V → Prop) (j i : V)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (localEdge : negativeLocal G x j i) : output G x i ↔ ¬ x j := by
  classical
  constructor
  · intro out
    exact out.2 j localEdge.1
  · intro xj
    constructor
    · intro k arc
      by_cases eq : k = j
      · subst k; exact False.elim (disjoint j i arc localEdge.1)
      · exact localEdge.2.1 k eq arc
    · intro k arc
      by_cases eq : k = j
      · subst k; exact xj
      · exact localEdge.2.2 k eq arc

/-- Flipping the source of an active positive edge flips its target output
    in the same direction, as in the discrete derivative definition. -/
theorem positive_local_flip (G : Network V) (x : V → Prop) (j i : V)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (localEdge : positiveLocal G x j i) : output G (flip x j) i ↔ ¬ x j := by
  classical
  have active : positiveLocal G (flip x j) j i :=
    ⟨localEdge.1, fun k ne arc => by simpa [flip, ne] using localEdge.2.1 k ne arc,
      fun k ne arc => by simpa [flip, ne] using localEdge.2.2 k ne arc⟩
  simpa [flip] using positive_local_output G (flip x j) j i disjoint active

/-- Flipping the source of an active negative edge flips its target output
    in the opposite direction. -/
theorem negative_local_flip (G : Network V) (x : V → Prop) (j i : V)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (localEdge : negativeLocal G x j i) : output G (flip x j) i ↔ x j := by
  classical
  have active : negativeLocal G (flip x j) j i :=
    ⟨localEdge.1, fun k ne arc => by simpa [flip, ne] using localEdge.2.1 k ne arc,
      fun k ne arc => by simpa [flip, ne] using localEdge.2.2 k ne arc⟩
  simpa [flip] using negative_local_output G (flip x j) j i disjoint active

/-- If flipping a source changes the target, at least one signed input from
    that source is present and every other required literal is satisfied. -/
theorem changed_output_local (G : Network V) (x : V → Prop) (j i : V)
    (changed : ¬ (output G x i ↔ output G (flip x j) i)) :
    positiveLocal G x j i ∨ negativeLocal G x j i := by
  classical
  have input : G.positive j i ∨ G.negative j i := by
    by_cases input : G.positive j i ∨ G.negative j i
    · exact input
    exfalso
    apply changed
    have absent : ¬ G.positive j i ∧ ¬ G.negative j i :=
      ⟨fun p => input (Or.inl p), fun n => input (Or.inr n)⟩
    constructor <;> intro out <;> constructor
    · intro k edge
      have ne : k ≠ j := fun eq => absent.1 (eq ▸ edge)
      simpa [flip, ne] using out.1 k edge
    · intro k edge
      have ne : k ≠ j := fun eq => absent.2 (eq ▸ edge)
      simpa [flip, ne] using out.2 k edge
    · intro k edge
      have ne : k ≠ j := fun eq => absent.1 (eq ▸ edge)
      simpa [flip, ne] using out.1 k edge
    · intro k edge
      have ne : k ≠ j := fun eq => absent.2 (eq ▸ edge)
      simpa [flip, ne] using out.2 k edge
  have satisfied : output G x i ∨ output G (flip x j) i := by
    by_cases h : output G x i ∨ output G (flip x j) i
    · exact h
    exfalso
    exact changed ⟨fun out => False.elim (h (Or.inl out)), fun out => False.elim (h (Or.inr out))⟩
  have positiveOther : ∀ k, k ≠ j → G.positive k i → x k := by
    intro k ne edge
    rcases satisfied with out | out
    · exact out.1 k edge
    · simpa [flip, ne] using out.1 k edge
  have negativeOther : ∀ k, k ≠ j → G.negative k i → ¬ x k := by
    intro k ne edge
    rcases satisfied with out | out
    · exact out.2 k edge
    · simpa [flip, ne] using out.2 k edge
  rcases input with p | n
  · exact Or.inl ⟨p, positiveOther, negativeOther⟩
  · exact Or.inr ⟨n, positiveOther, negativeOther⟩

/-- Under disjoint signs, the conjunction-based local-edge predicate agrees
    exactly with the discrete derivative being nonzero. -/
theorem local_iff_changed_output (G : Network V) (x : V → Prop) (j i : V)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b) :
    (positiveLocal G x j i ∨ negativeLocal G x j i) ↔
      ¬ (output G x i ↔ output G (flip x j) i) := by
  constructor
  · intro active eq
    rcases active with p | n
    · have impossible := (positive_local_output G x j i disjoint p).symm.trans
        (eq.trans (positive_local_flip G x j i disjoint p))
      exact (fun h : x j => (impossible.mp h) h) (impossible.mpr (fun h => (impossible.mp h) h))
    · have impossible := (negative_local_flip G x j i disjoint n).symm.trans
        (eq.symm.trans (negative_local_output G x j i disjoint n))
      exact (fun h : x j => (impossible.mp h) h) (impossible.mpr (fun h => (impossible.mp h) h))
  · exact changed_output_local G x j i

/-- Extend free coordinates on the complement of a fixed face to a full state. -/
noncomputable def faceState (S : V → Prop) (values : V → Prop)
    (x : {v : V // ¬ S v} → Prop) : V → Prop := by
  classical
  exact fun v => if h : S v then values v else x ⟨v, h⟩

/-- The restricted row is a conjunction of free literals, gated by a constant
    recording whether all its fixed literals are satisfied. -/
theorem face_output_iff (G : Network V) (S values : V → Prop)
    (x : {v : V // ¬ S v} → Prop) (i : {v : V // ¬ S v}) :
    output G (faceState S values x) i.val ↔
      ((∀ j, S j → G.positive j i.val → values j) ∧
       (∀ j, S j → G.negative j i.val → ¬ values j)) ∧
      ((∀ j : {v : V // ¬ S v}, G.positive j.val i.val → x j) ∧
       (∀ j : {v : V // ¬ S v}, G.negative j.val i.val → ¬ x j)) := by
  classical
  constructor
  · intro out
    constructor <;> constructor
    · intro j fixed edge
      simpa [faceState, fixed] using out.1 j edge
    · intro j fixed edge
      simpa [faceState, fixed] using out.2 j edge
    · intro j edge
      simpa [faceState, j.property] using out.1 j.val edge
    · intro j edge
      simpa [faceState, j.property] using out.2 j.val edge
  · rintro ⟨⟨positiveFixed, negativeFixed⟩, ⟨positiveFree, negativeFree⟩⟩
    constructor
    · intro j edge
      by_cases fixed : S j
      · simpa [faceState, fixed] using positiveFixed j fixed edge
      · simpa [faceState, fixed] using positiveFree ⟨j, fixed⟩ edge
    · intro j edge
      by_cases fixed : S j
      · simpa [faceState, fixed] using negativeFixed j fixed edge
      · simpa [faceState, fixed] using negativeFree ⟨j, fixed⟩ edge

/-- Flipping a free coordinate of a face commutes with lifting to the original
    state, which preserves the signed discrete derivatives on free vertices. -/
theorem faceState_flip (S values : V → Prop) (x : {v : V // ¬ S v} → Prop)
    (j : {v : V // ¬ S v}) :
    faceState S values (flip x j) = flip (faceState S values x) j.val := by
  classical
  funext k
  by_cases fixed : S k
  · have ne : k ≠ j.val := fun eq => j.property (eq ▸ fixed)
    simp [faceState, flip, fixed, ne]
  · by_cases eq : k = j.val
    · subst k
      simp [faceState, flip, fixed]
    · have ne : (⟨k, fixed⟩ : {v : V // ¬ S v}) ≠ j :=
        fun h => eq (congrArg Subtype.val h)
      simp [faceState, flip, fixed, eq, ne]

/-- A row is blocked when at least one of its fixed input literals is false. -/
def faceBlocked (G : Network V) (S values : V → Prop) (i : V) : Prop :=
  ¬ ((∀ j, S j → G.positive j i → values j) ∧
     (∀ j, S j → G.negative j i → ¬ values j))

/-- Represent the restricted network using only free coordinates. A blocked
    row is constant false, represented by two contradictory self literals. -/
def restrictNetwork (G : Network V) (S values : V → Prop) : Network {j : V // ¬ S j} where
  positive j i := G.positive j.val i.val ∨ (j = i ∧ faceBlocked G S values i.val)
  negative j i := G.negative j.val i.val ∨ (j = i ∧ faceBlocked G S values i.val)

/-- The restricted network computes the original outputs on the fixed face. -/
theorem restrictNetwork_output (G : Network V) (S values : V → Prop)
    (x : {j : V // ¬ S j} → Prop) (i : {j : V // ¬ S j}) :
    output (restrictNetwork G S values) x i ↔ output G (faceState S values x) i.val := by
  classical
  rw [face_output_iff]
  constructor
  · intro out
    have unblocked : ¬ faceBlocked G S values i.val := by
      intro blocked
      exact (out.2 i (Or.inr ⟨rfl, blocked⟩)) (out.1 i (Or.inr ⟨rfl, blocked⟩))
    exact ⟨Classical.not_not.mp unblocked, ⟨fun j p => out.1 j (Or.inl p), fun j n => out.2 j (Or.inl n)⟩⟩
  · rintro ⟨fixed, free⟩
    constructor
    · intro j edge
      rcases edge with p | ⟨_, blocked⟩
      · exact free.1 j p
      · exact False.elim (blocked fixed)
    · intro j edge
      rcases edge with n | ⟨_, blocked⟩
      · exact free.2 j n
      · exact False.elim (blocked fixed)

/-- Positive and negative discrete derivatives defined from the actual
    Boolean outputs. These definitions also cover constant rows. -/
def DerivativePositive (G : Network V) (x : V → Prop) (j i : V) : Prop :=
  (output G x i ↔ x j) ∧ (output G (flip x j) i ↔ ¬ x j)

def DerivativeNegative (G : Network V) (x : V → Prop) (j i : V) : Prop :=
  (output G x i ↔ ¬ x j) ∧ (output G (flip x j) i ↔ x j)

/-- Nonzero actual derivatives have exactly one signed input and its other
    required literals are satisfied, even in a network that permits constant
    false rows represented by contradictory literals. -/
theorem derivative_positive_local (G : Network V) (x : V → Prop) (j i : V)
    (derivative : DerivativePositive G x j i) :
    positiveLocal G x j i ∧ ¬ G.negative j i := by
  classical
  obtain ⟨same, opposite⟩ := derivative
  have changed : ¬ (output G x i ↔ output G (flip x j) i) := by
    intro eq
    have impossible := same.symm.trans (eq.trans opposite)
    exact (fun h : x j => (impossible.mp h) h) (impossible.mpr (fun h => (impossible.mp h) h))
  have noNegative : ¬ G.negative j i := by
    intro arc
    by_cases state : x j
    · exact ((same.mpr state).2 j arc) state
    · have out := opposite.mpr state
      have h := out.2 j arc
      simp [flip, state] at h
  exact ⟨(changed_output_local G x j i changed).resolve_right (fun h => noNegative h.1), noNegative⟩

theorem derivative_negative_local (G : Network V) (x : V → Prop) (j i : V)
    (derivative : DerivativeNegative G x j i) :
    negativeLocal G x j i ∧ ¬ G.positive j i := by
  classical
  obtain ⟨opposite, same⟩ := derivative
  have changed : ¬ (output G x i ↔ output G (flip x j) i) := by
    intro eq
    have impossible := same.symm.trans (eq.symm.trans opposite)
    exact (fun h : x j => (impossible.mp h) h) (impossible.mpr (fun h => (impossible.mp h) h))
  have noPositive : ¬ G.positive j i := by
    intro arc
    by_cases state : x j
    · have out := same.mpr state
      have h := out.1 j arc
      simp [flip, state] at h
    · exact state ((opposite.mpr state).1 j arc)
  exact ⟨(changed_output_local G x j i changed).resolve_left (fun h => noPositive h.1), noPositive⟩

/-- Conversely, a local conjunction literal with no opposing input has its
    specified discrete derivative. -/
theorem local_positive_derivative (G : Network V) (x : V → Prop) (j i : V)
    (active : positiveLocal G x j i) (noNegative : ¬ G.negative j i) : DerivativePositive G x j i := by
  classical
  have outputIff (state : V → Prop) (localEdge : positiveLocal G state j i) : output G state i ↔ state j := by
    constructor
    · intro out
      exact out.1 j localEdge.1
    · intro stateJ
      constructor
      · intro k edge
        by_cases eq : k = j
        · subst k; exact stateJ
        · exact localEdge.2.1 k eq edge
      · intro k edge
        by_cases eq : k = j
        · subst k; exact False.elim (noNegative edge)
        · exact localEdge.2.2 k eq edge
  have atFlip : positiveLocal G (flip x j) j i :=
    ⟨active.1, fun k ne edge => by simpa [flip, ne] using active.2.1 k ne edge,
      fun k ne edge => by simpa [flip, ne] using active.2.2 k ne edge⟩
  exact ⟨outputIff x active, by simpa [flip] using outputIff (flip x j) atFlip⟩

theorem local_negative_derivative (G : Network V) (x : V → Prop) (j i : V)
    (active : negativeLocal G x j i) (noPositive : ¬ G.positive j i) : DerivativeNegative G x j i := by
  classical
  have outputIff (state : V → Prop) (localEdge : negativeLocal G state j i) : output G state i ↔ ¬ state j := by
    constructor
    · intro out
      exact out.2 j localEdge.1
    · intro stateJ
      constructor
      · intro k edge
        by_cases eq : k = j
        · subst k; exact False.elim (noPositive edge)
        · exact localEdge.2.1 k eq edge
      · intro k edge
        by_cases eq : k = j
        · subst k; exact stateJ
        · exact localEdge.2.2 k eq edge
  have atFlip : negativeLocal G (flip x j) j i :=
    ⟨active.1, fun k ne edge => by simpa [flip, ne] using active.2.1 k ne edge,
      fun k ne edge => by simpa [flip, ne] using active.2.2 k ne edge⟩
  exact ⟨outputIff x active, by simpa [flip] using outputIff (flip x j) atFlip⟩

/-- Discrete derivatives on a restricted face lift with exactly their signs. -/
theorem restrict_positive_derivative (G : Network V) (S values : V → Prop)
    (x : {j : V // ¬ S j} → Prop) (j i : {j : V // ¬ S j}) :
    DerivativePositive (restrictNetwork G S values) x j i ↔
      DerivativePositive G (faceState S values x) j.val i.val := by
  classical
  simp only [DerivativePositive, restrictNetwork_output, faceState_flip]
  have eq : faceState S values x j.val = x j := by simp [faceState, j.property]
  rw [eq]

theorem restrict_negative_derivative (G : Network V) (S values : V → Prop)
    (x : {j : V // ¬ S j} → Prop) (j i : {j : V // ¬ S j}) :
    DerivativeNegative (restrictNetwork G S values) x j i ↔
      DerivativeNegative G (faceState S values x) j.val i.val := by
  classical
  simp only [DerivativeNegative, restrictNetwork_output, faceState_flip]
  have eq : faceState S values x j.val = x j := by simp [faceState, j.property]
  rw [eq]

/-- Conjunction of inputs to a row from vertices other than a single deleted vertex. -/
def partialOutput (G : Network V) (v : V) (x : {j : V // j ≠ v} → Prop) (i : V) : Prop :=
  (∀ j : {j : V // j ≠ v}, G.positive j.val i → x j) ∧
    (∀ j : {j : V // j ≠ v}, G.negative j.val i → ¬ x j)

/-- Substitute a deleted vertex with exclusively positive outgoing literals. -/
def substitutePositive (G : Network V) (v : V) : Network {j : V // j ≠ v} where
  positive j i := G.positive j.val i.val ∨ (G.positive v i.val ∧ G.positive j.val v)
  negative j i := G.negative j.val i.val ∨ (G.positive v i.val ∧ G.negative j.val v)

noncomputable def substitutionLift (G : Network V) (v : V)
    (x : {j : V // j ≠ v} → Prop) : V → Prop :=
  faceState (fun i => i = v) (fun _ => partialOutput G v x v) x

/-- The original row at a lifted state has exactly its free literals and,
    when the deleted vertex is a positive input, that vertex's substituted row. -/
theorem substitution_original_output (G : Network V) (v : V)
    (x : {j : V // j ≠ v} → Prop) (i : V)
    (noNegative : ¬ G.negative v i) :
    output G (substitutionLift G v x) i ↔
      partialOutput G v x i ∧ (G.positive v i → partialOutput G v x v) := by
  classical
  constructor
  · intro out
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro j edge
      simpa [substitutionLift, faceState, j.property] using out.1 j.val edge
    · intro j edge
      simpa [substitutionLift, faceState, j.property] using out.2 j.val edge
    · intro edge
      simpa [substitutionLift, faceState] using out.1 v edge
  · rintro ⟨⟨positiveFree, negativeFree⟩, deleted⟩
    constructor
    · intro j edge
      by_cases eq : j = v
      · subst j
        simpa [substitutionLift, faceState] using deleted edge
      · simpa [substitutionLift, faceState, eq] using positiveFree ⟨j, eq⟩ edge
    · intro j edge
      by_cases eq : j = v
      · subst j
        exact False.elim (noNegative edge)
      · simpa [substitutionLift, faceState, eq] using negativeFree ⟨j, eq⟩ edge

/-- Conjunction substitution preserves each free row's output at the lift. -/
theorem substitution_output (G : Network V) (v : V)
    (x : {j : V // j ≠ v} → Prop) (i : {j : V // j ≠ v})
    (noNegative : ¬ G.negative v i.val) :
    output (substitutePositive G v) x i ↔ output G (substitutionLift G v x) i.val := by
  rw [substitution_original_output G v x i.val noNegative]
  constructor
  · intro out
    refine ⟨⟨fun j edge => out.1 j (Or.inl edge),
      fun j edge => out.2 j (Or.inl edge)⟩, ?_⟩
    intro edge
    exact ⟨fun j p => out.1 j (Or.inr ⟨edge, p⟩),
      fun j n => out.2 j (Or.inr ⟨edge, n⟩)⟩
  · rintro ⟨⟨positiveFree, negativeFree⟩, deleted⟩
    constructor
    · intro j edge
      rcases edge with edge | ⟨vToI, jToV⟩
      · exact positiveFree j edge
      · exact (deleted vToI).1 j jToV
    · intro j edge
      rcases edge with edge | ⟨vToI, jToV⟩
      · exact negativeFree j edge
      · exact (deleted vToI).2 j jToV

/-- A fixed point of the positively substituted system lifts to the original,
    and a fixed point of the lifted system is fixed on every remaining row. -/
theorem substitution_fixed_iff (G : Network V) (v : V)
    (x : {j : V // j ≠ v} → Prop)
    (noNegative : ∀ i, ¬ G.negative v i) (noLoop : ¬ G.positive v v) :
    fixed (substitutePositive G v) x ↔ fixed G (substitutionLift G v x) := by
  classical
  constructor
  · intro fixedFree i
    by_cases eq : i = v
    · subst i
      rw [substitution_original_output G v x v (noNegative v)]
      simp [noLoop, substitutionLift, faceState]
    · have reduced := fixedFree ⟨i, eq⟩
      rw [substitution_output G v x ⟨i, eq⟩ (noNegative i)] at reduced
      simpa [substitutionLift, faceState, eq] using reduced
  · intro fixedOriginal i
    rw [substitution_output G v x i (noNegative i.val)]
    simpa [substitutionLift, faceState, i.property] using fixedOriginal i.val

/-- Lift a reduced state with the deleted coordinate set to true, so every
    original positive outgoing literal of that coordinate is satisfied. -/
noncomputable def positiveLocalLift (v : V) (x : {j : V // j ≠ v} → Prop) : V → Prop :=
  faceState (fun j => j = v) (fun _ => True) x

def LocalRequirements (G : Network V) (x : V → Prop) (j i : V) : Prop :=
  (∀ k, k ≠ j → G.positive k i → x k) ∧
    (∀ k, k ≠ j → G.negative k i → ¬ x k)

/-- The local requirements for an original edge survive positive substitution. -/
theorem substitution_direct_requirements (G : Network V) (v : V)
    (x : {j : V // j ≠ v} → Prop) (j i : {j : V // j ≠ v})
    (noNegative : ∀ a, ¬ G.negative v a)
    (active : LocalRequirements (substitutePositive G v) x j i) :
    LocalRequirements G (positiveLocalLift v x) j.val i.val := by
  classical
  constructor
  · intro k ne edge
    by_cases eq : k = v
    · simp [positiveLocalLift, faceState, eq]
    · have subNe : (⟨k, eq⟩ : {j : V // j ≠ v}) ≠ j := fun h => ne (congrArg Subtype.val h)
      simpa [positiveLocalLift, faceState, eq] using active.1 ⟨k, eq⟩ subNe (Or.inl edge)
  · intro k ne edge
    by_cases eq : k = v
    · subst k
      exact False.elim (noNegative i.val edge)
    · have subNe : (⟨k, eq⟩ : {j : V // j ≠ v}) ≠ j := fun h => ne (congrArg Subtype.val h)
      simpa [positiveLocalLift, faceState, eq] using active.2 ⟨k, eq⟩ subNe (Or.inl edge)

/-- Inherited literals give an active edge into the deleted vertex followed
    by an active positive edge from it to the original target. -/
theorem substitution_path_requirements (G : Network V) (v : V)
    (x : {j : V // j ≠ v} → Prop) (j i : {j : V // j ≠ v})
    (noNegative : ∀ a, ¬ G.negative v a) (noLoop : ¬ G.positive v v)
    (indirect : G.positive v i.val) (active : LocalRequirements (substitutePositive G v) x j i)
    (noDirectPositive : ¬ G.positive j.val i.val) (noDirectNegative : ¬ G.negative j.val i.val) :
    LocalRequirements G (positiveLocalLift v x) j.val v ∧
      positiveLocal G (positiveLocalLift v x) v i.val := by
  classical
  constructor
  · constructor
    · intro k ne edge
      by_cases eq : k = v
      · subst k
        exact False.elim (noLoop edge)
      · have subNe : (⟨k, eq⟩ : {j : V // j ≠ v}) ≠ j := fun h => ne (congrArg Subtype.val h)
        simpa [positiveLocalLift, faceState, eq] using active.1 ⟨k, eq⟩ subNe (Or.inr ⟨indirect, edge⟩)
    · intro k ne edge
      by_cases eq : k = v
      · subst k
        exact False.elim (noNegative v edge)
      · have subNe : (⟨k, eq⟩ : {j : V // j ≠ v}) ≠ j := fun h => ne (congrArg Subtype.val h)
        simpa [positiveLocalLift, faceState, eq] using active.2 ⟨k, eq⟩ subNe (Or.inr ⟨indirect, edge⟩)
  · refine ⟨indirect, ?_, ?_⟩
    · intro k ne edge
      have diff : k ≠ j.val := fun eq => noDirectPositive (eq ▸ edge)
      exact (substitution_direct_requirements G v x j i noNegative active).1 k diff edge
    · intro k ne edge
      have diff : k ≠ j.val := fun eq => noDirectNegative (eq ▸ edge)
      exact (substitution_direct_requirements G v x j i noNegative active).2 k diff edge

/-- A positive reduced local edge is either an original positive local edge
    or a pair of positive original local edges at the common lifted state. -/
theorem substitution_positive_local (G : Network V) (v : V)
    (x : {j : V // j ≠ v} → Prop) (j i : {j : V // j ≠ v})
    (noNegative : ∀ a, ¬ G.negative v a) (noLoop : ¬ G.positive v v)
    (active : positiveLocal (substitutePositive G v) x j i)
    (disjoint : ¬ (substitutePositive G v).negative j i) :
    positiveLocal G (positiveLocalLift v x) j.val i.val ∨
      (positiveLocal G (positiveLocalLift v x) j.val v ∧ positiveLocal G (positiveLocalLift v x) v i.val) := by
  classical
  by_cases direct : G.positive j.val i.val
  · exact Or.inl ⟨direct, substitution_direct_requirements G v x j i noNegative active.2⟩
  · rcases active.1 with direct' | ⟨indirect, source⟩
    · exact False.elim (direct direct')
    · have path := substitution_path_requirements G v x j i noNegative noLoop indirect active.2
        direct (fun negative => disjoint (Or.inl negative))
      exact Or.inr ⟨⟨source, path.1⟩, path.2⟩

/-- A negative reduced local edge lifts to a negative original edge or a
    negative edge followed by a positive one at the same state. -/
theorem substitution_negative_local (G : Network V) (v : V)
    (x : {j : V // j ≠ v} → Prop) (j i : {j : V // j ≠ v})
    (noNegative : ∀ a, ¬ G.negative v a) (noLoop : ¬ G.positive v v)
    (active : negativeLocal (substitutePositive G v) x j i)
    (disjoint : ¬ (substitutePositive G v).positive j i) :
    negativeLocal G (positiveLocalLift v x) j.val i.val ∨
      (negativeLocal G (positiveLocalLift v x) j.val v ∧ positiveLocal G (positiveLocalLift v x) v i.val) := by
  classical
  by_cases direct : G.negative j.val i.val
  · exact Or.inl ⟨direct, substitution_direct_requirements G v x j i noNegative active.2⟩
  · rcases active.1 with direct' | ⟨indirect, source⟩
    · exact False.elim (direct direct')
    · have path := substitution_path_requirements G v x j i noNegative noLoop indirect active.2
        (fun positive => disjoint (Or.inl positive)) direct
      exact Or.inr ⟨⟨source, path.1⟩, path.2⟩

/-- A vertex with exactly one signed input can be substituted through a
    negative outgoing edge because the complement of a literal is a literal. -/
def substituteNegativeUnary (G : Network V) (v : V) (u : {j : V // j ≠ v})
    (negative : Bool) : Network {j : V // j ≠ v} where
  positive j i := G.positive j.val i.val ∨ (G.negative v i.val ∧ j = u ∧ negative = true)
  negative j i := G.negative j.val i.val ∨ (G.negative v i.val ∧ j = u ∧ negative = false)

def unaryValue (x : {j : V // j ≠ v} → Prop) (u : {j : V // j ≠ v})
    (negative : Bool) : Prop := if negative then ¬ x u else x u

noncomputable def unarySubstitutionLift (v : V) (u : {j : V // j ≠ v})
    (negative : Bool) (x : {j : V // j ≠ v} → Prop) : V → Prop :=
  faceState (fun j => j = v) (fun _ => unaryValue x u negative) x

theorem unary_original_output (G : Network V) (v : V) (u : {j : V // j ≠ v})
    (negative : Bool) (x : {j : V // j ≠ v} → Prop) (i : V)
    (noPositive : ¬ G.positive v i) :
    output G (unarySubstitutionLift v u negative x) i ↔
      partialOutput G v x i ∧ (G.negative v i → ¬ unaryValue x u negative) := by
  classical
  constructor
  · intro out
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro j edge
      simpa [unarySubstitutionLift, faceState, j.property] using out.1 j.val edge
    · intro j edge
      simpa [unarySubstitutionLift, faceState, j.property] using out.2 j.val edge
    · intro edge
      simpa [unarySubstitutionLift, faceState] using out.2 v edge
  · rintro ⟨⟨positiveFree, negativeFree⟩, deleted⟩
    constructor
    · intro j edge
      by_cases eq : j = v
      · subst j
        exact False.elim (noPositive edge)
      · simpa [unarySubstitutionLift, faceState, eq] using positiveFree ⟨j, eq⟩ edge
    · intro j edge
      by_cases eq : j = v
      · subst j
        simpa [unarySubstitutionLift, faceState] using deleted edge
      · simpa [unarySubstitutionLift, faceState, eq] using negativeFree ⟨j, eq⟩ edge

theorem unary_substitution_output (G : Network V) (v : V) (u : {j : V // j ≠ v})
    (negative : Bool) (x : {j : V // j ≠ v} → Prop) (i : {j : V // j ≠ v})
    (noPositive : ¬ G.positive v i.val) :
    output (substituteNegativeUnary G v u negative) x i ↔
      output G (unarySubstitutionLift v u negative x) i.val := by
  classical
  rw [unary_original_output G v u negative x i.val noPositive]
  constructor
  · intro out
    refine ⟨⟨fun j edge => out.1 j (Or.inl edge), fun j edge => out.2 j (Or.inl edge)⟩, ?_⟩
    intro edge
    cases negative
    · simpa [unaryValue] using out.2 u (Or.inr ⟨edge, rfl, rfl⟩)
    · simpa [unaryValue] using out.1 u (Or.inr ⟨edge, rfl, rfl⟩)
  · rintro ⟨⟨positiveFree, negativeFree⟩, deleted⟩
    constructor
    · intro j edge
      rcases edge with direct | ⟨indirect, eq, sign⟩
      · exact positiveFree j direct
      · subst j
        subst negative
        simpa [unaryValue] using deleted indirect
    · intro j edge
      rcases edge with direct | ⟨indirect, eq, sign⟩
      · exact negativeFree j direct
      · subst j
        subst negative
        simpa [unaryValue] using deleted indirect

/-- The deleted vertex's own row is satisfied at its lift when it is unary. -/
theorem unary_lift_value (G : Network V) (v : V) (u : {j : V // j ≠ v})
    (negative : Bool) (x : {j : V // j ≠ v} → Prop)
    (positiveInput : ∀ j, G.positive j v ↔ j = u.val ∧ negative = false)
    (negativeInput : ∀ j, G.negative j v ↔ j = u.val ∧ negative = true) :
    output G (unarySubstitutionLift v u negative x) v ↔ unaryValue x u negative := by
  classical
  cases negative with
  | false =>
    simp only [unaryValue, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro out
      simpa [unarySubstitutionLift, faceState, u.property] using out.1 u.val ((positiveInput u.val).mpr ⟨rfl, rfl⟩)
    · intro value
      constructor
      · intro j edge
        obtain ⟨eq, _⟩ := (positiveInput j).mp edge
        subst j
        simpa [unarySubstitutionLift, faceState, u.property] using value
      · intro j edge
        exact False.elim (Bool.noConfusion ((negativeInput j).mp edge).2)
  | true =>
    simp only [unaryValue, ↓reduceIte]
    constructor
    · intro out
      simpa [unarySubstitutionLift, faceState, u.property] using out.2 u.val ((negativeInput u.val).mpr ⟨rfl, rfl⟩)
    · intro value
      constructor
      · intro j edge
        exact False.elim (Bool.noConfusion ((positiveInput j).mp edge).2)
      · intro j edge
        obtain ⟨eq, _⟩ := (negativeInput j).mp edge
        subst j
        simpa [unarySubstitutionLift, faceState, u.property] using value

/-- The negative-outgoing unary reduction preserves all fixed points. -/
theorem unary_substitution_fixed_iff (G : Network V) (v : V) (u : {j : V // j ≠ v})
    (negative : Bool) (x : {j : V // j ≠ v} → Prop)
    (noPositive : ∀ i, ¬ G.positive v i)
    (positiveInput : ∀ j, G.positive j v ↔ j = u.val ∧ negative = false)
    (negativeInput : ∀ j, G.negative j v ↔ j = u.val ∧ negative = true) :
    fixed (substituteNegativeUnary G v u negative) x ↔
      fixed G (unarySubstitutionLift v u negative x) := by
  classical
  constructor
  · intro fixedFree i
    by_cases eq : i = v
    · subst i
      simpa [unarySubstitutionLift, faceState] using unary_lift_value G v u negative x positiveInput negativeInput
    · have reduced := fixedFree ⟨i, eq⟩
      rw [unary_substitution_output G v u negative x ⟨i, eq⟩ (noPositive i)] at reduced
      simpa [unarySubstitutionLift, faceState, eq] using reduced
  · intro fixedOriginal i
    rw [unary_substitution_output G v u negative x i (noPositive i.val)]
    simpa [unarySubstitutionLift, faceState, i.property] using fixedOriginal i.val

/-- Lift a reduced state with the deleted coordinate false, satisfying its
    negative outgoing literals at every target. -/
noncomputable def negativeLocalLift (v : V) (x : {j : V // j ≠ v} → Prop) : V → Prop :=
  faceState (fun j => j = v) (fun _ => False) x

theorem unary_direct_requirements (G : Network V) (v : V) (u : {j : V // j ≠ v})
    (negative : Bool) (x : {j : V // j ≠ v} → Prop) (j i : {j : V // j ≠ v})
    (noPositive : ∀ a, ¬ G.positive v a)
    (active : LocalRequirements (substituteNegativeUnary G v u negative) x j i) :
    LocalRequirements G (negativeLocalLift v x) j.val i.val := by
  classical
  constructor
  · intro k ne edge
    by_cases eq : k = v
    · subst k
      exact False.elim (noPositive i.val edge)
    · have subNe : (⟨k, eq⟩ : {j : V // j ≠ v}) ≠ j := fun h => ne (congrArg Subtype.val h)
      simpa [negativeLocalLift, faceState, eq] using active.1 ⟨k, eq⟩ subNe (Or.inl edge)
  · intro k ne edge
    by_cases eq : k = v
    · simp [negativeLocalLift, faceState, eq]
    · have subNe : (⟨k, eq⟩ : {j : V // j ≠ v}) ≠ j := fun h => ne (congrArg Subtype.val h)
      simpa [negativeLocalLift, faceState, eq] using active.2 ⟨k, eq⟩ subNe (Or.inl edge)

theorem unary_outgoing_local (G : Network V) (v : V) (u : {j : V // j ≠ v})
    (negative : Bool) (x : {j : V // j ≠ v} → Prop) (j i : {j : V // j ≠ v})
    (noPositive : ∀ a, ¬ G.positive v a)
    (active : LocalRequirements (substituteNegativeUnary G v u negative) x j i)
    (indirect : G.negative v i.val)
    (noDirectPositive : ¬ G.positive j.val i.val) (noDirectNegative : ¬ G.negative j.val i.val) :
    negativeLocal G (negativeLocalLift v x) v i.val := by
  refine ⟨indirect, ?_, ?_⟩
  · intro k _ edge
    have diff : k ≠ j.val := fun eq => noDirectPositive (eq ▸ edge)
    exact (unary_direct_requirements G v u negative x j i noPositive active).1 k diff edge
  · intro k _ edge
    have diff : k ≠ j.val := fun eq => noDirectNegative (eq ▸ edge)
    exact (unary_direct_requirements G v u negative x j i noPositive active).2 k diff edge

theorem unary_input_requirements (G : Network V) (v : V) (u : {j : V // j ≠ v})
    (negative : Bool) (x : V → Prop)
    (positiveInput : ∀ j, G.positive j v ↔ j = u.val ∧ negative = false)
    (negativeInput : ∀ j, G.negative j v ↔ j = u.val ∧ negative = true) :
    LocalRequirements G x u.val v := by
  constructor
  · intro k ne edge
    exact False.elim (ne ((positiveInput k).mp edge).1)
  · intro k ne edge
    exact False.elim (ne ((negativeInput k).mp edge).1)

theorem unary_substitution_positive_local (G : Network V) (v : V) (u : {j : V // j ≠ v})
    (negative : Bool) (x : {j : V // j ≠ v} → Prop) (j i : {j : V // j ≠ v})
    (noPositive : ∀ a, ¬ G.positive v a)
    (positiveInput : ∀ j, G.positive j v ↔ j = u.val ∧ negative = false)
    (negativeInput : ∀ j, G.negative j v ↔ j = u.val ∧ negative = true)
    (active : positiveLocal (substituteNegativeUnary G v u negative) x j i)
    (disjoint : ¬ (substituteNegativeUnary G v u negative).negative j i) :
    positiveLocal G (negativeLocalLift v x) j.val i.val ∨
      (negativeLocal G (negativeLocalLift v x) j.val v ∧ negativeLocal G (negativeLocalLift v x) v i.val) := by
  classical
  by_cases direct : G.positive j.val i.val
  · exact Or.inl ⟨direct, unary_direct_requirements G v u negative x j i noPositive active.2⟩
  · rcases active.1 with direct' | ⟨indirect, eq, sign⟩
    · exact False.elim (direct direct')
    · subst j
      exact Or.inr ⟨⟨(negativeInput u.val).mpr ⟨rfl, sign⟩,
        unary_input_requirements G v u negative _ positiveInput negativeInput⟩,
        unary_outgoing_local G v u negative x u i noPositive active.2 indirect direct
          (fun n => disjoint (Or.inl n))⟩

theorem unary_substitution_negative_local (G : Network V) (v : V) (u : {j : V // j ≠ v})
    (negative : Bool) (x : {j : V // j ≠ v} → Prop) (j i : {j : V // j ≠ v})
    (noPositive : ∀ a, ¬ G.positive v a)
    (positiveInput : ∀ j, G.positive j v ↔ j = u.val ∧ negative = false)
    (negativeInput : ∀ j, G.negative j v ↔ j = u.val ∧ negative = true)
    (active : negativeLocal (substituteNegativeUnary G v u negative) x j i)
    (disjoint : ¬ (substituteNegativeUnary G v u negative).positive j i) :
    negativeLocal G (negativeLocalLift v x) j.val i.val ∨
      (positiveLocal G (negativeLocalLift v x) j.val v ∧ negativeLocal G (negativeLocalLift v x) v i.val) := by
  classical
  by_cases direct : G.negative j.val i.val
  · exact Or.inl ⟨direct, unary_direct_requirements G v u negative x j i noPositive active.2⟩
  · rcases active.1 with direct' | ⟨indirect, eq, sign⟩
    · exact False.elim (direct direct')
    · subst j
      exact Or.inr ⟨⟨(positiveInput u.val).mpr ⟨rfl, sign⟩,
        unary_input_requirements G v u negative _ positiveInput negativeInput⟩,
        unary_outgoing_local G v u negative x u i noPositive active.2 indirect
          (fun p => disjoint (Or.inl p)) direct⟩

/-- Directed walks with a Boolean sign equal to the parity of negative edges. -/
inductive SignedWalk (positive negative : V → V → Prop) : V → V → Bool → Prop where
  | nil (u : V) : SignedWalk positive negative u u false
  | pos {u v w : V} {parity : Bool} : positive u v →
      SignedWalk positive negative v w parity → SignedWalk positive negative u w parity
  | neg {u v w : V} {parity : Bool} : negative u v →
      SignedWalk positive negative v w parity → SignedWalk positive negative u w (!parity)

/-- Reinterpret a signed walk using edge-wise inclusion, preserving parity. -/
theorem SignedWalk.map_edges {positive negative positive' negative' : V → V → Prop}
    {u v : V} {parity : Bool} (walk : SignedWalk positive negative u v parity)
    (positiveMap : ∀ a b, positive a b → positive' a b)
    (negativeMap : ∀ a b, negative a b → negative' a b) : SignedWalk positive' negative' u v parity := by
  induction walk with
  | nil u => exact SignedWalk.nil u
  | pos edge tail ih => exact SignedWalk.pos (positiveMap _ _ edge) ih
  | neg edge tail ih => exact SignedWalk.neg (negativeMap _ _ edge) ih

/-- A signed walk with its successive source vertices retained. -/
inductive MarkedWalk (positive negative : V → V → Prop) : V → V → List V → Bool → Prop where
  | nil (u : V) : MarkedWalk positive negative u u [] false
  | pos {u v w : V} {vertices : List V} {parity : Bool} : positive u v →
      MarkedWalk positive negative v w vertices parity → MarkedWalk positive negative u w (u :: vertices) parity
  | neg {u v w : V} {vertices : List V} {parity : Bool} : negative u v →
      MarkedWalk positive negative v w vertices parity → MarkedWalk positive negative u w (u :: vertices) (!parity)

theorem SignedWalk.marked {positive negative : V → V → Prop} {u v : V} {parity : Bool}
    (walk : SignedWalk positive negative u v parity) :
    ∃ vertices, MarkedWalk positive negative u v vertices parity := by
  induction walk with
  | nil u => exact ⟨[], MarkedWalk.nil u⟩
  | pos edge tail ih =>
    obtain ⟨vertices, marked⟩ := ih
    exact ⟨_, MarkedWalk.pos edge marked⟩
  | neg edge tail ih =>
    obtain ⟨vertices, marked⟩ := ih
    exact ⟨_, MarkedWalk.neg edge marked⟩

theorem MarkedWalk.unmarked {positive negative : V → V → Prop} {u v : V}
    {vertices : List V} {parity : Bool} (walk : MarkedWalk positive negative u v vertices parity) :
    SignedWalk positive negative u v parity := by
  induction walk with
  | nil u => exact SignedWalk.nil u
  | pos edge tail ih => exact SignedWalk.pos edge ih
  | neg edge tail ih => exact SignedWalk.neg edge ih

/-- Split a walk at an occurrence of a source vertex. -/
theorem MarkedWalk.split_at_source {positive negative : V → V → Prop} {u v : V}
    {vertices : List V} {parity : Bool}
    (walk : MarkedWalk positive negative u v vertices parity) (middle : V) (member : middle ∈ vertices) :
    ∃ left right p q, vertices = left ++ right ∧ right ≠ [] ∧
      MarkedWalk positive negative u middle left p ∧ MarkedWalk positive negative middle v right q ∧
      parity = (p ^^ q) := by
  induction walk with
  | nil u => simp at member
  | @pos a b c vertices parity edge tail ih =>
    rcases List.mem_cons.mp member with eq | rest
    · subst middle
      exact ⟨[], a :: vertices, false, parity, rfl, by simp, MarkedWalk.nil a,
        MarkedWalk.pos edge tail, by simp⟩
    · obtain ⟨left, right, p, q, same, nonempty, firstPart, suffix, sign⟩ := ih rest
      exact ⟨a :: left, right, p, q, by simp [same], nonempty, MarkedWalk.pos edge firstPart, suffix, sign⟩
  | @neg a b c vertices parity edge tail ih =>
    rcases List.mem_cons.mp member with eq | rest
    · subst middle
      exact ⟨[], a :: vertices, false, !parity, rfl, by simp, MarkedWalk.nil a,
        MarkedWalk.neg edge tail, by simp⟩
    · obtain ⟨left, right, p, q, same, nonempty, firstPart, suffix, sign⟩ := ih rest
      refine ⟨a :: left, right, !p, q, by simp [same], nonempty, MarkedWalk.neg edge firstPart, suffix, ?_⟩
      rw [sign]
      cases p <;> cases q <;> rfl

/-- A repeated vertex splits a walk into a nonempty closed walk and a shorter
    walk with the original endpoints. The two signs multiply to the old sign. -/
theorem MarkedWalk.split_repetition {positive negative : V → V → Prop} {u v : V}
    {vertices : List V} {parity : Bool}
    (walk : MarkedWalk positive negative u v vertices parity) (repeatedSources : ¬ vertices.Nodup) :
    ∃ middle cycle rest p q, 0 < cycle.length ∧ 0 < rest.length ∧
      cycle.length + rest.length = vertices.length ∧
      MarkedWalk positive negative middle middle cycle p ∧ MarkedWalk positive negative u v rest q ∧
      parity = (p ^^ q) := by
  classical
  induction walk with
  | nil u => simp at repeatedSources
  | @pos a b c vertices parity edge tail ih =>
    by_cases appears : a ∈ vertices
    · obtain ⟨left, right, p, q, same, nonempty, firstPart, suffix, sign⟩ := tail.split_at_source a appears
      refine ⟨a, a :: left, right, p, q, by simp, List.length_pos_iff.mpr nonempty,
        ?_, MarkedWalk.pos edge firstPart, suffix, sign⟩
      simp [same]
      omega
    · have repeated : ¬ vertices.Nodup := fun h => repeatedSources (List.nodup_cons.mpr ⟨appears, h⟩)
      obtain ⟨middle, cycle, rest, p, q, hc, hr, size, closed, remainder, sign⟩ := ih repeated
      exact ⟨middle, cycle, a :: rest, p, q, hc, by simp, by simp; omega,
        closed, MarkedWalk.pos edge remainder, sign⟩
  | @neg a b c vertices parity edge tail ih =>
    by_cases appears : a ∈ vertices
    · obtain ⟨left, right, p, q, same, nonempty, firstPart, suffix, sign⟩ := tail.split_at_source a appears
      refine ⟨a, a :: left, right, !p, q, by simp, List.length_pos_iff.mpr nonempty,
        ?_, MarkedWalk.neg edge firstPart, suffix, ?_⟩
      · simp [same]
        omega
      · rw [sign]
        cases p <;> cases q <;> rfl
    · have repeated : ¬ vertices.Nodup := fun h => repeatedSources (List.nodup_cons.mpr ⟨appears, h⟩)
      obtain ⟨middle, cycle, rest, p, q, hc, hr, size, closed, remainder, sign⟩ := ih repeated
      refine ⟨middle, cycle, a :: rest, p, !q, hc, by simp, by simp; omega,
        closed, MarkedWalk.neg edge remainder, ?_⟩
      rw [sign]
      cases p <;> cases q <;> rfl

/-- A negative closed walk always contains a negative simple cycle. -/
theorem negative_walk_has_simple_cycle {positive negative : V → V → Prop} {u : V}
    (walk : SignedWalk positive negative u u true) :
    ∃ start vertices, vertices.Nodup ∧ MarkedWalk positive negative start start vertices true := by
  classical
  obtain ⟨vertices, marked⟩ := walk.marked
  suffices h : ∀ n, ∀ (start : V) (vertices : List V), vertices.length = n →
      MarkedWalk positive negative start start vertices true →
      ∃ start' vertices', vertices'.Nodup ∧ MarkedWalk positive negative start' start' vertices' true from
    h vertices.length u vertices rfl marked
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro start vertices length marked
    by_cases simple : vertices.Nodup
    · exact ⟨start, vertices, simple, marked⟩
    · obtain ⟨middle, cycle, rest, p, q, hc, hr, size, closed, remainder, sign⟩ := marked.split_repetition simple
      cases p <;> cases q
      · contradiction
      · exact ih rest.length (by omega) start rest rfl remainder
      · exact ih cycle.length (by omega) middle cycle rfl closed
      · contradiction

/-- A marked walk of negative sign is necessarily nonempty. -/
theorem MarkedWalk.negative_nonempty {positive negative : V → V → Prop} {u v : V}
    {vertices : List V} (walk : MarkedWalk positive negative u v vertices true) : vertices ≠ [] := by
  intro empty
  have sign : ∀ (p : Bool), MarkedWalk positive negative u v vertices p → vertices = [] → p = false := by
    intro p path empty'
    cases path with
    | nil => rfl
    | pos => simp at empty'
    | neg => simp at empty'
  exact Bool.noConfusion (sign true walk empty)

/-- Absence of simple local negative cycles in the conjunction local graph. -/
def NoNegativeCycle (G : Network V) : Prop :=
  ∀ (x : V → Prop) (start : V) (vertices : List V), vertices.Nodup →
    ¬ MarkedWalk (positiveLocal G x) (negativeLocal G x) start start vertices true

theorem no_negative_closed_walk (G : Network V) (noCycle : NoNegativeCycle G)
    (x : V → Prop) (start : V) :
    ¬ SignedWalk (positiveLocal G x) (negativeLocal G x) start start true := by
  intro walk
  obtain ⟨u, vertices, distinct, cycle⟩ := negative_walk_has_simple_cycle walk
  exact noCycle x u vertices distinct cycle

/-- Absence of simple negative cycles in the actual discrete derivative graph. -/
def NoDerivativeNegativeCycle (G : Network V) : Prop :=
  ∀ (x : V → Prop) (start : V) (vertices : List V), vertices.Nodup →
    ¬ MarkedWalk (DerivativePositive G x) (DerivativeNegative G x) start start vertices true

/-- Every signed derivative walk in a restricted face lifts to the original
    network at the same state and with the same sign. -/
theorem restrict_derivative_walk (G : Network V) (S values : V → Prop)
    (x : {j : V // ¬ S j} → Prop) (j i : {j : V // ¬ S j}) (parity : Bool)
    (walk : SignedWalk (DerivativePositive (restrictNetwork G S values) x)
      (DerivativeNegative (restrictNetwork G S values) x) j i parity) :
    SignedWalk (DerivativePositive G (faceState S values x))
      (DerivativeNegative G (faceState S values x)) j.val i.val parity := by
  induction walk with
  | nil u => exact SignedWalk.nil u.val
  | pos edge tail ih => exact SignedWalk.pos ((restrict_positive_derivative G S values x _ _).mp edge) ih
  | neg edge tail ih => exact SignedWalk.neg ((restrict_negative_derivative G S values x _ _).mp edge) ih

/-- Restricting coordinates cannot create a negative local cycle. -/
theorem restrict_no_negative_cycle (G : Network V) (S values : V → Prop)
    (noCycle : NoDerivativeNegativeCycle G) : NoDerivativeNegativeCycle (restrictNetwork G S values) := by
  intro x start vertices distinct cycle
  have lifted := restrict_derivative_walk G S values x start start true cycle.unmarked
  obtain ⟨u, sources, unique, negative⟩ := negative_walk_has_simple_cycle lifted
  exact noCycle (faceState S values x) u sources unique negative

/-- A fixed point in the restricted network yields a state on the original
    face that satisfies every free fixed-point equation. -/
theorem restrict_fixed_face (G : Network V) (S values : V → Prop)
    (x : {j : V // ¬ S j} → Prop) (h : fixed (restrictNetwork G S values) x) :
    (∀ i, S i → (faceState S values x i ↔ values i)) ∧
    (∀ i, ¬ S i → (output G (faceState S values x) i ↔ faceState S values x i)) := by
  classical
  constructor
  · intro i fixed
    simp [faceState, fixed]
  · intro i free
    have eq := h ⟨i, free⟩
    rw [restrictNetwork_output G S values x ⟨i, free⟩] at eq
    simpa [faceState, free] using eq

/-- The local lift preserves the sign and endpoints of every signed walk through
    nonconflicting reduced input literals. Contradictory rows have no actual
    local derivative, so they cannot contribute an opposing literal pair. -/
theorem substitution_signed_walk (G : Network V) (v : V)
    (x : {j : V // j ≠ v} → Prop) (j i : {j : V // j ≠ v}) (parity : Bool)
    (noNegative : ∀ a, ¬ G.negative v a) (noLoop : ¬ G.positive v v)
    (walk : SignedWalk
      (fun a b => positiveLocal (substitutePositive G v) x a b ∧ ¬ (substitutePositive G v).negative a b)
      (fun a b => negativeLocal (substitutePositive G v) x a b ∧ ¬ (substitutePositive G v).positive a b)
      j i parity) :
    SignedWalk (positiveLocal G (positiveLocalLift v x)) (negativeLocal G (positiveLocalLift v x))
      j.val i.val parity := by
  induction walk with
  | nil u => exact SignedWalk.nil u.val
  | @pos a b c parity edge tail ih =>
    rcases substitution_positive_local G v x a b noNegative noLoop edge.1 edge.2 with direct | ⟨first, second⟩
    · exact SignedWalk.pos direct ih
    · exact SignedWalk.pos first (SignedWalk.pos second ih)
  | @neg a b c parity edge tail ih =>
    rcases substitution_negative_local G v x a b noNegative noLoop edge.1 edge.2 with direct | ⟨first, second⟩
    · exact SignedWalk.neg direct ih
    · exact SignedWalk.neg first (SignedWalk.pos second ih)

/-- The unary negative-outgoing substitution also preserves signed walks,
    including their endpoints and sign parity. -/
theorem unary_substitution_signed_walk (G : Network V) (v : V) (u : {j : V // j ≠ v})
    (negative : Bool) (x : {j : V // j ≠ v} → Prop) (j i : {j : V // j ≠ v})
    (parity : Bool) (noPositive : ∀ a, ¬ G.positive v a)
    (positiveInput : ∀ a, G.positive a v ↔ a = u.val ∧ negative = false)
    (negativeInput : ∀ a, G.negative a v ↔ a = u.val ∧ negative = true)
    (walk : SignedWalk
      (fun a b => positiveLocal (substituteNegativeUnary G v u negative) x a b ∧ ¬ (substituteNegativeUnary G v u negative).negative a b)
      (fun a b => negativeLocal (substituteNegativeUnary G v u negative) x a b ∧ ¬ (substituteNegativeUnary G v u negative).positive a b)
      j i parity) :
    SignedWalk (positiveLocal G (negativeLocalLift v x)) (negativeLocal G (negativeLocalLift v x))
      j.val i.val parity := by
  induction walk with
  | nil a => exact SignedWalk.nil a.val
  | @pos a b c parity edge tail ih =>
    rcases unary_substitution_positive_local G v u negative x a b noPositive positiveInput negativeInput edge.1 edge.2 with direct | ⟨first, second⟩
    · exact SignedWalk.pos direct ih
    · simpa only [Bool.not_not] using SignedWalk.neg first (SignedWalk.neg second ih)
  | @neg a b c parity edge tail ih =>
    rcases unary_substitution_negative_local G v u negative x a b noPositive positiveInput negativeInput edge.1 edge.2 with direct | ⟨first, second⟩
    · exact SignedWalk.neg direct ih
    · exact SignedWalk.pos first (SignedWalk.neg second ih)

/-- In a network with disjoint input signs, the actual derivative condition
    excludes every negative closed walk of local conjunction edges. -/
theorem no_local_negative_walk_of_derivative (G : Network V) (noCycle : NoDerivativeNegativeCycle G)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b) (x : V → Prop) (start : V) :
    ¬ SignedWalk (positiveLocal G x) (negativeLocal G x) start start true := by
  intro walk
  have mapped := walk.map_edges
    (fun a b edge => local_positive_derivative G x a b edge (disjoint a b edge.1))
    (fun a b edge => local_negative_derivative G x a b edge (fun p => disjoint a b p edge.1))
  obtain ⟨u, vertices, distinct, cycle⟩ := negative_walk_has_simple_cycle mapped
  exact noCycle x u vertices distinct cycle

/-- After positive substitution, every actual local negative cycle would
    lift to a negative closed walk in the original network. -/
theorem substitutePositive_no_negative_cycle (G : Network V) (v : V)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G)
    (noNegative : ∀ a, ¬ G.negative v a) (noLoop : ¬ G.positive v v) :
    NoDerivativeNegativeCycle (substitutePositive G v) := by
  intro x start vertices distinct cycle
  have mapped := cycle.unmarked.map_edges
    (fun a b edge => derivative_positive_local (substitutePositive G v) x a b edge)
    (fun a b edge => derivative_negative_local (substitutePositive G v) x a b edge)
  have lifted := substitution_signed_walk G v x start start true noNegative noLoop mapped
  exact no_local_negative_walk_of_derivative G noCycle disjoint (positiveLocalLift v x) start.val lifted

/-- The same exclusion applies to the negative-outgoing unary substitution. -/
theorem substituteNegativeUnary_no_negative_cycle (G : Network V) (v : V)
    (u : {j : V // j ≠ v}) (negative : Bool)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noPositive : ∀ a, ¬ G.positive v a)
    (positiveInput : ∀ a, G.positive a v ↔ a = u.val ∧ negative = false)
    (negativeInput : ∀ a, G.negative a v ↔ a = u.val ∧ negative = true) :
    NoDerivativeNegativeCycle (substituteNegativeUnary G v u negative) := by
  intro x start vertices distinct cycle
  have mapped := cycle.unmarked.map_edges
    (fun a b edge => derivative_positive_local (substituteNegativeUnary G v u negative) x a b edge)
    (fun a b edge => derivative_negative_local (substituteNegativeUnary G v u negative) x a b edge)
  have lifted := unary_substitution_signed_walk G v u negative x start start true noPositive positiveInput negativeInput mapped
  exact no_local_negative_walk_of_derivative G noCycle disjoint (negativeLocalLift v x) start.val lifted

inductive Reach (edge : V → V → Prop) : V → V → Prop where
  | refl (v : V) : Reach edge v v
  | cons {u v w : V} : edge u v → Reach edge v w → Reach edge u w

theorem Reach.trans {edge : V → V → Prop} {u v w : V}
    (p : Reach edge u v) (q : Reach edge v w) : Reach edge u w := by
  induction p with
  | refl => exact q
  | cons edge rest ih => exact Reach.cons edge (ih q)

theorem Reach.last_or_same {edge : V → V → Prop} {u v : V}
    (path : Reach edge u v) : u = v ∨ ∃ w, Reach edge u w ∧ edge w v := by
  induction path with
  | refl => exact Or.inl rfl
  | @cons a b c arc rest ih =>
    rcases ih with h | ⟨w, pre, last⟩
    · subst c
      exact Or.inr ⟨a, Reach.refl a, arc⟩
    · exact Or.inr ⟨w, Reach.cons arc pre, last⟩

/-- The output obtained by inheriting negative inputs along positive paths. -/
def expandedOutput (G : Network V) (x : V → Prop) (i : V) : Prop :=
  ∀ j k, Reach G.positive k i → G.negative j k → ¬ x j

/-- If the positive dependency relation is well founded, expanding all its
    equations preserves exactly the fixed points of the network. -/
theorem expanded_fixed_iff (G : Network V) (wf : WellFounded G.positive) (x : V → Prop) :
    fixed G x ↔ ∀ i, expandedOutput G x i ↔ x i := by
  constructor
  · intro h
    have trueAncestor : ∀ u v, Reach G.positive u v → x v → x u := by
      intro u v path
      induction path with
      | refl => exact fun hv => hv
      | @cons a b c edge rest ih =>
        intro hc
        exact ((h b).2 (ih hc)).1 a edge
    have expandedTrue : ∀ i, expandedOutput G x i → x i := by
      intro i
      induction i using wf.induction with
      | h i ih =>
        intro expanded
        apply (h i).1
        constructor
        · intro j edge
          apply ih j edge
          intro l k path neg
          exact expanded l k (Reach.trans path (Reach.cons edge (Reach.refl i))) neg
        · intro j neg
          exact expanded j i (Reach.refl i) neg
    intro i
    exact ⟨expandedTrue i, fun xi j k path neg => ((h k).2 (trueAncestor k i path xi)).2 j neg⟩
  · intro h i
    constructor
    · intro out
      apply (h i).1
      intro j k path neg
      rcases Reach.last_or_same path with eq | ⟨w, pre, edge⟩
      · subst k
        exact out.2 j neg
      · exact ((h w).2 (out.1 w edge)) j k pre neg
    · intro xi
      have expanded := (h i).2 xi
      constructor
      · intro w edge
        apply (h w).1
        intro j k path neg
        exact expanded j k (Reach.trans path (Reach.cons edge (Reach.refl i))) neg
      · intro j neg
        exact expanded j i (Reach.refl i) neg

/-- A positive path is a signed walk with positive parity. -/
theorem Reach.signed_positive {positive negative : V → V → Prop} {u v : V}
    (path : Reach positive u v) : SignedWalk positive negative u v false := by
  induction path with
  | refl u => exact SignedWalk.nil u
  | cons edge rest ih => exact SignedWalk.pos edge ih

theorem no_negative_positive_return (G : Network V) (noCycle : NoNegativeCycle G)
    (x : V → Prop) (u v : V) (edge : negativeLocal G x u v) :
    ¬ Reach (positiveLocal G x) v u := by
  intro path
  exact no_negative_closed_walk G noCycle x u (SignedWalk.neg edge path.signed_positive)

def acyclic (edge : V → V → Prop) : Prop :=
  ∀ u v, edge u v → ¬ Reach edge v u

/-- A set closed under taking at least one positive predecessor may all be set
    to zero. A fixed point on that face extends to the entire network. -/
theorem fixed_of_zero_face (G : Network V) (S : V → Prop) (x : V → Prop)
    (pred : ∀ i, S i → ∃ j, S j ∧ G.positive j i)
    (zero : ∀ i, S i → ¬ x i)
    (face : ∀ i, ¬ S i → (output G x i ↔ x i)) : fixed G x := by
  classical
  intro i
  by_cases h : S i
  · obtain ⟨j, hj, edge⟩ := pred i h
    have hno : ¬ output G x i := fun out => zero j hj (out.1 j edge)
    exact ⟨fun out => False.elim (hno out), fun xi => False.elim (zero i h xi)⟩
  · exact face i h

/-- Every nonempty zero face has a fixed point on its free coordinates. -/
def ZeroFacesFixed (G : Network V) : Prop :=
  ∀ S : V → Prop, (∃ i, S i) → ∃ x : V → Prop,
    (∀ i, S i → ¬ x i) ∧ (∀ i, ¬ S i → (output G x i ↔ x i))

/-- Fixed points of all lower-dimensional and-nets without negative local
    cycles imply fixed points on every proper zero face of the original network.
    The hypothesis is expressed on the subtype of remaining vertices. -/
theorem zero_faces_of_smaller_fixed (G : Network V) (noCycle : NoDerivativeNegativeCycle G)
    (smaller : ∀ S : V → Prop, (∃ i, S i) → ∀ H : Network {j : V // ¬ S j},
      NoDerivativeNegativeCycle H → ∃ x, fixed H x) : ZeroFacesFixed G := by
  intro S nonempty
  let values : V → Prop := fun _ => False
  have noRestricted := restrict_no_negative_cycle G S values noCycle
  obtain ⟨x, fixedRestricted⟩ := smaller S nonempty (restrictNetwork G S values) noRestricted
  obtain ⟨fixedFace, freeFace⟩ := restrict_fixed_face G S values x fixedRestricted
  exact ⟨faceState S values x, fun i fixed h => (fixedFace i fixed).mp h, freeFace⟩

/-- A minimum counterexample cannot have a constant row: fixing that coordinate
    would allow a fixed point of the remaining smaller system to lift. -/
theorem minimal_no_constant_row (G : Network V) (v : V) (value : Prop)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ S : V → Prop, (∃ i, S i) → ∀ H : Network {j : V // ¬ S j},
      NoDerivativeNegativeCycle H → ∃ x, fixed H x)
    (constant : ∀ x, output G x v ↔ value) : False := by
  classical
  let S : V → Prop := fun i => i = v
  let values : V → Prop := fun _ => value
  have noCycle' := restrict_no_negative_cycle G S values noCycle
  obtain ⟨x, fixed'⟩ := smaller S ⟨v, rfl⟩ (restrictNetwork G S values) noCycle'
  obtain ⟨fixedFace, freeFace⟩ := restrict_fixed_face G S values x fixed'
  apply noFixed (faceState S values x)
  intro i
  by_cases eq : S i
  · change i = v at eq
    subst i
    exact (constant _).trans (fixedFace v rfl).symm
  · exact freeFace i eq

/-- A minimum counterexample has an incoming edge to every nonempty proper
    vertex subset, which is the strong-connectivity constraint used in CNF. -/
theorem minimal_incoming_to_subset (G : Network V) (S : V → Prop)
    (nonempty : ∃ i, S i) (proper : ∃ i, ¬ S i)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ T : V → Prop, (∃ i, T i) → ∀ H : Network {j : V // ¬ T j},
      NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    ∃ j i, ¬ S j ∧ S i ∧ (G.positive j i ∨ G.negative j i) := by
  classical
  by_cases incoming : ∃ j i, ¬ S j ∧ S i ∧ (G.positive j i ∨ G.negative j i)
  · exact incoming
  · exfalso
    let outside : V → Prop := fun i => ¬ S i
    let values : V → Prop := fun _ => False
    obtain ⟨x, hx⟩ := smaller outside proper (restrictNetwork G outside values)
      (restrict_no_negative_cycle G outside values noCycle)
    let first : V → Prop := faceState outside values x
    have firstFixed : ∀ i, S i → (output G first i ↔ first i) := by
      intro i member
      exact (restrict_fixed_face G outside values x hx).2 i (fun absent => absent member)
    obtain ⟨y, hy⟩ := smaller S nonempty (restrictNetwork G S first)
      (restrict_no_negative_cycle G S first noCycle)
    obtain ⟨fixedS, freeS⟩ := restrict_fixed_face G S first y hy
    let final : V → Prop := faceState S first y
    apply noFixed final
    intro i
    by_cases member : S i
    · have inputsAgree : output G final i ↔ output G first i := by
        constructor <;> intro out <;> constructor
        · intro j edge
          by_cases memberJ : S j
          · exact (fixedS j memberJ).mp (out.1 j edge)
          · exact False.elim (incoming ⟨j, i, memberJ, member, Or.inl edge⟩)
        · intro j edge hj
          by_cases memberJ : S j
          · exact out.2 j edge ((fixedS j memberJ).mpr hj)
          · exact incoming ⟨j, i, memberJ, member, Or.inr edge⟩
        · intro j edge
          by_cases memberJ : S j
          · exact (fixedS j memberJ).mpr (out.1 j edge)
          · exact False.elim (incoming ⟨j, i, memberJ, member, Or.inl edge⟩)
        · intro j edge hj
          by_cases memberJ : S j
          · exact out.2 j edge ((fixedS j memberJ).mp hj)
          · exact incoming ⟨j, i, memberJ, member, Or.inr edge⟩
      exact inputsAgree.trans ((firstFixed i member).trans (fixedS i member).symm)
    · exact freeS i member

/-- In a minimal counterexample with disjoint input signs, deleting a vertex
    with only positive outgoing edges would contradict fixed-point freeness. -/
theorem minimal_has_negative_outgoing (G : Network V) (v : V)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (noLoop : ¬ G.positive v v)
    (smaller : ∀ S : V → Prop, (∃ i, S i) → ∀ H : Network {j : V // ¬ S j},
      NoDerivativeNegativeCycle H → ∃ x, fixed H x) : ∃ i, G.negative v i := by
  classical
  by_cases someNegative : ∃ i, G.negative v i
  · exact someNegative
  · have noNegative : ∀ i, ¬ G.negative v i := fun i edge => someNegative ⟨i, edge⟩
    have noCycle' := substitutePositive_no_negative_cycle G v disjoint noCycle noNegative noLoop
    obtain ⟨x, fixed'⟩ := smaller (fun i => i = v) ⟨v, rfl⟩ (substitutePositive G v) noCycle'
    exact False.elim (noFixed _ ((substitution_fixed_iff G v x noNegative noLoop).mp fixed'))

/-- A unary vertex of a minimal network must have a positive outgoing edge. -/
theorem minimal_unary_positive_outgoing (G : Network V) (v : V) (u : {j : V // j ≠ v})
    (negative : Bool) (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (positiveInput : ∀ a, G.positive a v ↔ a = u.val ∧ negative = false)
    (negativeInput : ∀ a, G.negative a v ↔ a = u.val ∧ negative = true)
    (smaller : ∀ S : V → Prop, (∃ i, S i) → ∀ H : Network {j : V // ¬ S j},
      NoDerivativeNegativeCycle H → ∃ x, fixed H x) : ∃ i, G.positive v i := by
  classical
  by_cases somePositive : ∃ i, G.positive v i
  · exact somePositive
  · have noPositive : ∀ i, ¬ G.positive v i := fun i edge => somePositive ⟨i, edge⟩
    have noCycle' := substituteNegativeUnary_no_negative_cycle G v u negative disjoint noCycle noPositive positiveInput negativeInput
    obtain ⟨x, fixed'⟩ := smaller (fun i => i = v) ⟨v, rfl⟩ (substituteNegativeUnary G v u negative) noCycle'
    exact False.elim (noFixed _ ((unary_substitution_fixed_iff G v u negative x noPositive positiveInput negativeInput).mp fixed'))

/-- The positive dependency relation of a fixed-point-free network with fixed
    points on every proper zero face is acyclic. -/
theorem positive_acyclic (G : Network V) (faceFixed : ZeroFacesFixed G)
    (noFixed : ∀ x, ¬ fixed G x) : acyclic G.positive := by
  classical
  intro u v edge back
  let S : V → Prop := fun w => Reach G.positive u w ∧ Reach G.positive w u
  have hu : S u := ⟨Reach.refl u, Reach.refl u⟩
  have pred : ∀ i, S i → ∃ j, S j ∧ G.positive j i := by
    intro i hi
    rcases Reach.last_or_same hi.1 with eq | ⟨j, pre, last⟩
    · subst i
      rcases Reach.last_or_same back with eq | ⟨j, pre, last⟩
      · subst v
        exact ⟨u, hu, edge⟩
      · exact ⟨j, ⟨Reach.cons edge pre, Reach.cons last (Reach.refl u)⟩, last⟩
    · exact ⟨j, ⟨pre, Reach.cons last hi.2⟩, last⟩
  obtain ⟨x, zero, face⟩ := faceFixed S ⟨u, hu⟩
  exact noFixed x (fixed_of_zero_face G S x pred zero face)

/-- A true output on an all-zero face forces true outputs along every positive path leading to it. -/
theorem zero_face_ancestor_output (G : Network V) (S x : V → Prop) (u v : V)
    (zero : ∀ i, S i → ¬ x i)
    (face : ∀ i, ¬ S i → (output G x i ↔ x i))
    (outV : output G x v) (path : Reach G.positive u v) : output G x u := by
  induction path with
  | refl => exact outV
  | @cons a b c edge rest ih =>
    have trueA : x a := (ih outV).1 a edge
    have freeA : ¬ S a := fun fixedA => zero a fixedA trueA
    exact (face a freeA).2 trueA

/-- A proper positive ancestor of a true output is true at the zero-face witness. -/
theorem zero_face_ancestor_state (G : Network V) (S x : V → Prop) (u w v : V)
    (zero : ∀ i, S i → ¬ x i)
    (face : ∀ i, ¬ S i → (output G x i ↔ x i))
    (outV : output G x v) (edge : G.positive u w)
    (path : Reach G.positive w v) : x u :=
  (zero_face_ancestor_output G S x w v zero face outV path).1 u edge

/-- Every positive descendant of a zero coordinate is zero at a fixed point of an all-zero face. -/
theorem zero_face_descendant_state (G : Network V) (S x : V → Prop) (u v : V)
    (zero : ∀ i, S i → ¬ x i)
    (face : ∀ i, ¬ S i → (output G x i ↔ x i))
    (zeroU : ¬ x u) (path : Reach G.positive u v) : ¬ x v := by
  classical
  induction path with
  | refl => exact zeroU
  | @cons a b c edge rest ih =>
    apply ih
    intro trueB
    by_cases fixedB : S b
    · exact zero b fixedB trueB
    · exact zeroU ((face b fixedB).2 trueB |>.1 a edge)

/-- A fixed point on the face x_v = 0 is a fixed point of G unless its remaining
    output at v is true. Every positive ancestor of v then has true output. -/
theorem ancestor_output (G : Network V) (x : V → Prop) (v u : V)
    (dag : acyclic G.positive) (atV : output G x v)
    (face : ∀ i, i ≠ v → (output G x i ↔ x i))
    (path : Reach G.positive u v) : output G x u := by
  induction path with
  | refl => exact atV
  | @cons a b c edge rest ih =>
    have ha : a ≠ c := by
      intro eq
      subst c
      exact dag a b edge rest
    exact (face a ha).2 ((ih atV face).1 a edge)

/-- Every edge in a positive path to v is active at this face witness. -/
theorem ancestor_local (G : Network V) (x : V → Prop) (u v : V)
    (dag : acyclic G.positive) (atV : output G x v)
    (face : ∀ i, i ≠ v → (output G x i ↔ x i))
    (path : Reach G.positive u v) : Reach (positiveLocal G x) u v := by
  induction path with
  | refl => exact Reach.refl _
  | @cons a b c edge rest ih =>
    have out := ancestor_output G x c b dag atV face rest
    exact Reach.cons ⟨edge, fun k _ p => out.1 k p, fun k _ n => out.2 k n⟩ (ih atV face)

/-- No negative edge lies inside the positive ancestor set of v. The local
    hypothesis forbids a negative local edge followed by a positive local path
    back to its source, which is a negative closed walk. -/
theorem positive_closure (G : Network V) (x : V → Prop) (v j i : V)
    (dag : acyclic G.positive) (atV : output G x v)
    (face : ∀ k, k ≠ v → (output G x k ↔ x k))
    (noNegative : ∀ a b, negativeLocal G x a b → ¬ Reach (positiveLocal G x) b a)
    (source : Reach G.positive j v) (target : Reach G.positive i v) :
    ¬ G.negative j i := by
  classical
  intro arc
  have outI := ancestor_output G x v i dag atV face target
  by_cases h : j = v
  · subst j
    have localArc : negativeLocal G x v i :=
      ⟨arc, fun k _ p => outI.1 k p, fun k _ n => outI.2 k n⟩
    exact noNegative v i localArc (ancestor_local G x i v dag atV face target)
  · have outJ := ancestor_output G x v j dag atV face source
    exact outI.2 j arc ((face j h).1 outJ)

/-- The positive-ancestor reduction under the two minimality hypotheses and
    absence of a negative edge returning along a positive local path. -/
theorem positive_closure_minimal (G : Network V) (v j i : V)
    (faceFixed : ZeroFacesFixed G) (noFixed : ∀ x, ¬ fixed G x)
    (noNegative : ∀ x a b, negativeLocal G x a b → ¬ Reach (positiveLocal G x) b a)
    (source : Reach G.positive j v) (target : Reach G.positive i v) :
    ¬ G.negative j i := by
  classical
  obtain ⟨x, zero, face⟩ := faceFixed (fun i => i = v) ⟨v, rfl⟩
  have atV : output G x v := by
    by_cases h : output G x v
    · exact h
    · exfalso
      apply noFixed x
      intro k
      by_cases eq : k = v
      · subst k
        exact ⟨fun out => False.elim (h out), fun xv => False.elim (zero v rfl xv)⟩
      · exact face k eq
  exact positive_closure G x v j i (positive_acyclic G faceFixed noFixed)
    atV face (noNegative x) source target

/-- Every negative closed walk with exactly one negative edge is excluded in
    a minimal counterexample, even if its other edges need not be local. -/
theorem no_single_negative_cycle (G : Network V) (j i : V)
    (faceFixed : ZeroFacesFixed G) (noFixed : ∀ x, ¬ fixed G x)
    (noNegative : ∀ x a b, negativeLocal G x a b → ¬ Reach (positiveLocal G x) b a)
    (path : Reach G.positive i j) : ¬ G.negative j i :=
  positive_closure_minimal G j j i faceFixed noFixed noNegative (Reach.refl j) path

/-- The common-positive-ancestor exclusion follows from the actual simple-cycle
    condition, rather than a separate closed-walk assumption. -/
theorem positive_closure_of_no_negative_cycle (G : Network V) (v j i : V)
    (faceFixed : ZeroFacesFixed G) (noFixed : ∀ x, ¬ fixed G x)
    (noCycle : NoNegativeCycle G)
    (source : Reach G.positive j v) (target : Reach G.positive i v) :
    ¬ G.negative j i :=
  positive_closure_minimal G v j i faceFixed noFixed
    (fun x a b edge => no_negative_positive_return G noCycle x a b edge) source target

#print axioms expanded_fixed_iff
#print axioms positive_closure_of_no_negative_cycle
#print axioms no_negative_positive_return
#print axioms negative_walk_has_simple_cycle
#print axioms unary_substitution_signed_walk
#print axioms unary_substitution_fixed_iff
#print axioms substitution_signed_walk
#print axioms substitution_positive_local
#print axioms substitution_negative_local
#print axioms substitution_fixed_iff
#print axioms minimal_no_constant_row
#print axioms minimal_incoming_to_subset
#print axioms minimal_has_negative_outgoing
#print axioms minimal_unary_positive_outgoing
#print axioms zero_faces_of_smaller_fixed
#print axioms restrict_no_negative_cycle
#print axioms derivative_positive_local
#print axioms derivative_negative_local
#print axioms local_positive_derivative
#print axioms local_negative_derivative
#print axioms restrict_positive_derivative
#print axioms restrict_negative_derivative
#print axioms face_output_iff
#print axioms faceState_flip
#print axioms local_iff_changed_output
#print axioms simultaneous_localization_iff
#print axioms zero_face_ancestor_state
#print axioms zero_face_descendant_state
#print axioms positive_acyclic
#print axioms positive_closure_minimal
#print axioms no_single_negative_cycle

end AndNet
