module

public import PositiveClosure

@[expose] public section

namespace AndNet

/-- When an AND changes value, either its first factor changes in the same
    direction or that factor stays true and its second factor changes. -/
theorem conjunction_derivative_factors (a b a' b' bit : Prop)
    (first : (a ∧ b) ↔ bit) (second : (a' ∧ b') ↔ ¬ bit) :
    ((a ↔ bit) ∧ (a' ↔ ¬ bit)) ∨
      (a ∧ a' ∧ (b ↔ bit) ∧ (b' ↔ ¬ bit)) := by
  classical
  by_cases value : bit
  · have ⟨ha, hb⟩ := first.mpr value
    by_cases ha' : a'
    · right
      refine ⟨ha, ha', ⟨fun _ => value, fun _ => hb⟩, ?_⟩
      exact ⟨fun hb' => second.mp ⟨ha', hb'⟩, fun h => False.elim (h value)⟩
    · left
      exact ⟨⟨fun _ => value, fun _ => ha⟩,
        ⟨fun h => False.elim (ha' h), fun h => False.elim (h value)⟩⟩
  · have ⟨ha', hb'⟩ := second.mpr value
    by_cases ha : a
    · right
      refine ⟨ha, ha', ?_, ⟨fun _ => value, fun _ => hb'⟩⟩
      exact ⟨fun hb => first.mp ⟨ha, hb⟩, fun h => False.elim (value h)⟩
    · left
      exact ⟨⟨fun h => False.elim (ha h), fun h => False.elim (value h)⟩,
        ⟨fun _ => value, fun _ => ha'⟩⟩

/-- Substituting a negative-only outgoing vertex in arbitrary free row
    contexts has this Boolean output before simplifying the row. -/
def contextOutput (G : Network V) (v : V) (x : {j : V // j ≠ v} → Prop)
    (i : {j : V // j ≠ v}) : Prop :=
  partialOutput G v x i.val ∧ (G.negative v i.val → ¬ partialOutput G v x v)

noncomputable def contextLift (G : Network V) (v : V) (x : {j : V // j ≠ v} → Prop) : V → Prop :=
  faceState (fun j => j = v) (fun _ => partialOutput G v x v) x

theorem context_original_output (G : Network V) (v : V) (x : {j : V // j ≠ v} → Prop)
    (i : V) (noPositive : ¬ G.positive v i) :
    output G (contextLift G v x) i ↔
      partialOutput G v x i ∧ (G.negative v i → ¬ partialOutput G v x v) := by
  classical
  constructor
  · intro out
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro j edge
      simpa [contextLift, faceState, j.property] using out.1 j.val edge
    · intro j edge
      simpa [contextLift, faceState, j.property] using out.2 j.val edge
    · intro edge
      simpa [contextLift, faceState] using out.2 v edge
  · rintro ⟨⟨positiveFree, negativeFree⟩, deleted⟩
    constructor
    · intro j edge
      by_cases eq : j = v
      · subst j
        exact False.elim (noPositive edge)
      · simpa [contextLift, faceState, eq] using positiveFree ⟨j, eq⟩ edge
    · intro j edge
      by_cases eq : j = v
      · subst j
        simpa [contextLift, faceState] using deleted edge
      · simpa [contextLift, faceState, eq] using negativeFree ⟨j, eq⟩ edge

/-- When contextual substitution admits a conjunction representation, its
    fixed points lift to the original equations. -/
theorem context_fixed (G : Network V) (v : V) (H : Network {j : V // j ≠ v})
    (implements : ∀ x i, output H x i ↔ contextOutput G v x i)
    (noPositive : ∀ i, ¬ G.positive v i) (noLoop : ¬ G.negative v v)
    (x : {j : V // j ≠ v} → Prop) (h : fixed H x) : fixed G (contextLift G v x) := by
  classical
  intro i
  by_cases eq : i = v
  · subst i
    rw [context_original_output G v x v (noPositive v)]
    simp [noLoop, contextLift, faceState]
  · have fixedRow := (implements x ⟨i, eq⟩).symm.trans (h ⟨i, eq⟩)
    have out := (context_original_output G v x i (noPositive i)).trans fixedRow
    simpa [contextLift, faceState, eq] using out

/-- With the eliminated vertex set false, its negative outgoing literals are
    satisfied, leaving precisely the conjunction of the other literals. -/
theorem partial_at_negative_lift (G : Network V) (v : V) (x : {j : V // j ≠ v} → Prop)
    (i : V) (noPositive : ¬ G.positive v i) :
    output G (negativeLocalLift v x) i ↔ partialOutput G v x i := by
  classical
  constructor
  · intro out
    constructor
    · intro j edge
      simpa [negativeLocalLift, faceState, j.property] using out.1 j.val edge
    · intro j edge
      simpa [negativeLocalLift, faceState, j.property] using out.2 j.val edge
  · rintro ⟨positiveFree, negativeFree⟩
    constructor
    · intro j edge
      by_cases eq : j = v
      · subst j
        exact False.elim (noPositive edge)
      · simpa [negativeLocalLift, faceState, eq] using positiveFree ⟨j, eq⟩ edge
    · intro j edge
      by_cases eq : j = v
      · subst j
        simp [negativeLocalLift, faceState]
      · simpa [negativeLocalLift, faceState, eq] using negativeFree ⟨j, eq⟩ edge

theorem negativeLocalLift_flip (v : V) (x : {j : V // j ≠ v} → Prop) (j : {j : V // j ≠ v}) :
    negativeLocalLift v (flip x j) = flip (negativeLocalLift v x) j.val :=
  faceState_flip (fun i => i = v) (fun _ => False) x j

theorem context_partial_positive (G : Network V) (v : V) (x : {j : V // j ≠ v} → Prop)
    (j : {j : V // j ≠ v}) (i : V) (noPositive : ¬ G.positive v i)
    (first : partialOutput G v x i ↔ x j)
    (second : partialOutput G v (flip x j) i ↔ ¬ x j) :
    DerivativePositive G (negativeLocalLift v x) j.val i := by
  classical
  have eq : negativeLocalLift v x j.val = x j := by simp [negativeLocalLift, faceState, j.property]
  constructor
  · rw [eq, partial_at_negative_lift G v x i noPositive]
    exact first
  · rw [eq, ← negativeLocalLift_flip v x j, partial_at_negative_lift G v (flip x j) i noPositive]
    exact second

theorem context_partial_negative (G : Network V) (v : V) (x : {j : V // j ≠ v} → Prop)
    (j : {j : V // j ≠ v}) (i : V) (noPositive : ¬ G.positive v i)
    (first : partialOutput G v x i ↔ ¬ x j)
    (second : partialOutput G v (flip x j) i ↔ x j) :
    DerivativeNegative G (negativeLocalLift v x) j.val i := by
  classical
  have eq : negativeLocalLift v x j.val = x j := by simp [negativeLocalLift, faceState, j.property]
  constructor
  · rw [eq, partial_at_negative_lift G v x i noPositive]
    exact first
  · rw [eq, ← negativeLocalLift_flip v x j, partial_at_negative_lift G v (flip x j) i noPositive]
    exact second

/-- If a free target's other literals hold, its outgoing-deleted-variable
    negative literal is active at the common lifted state. -/
theorem context_outgoing_negative (G : Network V) (v : V) (x : {j : V // j ≠ v} → Prop)
    (i : {j : V // j ≠ v}) (noPositive : ¬ G.positive v i.val)
    (edge : G.negative v i.val) (free : partialOutput G v x i.val) :
    DerivativeNegative G (negativeLocalLift v x) v i.val := by
  classical
  apply local_negative_derivative G _ v i.val _ noPositive
  refine ⟨edge, ?_, ?_⟩
  · intro k ne p
    simpa [negativeLocalLift, faceState, ne] using free.1 ⟨k, ne⟩ p
  · intro k ne p
    simpa [negativeLocalLift, faceState, ne] using free.2 ⟨k, ne⟩ p

/-- A positive derivative after contextual substitution lifts directly or
    through two negative original derivatives at one common state. -/
theorem context_positive_derivative (G : Network V) (v : V) (H : Network {j : V // j ≠ v})
    (implements : ∀ x i, output H x i ↔ contextOutput G v x i)
    (noPositive : ∀ i, ¬ G.positive v i) (x : {j : V // j ≠ v} → Prop)
    (j i : {j : V // j ≠ v}) (derivative : DerivativePositive H x j i) :
    DerivativePositive G (negativeLocalLift v x) j.val i.val ∨
      (DerivativeNegative G (negativeLocalLift v x) j.val v ∧
        DerivativeNegative G (negativeLocalLift v x) v i.val) := by
  classical
  have first := (implements x i).symm.trans derivative.1
  have second := (implements (flip x j) i).symm.trans derivative.2
  rcases conjunction_derivative_factors _ _ _ _ _ first second with ⟨a, a'⟩ | ⟨a, a', b, b'⟩
  · exact Or.inl (context_partial_positive G v x j i.val (noPositive i.val) a a')
  · have edge : G.negative v i.val := by
      by_cases e : G.negative v i.val
      · exact e
      · exact False.elim ((b'.mp (fun h => False.elim (e h))) (b.mp (fun h => False.elim (e h))))
    have b0 : (¬ partialOutput G v x v) ↔ x j := by simpa [edge] using b
    have b1 : (¬ partialOutput G v (flip x j) v) ↔ ¬ x j := by simpa [edge] using b'
    have firstNeg : partialOutput G v x v ↔ ¬ x j := by simpa using not_congr b0
    have secondNeg : partialOutput G v (flip x j) v ↔ x j := by simpa using not_congr b1
    exact Or.inr ⟨context_partial_negative G v x j v (noPositive v) firstNeg secondNeg,
      context_outgoing_negative G v x i (noPositive i.val) edge a⟩

/-- A negative derivative after contextual substitution lifts directly or
    through a positive derivative followed by a negative derivative. -/
theorem context_negative_derivative (G : Network V) (v : V) (H : Network {j : V // j ≠ v})
    (implements : ∀ x i, output H x i ↔ contextOutput G v x i)
    (noPositive : ∀ i, ¬ G.positive v i) (x : {j : V // j ≠ v} → Prop)
    (j i : {j : V // j ≠ v}) (derivative : DerivativeNegative H x j i) :
    DerivativeNegative G (negativeLocalLift v x) j.val i.val ∨
      (DerivativePositive G (negativeLocalLift v x) j.val v ∧
        DerivativeNegative G (negativeLocalLift v x) v i.val) := by
  classical
  have first := (implements x i).symm.trans derivative.1
  have second : contextOutput G v (flip x j) i ↔ ¬¬ x j :=
    (implements (flip x j) i).symm.trans (derivative.2.trans Classical.not_not.symm)
  rcases conjunction_derivative_factors _ _ _ _ _ first second with ⟨a, a'⟩ | ⟨a, a', b, b'⟩
  · exact Or.inl (context_partial_negative G v x j i.val (noPositive i.val) a (a'.trans Classical.not_not))
  · have edge : G.negative v i.val := by
      by_cases e : G.negative v i.val
      · exact e
      · exact False.elim ((b'.mp (fun h => False.elim (e h))) (b.mp (fun h => False.elim (e h))))
    have b0 : (¬ partialOutput G v x v) ↔ ¬ x j := by simpa [edge] using b
    have b1 : (¬ partialOutput G v (flip x j) v) ↔ ¬¬ x j := by simpa [edge] using b'
    have firstPos : partialOutput G v x v ↔ x j := by simpa using not_congr b0
    have secondPos : partialOutput G v (flip x j) v ↔ ¬ x j := by simpa using not_congr b1
    exact Or.inr ⟨context_partial_positive G v x j v (noPositive v) firstPos secondPos,
      context_outgoing_negative G v x i (noPositive i.val) edge a⟩

/-- A contextual conjunction representation cannot create new negative local
    cycles when all outgoing arcs of the deleted vertex are negative. -/
theorem context_signed_walk (G : Network V) (v : V) (H : Network {j : V // j ≠ v})
    (implements : ∀ x i, output H x i ↔ contextOutput G v x i)
    (noPositive : ∀ i, ¬ G.positive v i) (x : {j : V // j ≠ v} → Prop)
    {j i : {j : V // j ≠ v}} {parity : Bool}
    (walk : SignedWalk (DerivativePositive H x) (DerivativeNegative H x) j i parity) :
    SignedWalk (DerivativePositive G (negativeLocalLift v x))
      (DerivativeNegative G (negativeLocalLift v x)) j.val i.val parity := by
  induction walk with
  | nil u => exact SignedWalk.nil u.val
  | pos edge tail ih =>
    rcases context_positive_derivative G v H implements noPositive x _ _ edge with direct | ⟨first, second⟩
    · exact SignedWalk.pos direct ih
    · simpa only [Bool.not_not] using SignedWalk.neg first (SignedWalk.neg second ih)
  | neg edge tail ih =>
    rcases context_negative_derivative G v H implements noPositive x _ _ edge with direct | ⟨first, second⟩
    · exact SignedWalk.neg direct ih
    · exact SignedWalk.pos first (SignedWalk.neg second ih)

theorem context_no_negative_cycle (G : Network V) (v : V) (H : Network {j : V // j ≠ v})
    (implements : ∀ x i, output H x i ↔ contextOutput G v x i)
    (noPositive : ∀ i, ¬ G.positive v i) (noCycle : NoDerivativeNegativeCycle G) : NoDerivativeNegativeCycle H := by
  intro x start vertices distinct cycle
  have lifted := context_signed_walk G v H implements noPositive x cycle.unmarked
  obtain ⟨u, sources, unique, negative⟩ := negative_walk_has_simple_cycle lifted
  exact noCycle (negativeLocalLift v x) u sources unique negative

/-- A signed literal requirement on a free coordinate. The Boolean sign is
    true for a positive input and false for a negative input. -/
abbrev Requirement (W : Type) := W × Bool

def complement (literal : Requirement W) : Requirement W := (literal.1, !literal.2)

def holdsLiteral (x : W → Prop) (literal : Requirement W) : Prop :=
  if literal.2 then x literal.1 else ¬ x literal.1

def conjunction (reqs : Requirement W → Prop) (x : W → Prop) : Prop :=
  ∀ literal, reqs literal → holdsLiteral x literal

theorem holds_complement (x : W → Prop) (literal : Requirement W) :
    holdsLiteral x (complement literal) ↔ ¬ holdsLiteral x literal := by
  classical
  rcases literal with ⟨j, sign⟩
  cases sign <;> simp [holdsLiteral, complement]

def rowRequirements (G : Network V) (v i : V) : Requirement {j : V // j ≠ v} → Prop :=
  fun literal => if literal.2 then G.positive literal.1.val i else G.negative literal.1.val i

theorem partialOutput_conjunction (G : Network V) (v i : V) (x : {j : V // j ≠ v} → Prop) :
    partialOutput G v x i ↔ conjunction (rowRequirements G v i) x := by
  constructor
  · intro out literal required
    rcases literal with ⟨j, sign⟩
    cases sign
    · exact out.2 j required
    · exact out.1 j required
  · intro out
    exact ⟨fun j edge => out (j, true) edge, fun j edge => out (j, false) edge⟩

/-- When the target conjunction conflicts with the substituted row, the
    negative substituted literal is already satisfied. -/
theorem conjunction_conflict (target source : Requirement W → Prop)
    (conflict : ∃ l, source l ∧ target (complement l)) (x : W → Prop) :
    conjunction target x ↔ conjunction target x ∧ ¬ conjunction source x := by
  constructor
  · intro out
    refine ⟨out, ?_⟩
    intro sourceOut
    obtain ⟨literal, sourceReq, targetReq⟩ := conflict
    exact (holds_complement x literal).mp (out _ targetReq) (sourceOut literal sourceReq)
  · exact And.left

/-- If at most one source literal is missing from the target, the substituted
    conjunction is again a conjunction (which may be identically false). -/
theorem conjunction_one_missing (target source : Requirement W → Prop) (w : W)
    (atMostOne : ∀ a b, source a → ¬ target a → source b → ¬ target b → a = b) :
    ∃ result : Requirement W → Prop, ∀ x, conjunction result x ↔
      conjunction target x ∧ ¬ conjunction source x := by
  classical
  by_cases existsMissing : ∃ l, source l ∧ ¬ target l
  · obtain ⟨missing, sourceReq, absent⟩ := existsMissing
    refine ⟨fun l => target l ∨ l = complement missing, ?_⟩
    intro x
    constructor
    · intro resultOut
      refine ⟨fun l required => resultOut l (Or.inl required), ?_⟩
      intro sourceOut
      exact (holds_complement x missing).mp (resultOut _ (Or.inr rfl)) (sourceOut _ sourceReq)
    · rintro ⟨targetOut, notSource⟩ l (required | eq)
      · exact targetOut l required
      · subst l
        apply (holds_complement x missing).mpr
        intro present
        apply notSource
        intro k required
        by_cases inTarget : target k
        · exact targetOut k inTarget
        · rw [atMostOne k missing required inTarget sourceReq absent]
          exact present
  · refine ⟨fun l => l = (w, true) ∨ l = (w, false), ?_⟩
    intro x
    constructor
    · intro impossible
      exact False.elim (impossible (w, false) (Or.inr rfl) (impossible (w, true) (Or.inl rfl)))
    · rintro ⟨targetOut, notSource⟩
      exfalso
      apply notSource
      intro l required
      by_cases inTarget : target l
      · exact targetOut l inTarget
      · exact False.elim (existsMissing ⟨l, required, inTarget⟩)

/-- If every negative target satisfies the contextual simplification precondition,
    substitution of the eliminated vertex has a conjunction representation. -/
theorem context_representable (G : Network V) (v : V)
    (simplifies : ∀ i : {j : V // j ≠ v}, G.negative v i.val →
      (∃ l, rowRequirements G v v l ∧ rowRequirements G v i.val (complement l)) ∨
      (∀ a b, rowRequirements G v v a → ¬ rowRequirements G v i.val a →
        rowRequirements G v v b → ¬ rowRequirements G v i.val b → a = b)) :
    ∃ H : Network {j : V // j ≠ v}, ∀ x i, output H x i ↔ contextOutput G v x i := by
  classical
  have rows : ∀ i : {j : V // j ≠ v}, ∃ result : Requirement {j : V // j ≠ v} → Prop,
      ∀ x, conjunction result x ↔ contextOutput G v x i := by
    intro i
    by_cases edge : G.negative v i.val
    · rcases simplifies i edge with conflict | missing
      · refine ⟨rowRequirements G v i.val, ?_⟩
        intro x
        have eq := conjunction_conflict (rowRequirements G v i.val) (rowRequirements G v v) conflict x
        simpa [contextOutput, edge, partialOutput_conjunction] using eq
      · obtain ⟨result, equation⟩ := conjunction_one_missing (rowRequirements G v i.val) (rowRequirements G v v) i missing
        refine ⟨result, fun x => ?_⟩
        simpa [contextOutput, edge, partialOutput_conjunction] using equation x
    · exact ⟨rowRequirements G v i.val, fun x => by simp [contextOutput, edge, partialOutput_conjunction]⟩
  let req := fun i => Classical.choose (rows i)
  let H : Network {j : V // j ≠ v} := ⟨fun j i => req i (j, true), fun j i => req i (j, false)⟩
  refine ⟨H, fun x i => ?_⟩
  have equation : output H x i ↔ conjunction (req i) x := by
    constructor
    · intro out literal required
      rcases literal with ⟨j, sign⟩
      cases sign
      · exact out.2 j required
      · exact out.1 j required
    · intro out
      exact ⟨fun j edge => out (j, true) edge, fun j edge => out (j, false) edge⟩
  exact equation.trans (Classical.choose_spec (rows i) x)

/-- A minimal fixed-point-free and-net with a negative-only outgoing vertex
    must contain a target context for which simple conjunction substitution
    is impossible. -/
theorem minimal_context_reduction (G : Network V) (v : V)
    (noPositive : ∀ i, ¬ G.positive v i) (noLoop : ¬ G.negative v v)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ S : V → Prop, (∃ i, S i) → ∀ H : Network {j : V // ¬ S j},
      NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    ∃ i : {j : V // j ≠ v}, G.negative v i.val ∧
      (¬ ∃ l, rowRequirements G v v l ∧ rowRequirements G v i.val (complement l)) ∧
      ∃ a b, a ≠ b ∧ rowRequirements G v v a ∧ ¬ rowRequirements G v i.val a ∧
        rowRequirements G v v b ∧ ¬ rowRequirements G v i.val b := by
  classical
  by_cases hard : ∃ i : {j : V // j ≠ v}, G.negative v i.val ∧
      (¬ ∃ l, rowRequirements G v v l ∧ rowRequirements G v i.val (complement l)) ∧
      ∃ a b, a ≠ b ∧ rowRequirements G v v a ∧ ¬ rowRequirements G v i.val a ∧
        rowRequirements G v v b ∧ ¬ rowRequirements G v i.val b
  · exact hard
  · exfalso
    have simplifies : ∀ i : {j : V // j ≠ v}, G.negative v i.val →
        (∃ l, rowRequirements G v v l ∧ rowRequirements G v i.val (complement l)) ∨
        (∀ a b, rowRequirements G v v a → ¬ rowRequirements G v i.val a →
          rowRequirements G v v b → ¬ rowRequirements G v i.val b → a = b) := by
      intro i edge
      by_cases conflict : ∃ l, rowRequirements G v v l ∧ rowRequirements G v i.val (complement l)
      · exact Or.inl conflict
      · right
        intro a b sourceA absentA sourceB absentB
        by_cases eq : a = b
        · exact eq
        · exact False.elim (hard ⟨i, edge, conflict, a, b, eq, sourceA, absentA, sourceB, absentB⟩)
    obtain ⟨H, implements⟩ := context_representable G v simplifies
    have noCycle' := context_no_negative_cycle G v H implements noPositive noCycle
    obtain ⟨x, fixed'⟩ := smaller (fun i => i = v) ⟨v, rfl⟩ H noCycle'
    exact noFixed _ (context_fixed G v H implements noPositive noLoop x fixed')

/-- The exact contextual reduction clause used by the SAT generator: a
    negative-only outgoing vertex requires a compatible negative target with
    at least two omitted source input vertices. -/
theorem minimal_context_two_missing_vertices (G : Network V) (v : V)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noPositive : ∀ i, ¬ G.positive v i) (noLoop : ¬ G.negative v v)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ S : V → Prop, (∃ i, S i) → ∀ H : Network {j : V // ¬ S j},
      NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    ∃ i j k, i ≠ v ∧ j ≠ k ∧ G.negative v i ∧
      (∀ l, ¬ (G.positive l v ∧ G.negative l i) ∧ ¬ (G.negative l v ∧ G.positive l i)) ∧
      (G.positive j v ∨ G.negative j v) ∧ ¬ (G.positive j i ∨ G.negative j i) ∧
      (G.positive k v ∨ G.negative k v) ∧ ¬ (G.positive k i ∨ G.negative k i) := by
  classical
  obtain ⟨i, edge, noConflict, a, b, distinct, sourceA, absentA, sourceB, absentB⟩ :=
    minimal_context_reduction G v noPositive noLoop noCycle noFixed smaller
  have compatible : ∀ l, ¬ (G.positive l v ∧ G.negative l i.val) ∧
      ¬ (G.negative l v ∧ G.positive l i.val) := by
    intro l
    by_cases eq : l = v
    · subst l
      exact ⟨fun h => noPositive v h.1, fun h => noLoop h.1⟩
    · constructor
      · rintro ⟨positive, negative⟩
        exact noConflict ⟨(⟨l, eq⟩, true), positive, negative⟩
      · rintro ⟨negative, positive⟩
        exact noConflict ⟨(⟨l, eq⟩, false), negative, positive⟩
  have omitted : ∀ l : Requirement {j : V // j ≠ v}, rowRequirements G v v l →
      ¬ rowRequirements G v i.val l →
      (G.positive l.1.val v ∨ G.negative l.1.val v) ∧ ¬ (G.positive l.1.val i.val ∨ G.negative l.1.val i.val) := by
    intro l source absent
    rcases l with ⟨j, sign⟩
    cases sign
    · refine ⟨Or.inr source, ?_⟩
      rintro (positive | negative)
      · exact (compatible j.val).2 ⟨source, positive⟩
      · exact absent negative
    · refine ⟨Or.inl source, ?_⟩
      rintro (positive | negative)
      · exact absent positive
      · exact (compatible j.val).1 ⟨source, negative⟩
  have different : a.1.val ≠ b.1.val := by
    intro eq
    rcases a with ⟨a, signA⟩
    rcases b with ⟨b, signB⟩
    have same : a = b := Subtype.ext eq
    subst b
    cases signA <;> cases signB
    · exact distinct rfl
    · exact disjoint a.val v sourceB sourceA
    · exact disjoint a.val v sourceA sourceB
    · exact distinct rfl
  exact ⟨i.val, a.1.val, b.1.val, i.property, different, edge, compatible,
    (omitted a sourceA absentA).1, (omitted a sourceA absentA).2,
    (omitted b sourceB absentB).1, (omitted b sourceB absentB).2⟩

#print axioms minimal_context_two_missing_vertices
#print axioms minimal_context_reduction
#print axioms conjunction_derivative_factors
#print axioms context_no_negative_cycle
#print axioms context_fixed
#print axioms context_outgoing_negative

end AndNet
