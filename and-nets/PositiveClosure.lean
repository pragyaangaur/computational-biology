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

#print axioms expanded_fixed_iff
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
