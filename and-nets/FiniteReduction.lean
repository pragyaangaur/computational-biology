module

public import PositiveClosure

@[expose] public section

namespace AndNet

/-- A vertex renaming with a two-sided inverse. -/
structure VertexRelabel (A B : Type) where
  forward : A → B
  backward : B → A
  leftInverse : ∀ a, backward (forward a) = a
  rightInverse : ∀ b, forward (backward b) = b

theorem VertexRelabel.injective {A B : Type} (r : VertexRelabel A B) {a b : A}
    (eq : r.forward a = r.forward b) : a = b := by
  have same := congrArg r.backward eq
  rwa [r.leftInverse, r.leftInverse] at same

def relabelNetwork (G : Network B) (r : VertexRelabel A B) : Network A where
  positive j i := G.positive (r.forward j) (r.forward i)
  negative j i := G.negative (r.forward j) (r.forward i)

def relabelState (r : VertexRelabel A B) (x : A → Prop) : B → Prop := fun b => x (r.backward b)

theorem relabel_output (G : Network B) (r : VertexRelabel A B) (x : A → Prop) (i : A) :
    output (relabelNetwork G r) x i ↔ output G (relabelState r x) (r.forward i) := by
  constructor
  · intro out
    constructor
    · intro j edge
      exact out.1 (r.backward j) (by simpa [relabelNetwork, r.rightInverse] using edge)
    · intro j edge
      exact out.2 (r.backward j) (by simpa [relabelNetwork, r.rightInverse] using edge)
  · intro out
    constructor
    · intro j edge
      simpa [relabelState, r.leftInverse] using out.1 (r.forward j) edge
    · intro j edge
      simpa [relabelState, r.leftInverse] using out.2 (r.forward j) edge

theorem relabel_flip (r : VertexRelabel A B) (x : A → Prop) (i : A) :
    relabelState r (flip x i) = flip (relabelState r x) (r.forward i) := by
  classical
  funext j
  by_cases eq : j = r.forward i
  · subst j
    simp [relabelState, flip, r.leftInverse]
  · have ne : r.backward j ≠ i := fun h => eq (by rw [← h, r.rightInverse])
    simp [relabelState, flip, ne, eq]

theorem relabel_positive_derivative (G : Network B) (r : VertexRelabel A B)
    (x : A → Prop) (j i : A) :
    DerivativePositive (relabelNetwork G r) x j i ↔
      DerivativePositive G (relabelState r x) (r.forward j) (r.forward i) := by
  simp [DerivativePositive, relabel_output, relabel_flip, relabelState, r.leftInverse]

theorem relabel_negative_derivative (G : Network B) (r : VertexRelabel A B)
    (x : A → Prop) (j i : A) :
    DerivativeNegative (relabelNetwork G r) x j i ↔
      DerivativeNegative G (relabelState r x) (r.forward j) (r.forward i) := by
  simp [DerivativeNegative, relabel_output, relabel_flip, relabelState, r.leftInverse]

theorem relabel_derivative_walk (G : Network B) (r : VertexRelabel A B) (x : A → Prop)
    {j i : A} {parity : Bool}
    (walk : SignedWalk (DerivativePositive (relabelNetwork G r) x)
      (DerivativeNegative (relabelNetwork G r) x) j i parity) :
    SignedWalk (DerivativePositive G (relabelState r x))
      (DerivativeNegative G (relabelState r x)) (r.forward j) (r.forward i) parity := by
  induction walk with
  | nil u => exact SignedWalk.nil (r.forward u)
  | pos edge tail ih => exact SignedWalk.pos ((relabel_positive_derivative G r x _ _).mp edge) ih
  | neg edge tail ih => exact SignedWalk.neg ((relabel_negative_derivative G r x _ _).mp edge) ih

theorem relabel_no_negative_cycle (G : Network B) (r : VertexRelabel A B)
    (noCycle : NoDerivativeNegativeCycle G) : NoDerivativeNegativeCycle (relabelNetwork G r) := by
  intro x start vertices distinct cycle
  have lifted := relabel_derivative_walk G r x cycle.unmarked
  obtain ⟨u, sources, unique, negative⟩ := negative_walk_has_simple_cycle lifted
  exact noCycle (relabelState r x) u sources unique negative

theorem relabel_fixed (G : Network B) (r : VertexRelabel A B) (x : A → Prop)
    (h : fixed (relabelNetwork G r) x) : fixed G (relabelState r x) := by
  intro b
  have eq := (relabel_output G r x (r.backward b)).symm.trans (h (r.backward b))
  simpa [relabelState, r.rightInverse] using eq

/-- Enumerate precisely the coordinates left free on a face. -/
noncomputable def freeVertices (S : Fin n → Prop) : List (Fin n) := by
  classical
  exact (List.finRange n).filter (fun i => decide (¬ S i))

theorem freeVertices_mem (S : Fin n → Prop) (i : Fin n) : i ∈ freeVertices S ↔ ¬ S i := by
  classical
  simp [freeVertices, List.mem_finRange]

theorem freeVertices_nodup (S : Fin n → Prop) : (freeVertices S).Nodup := by
  classical
  exact List.Sublist.nodup List.filter_sublist (List.nodup_finRange n)

theorem freeVertices_smaller (S : Fin n → Prop) (nonempty : ∃ i, S i) : (freeVertices S).length < n := by
  classical
  obtain ⟨i, fixed⟩ := nonempty
  have lt : (freeVertices S).length < (List.finRange n).length := by
    unfold freeVertices
    exact List.length_filter_lt_length_iff_exists.mpr ⟨i, List.mem_finRange i, by simpa using fixed⟩
  simpa using lt

/-- Relabel a proper subtype of `Fin n` as an ordinary smaller `Fin m`. -/
noncomputable def freeVerticesRelabel (S : Fin n → Prop) :
    VertexRelabel (Fin (freeVertices S).length) {i : Fin n // ¬ S i} where
  forward i := ⟨(freeVertices S)[i.val], (freeVertices_mem S _).mp (List.getElem_mem i.isLt)⟩
  backward i := ⟨(freeVertices S).idxOf i.val,
    List.idxOf_lt_length_iff.mpr ((freeVertices_mem S i.val).mpr i.property)⟩
  leftInverse i := by
    apply Fin.ext
    have bound : (freeVertices S).idxOf (freeVertices S)[i.val] < (freeVertices S).length :=
      List.idxOf_lt_length_iff.mpr (List.getElem_mem i.isLt)
    exact (List.Nodup.getElem_inj (freeVertices_nodup S)).mp (List.getElem_idxOf bound)
  rightInverse i := by
    apply Subtype.ext
    exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((freeVertices_mem S i.val).mpr i.property))

/-- The smaller-dimension hypothesis on ordinary finite networks implies the
    subtype hypothesis used by the formal minimal-counterexample reductions. -/
theorem smaller_dimensions_imply_proper_subtypes (n : Nat)
    (smaller : ∀ m, m < n → ∀ G : Network (Fin m), NoDerivativeNegativeCycle G → ∃ x, fixed G x) :
    ∀ S : Fin n → Prop, (∃ i, S i) → ∀ H : Network {j : Fin n // ¬ S j},
      NoDerivativeNegativeCycle H → ∃ x, fixed H x := by
  intro S nonempty H noCycle
  let r := freeVerticesRelabel S
  obtain ⟨x, fixed'⟩ := smaller (freeVertices S).length (freeVertices_smaller S nonempty)
    (relabelNetwork H r) (relabel_no_negative_cycle H r noCycle)
  exact ⟨relabelState r x, relabel_fixed H r x fixed'⟩

/-- A negative self-loop in a disjoint conjunction row always activates at
    a state which satisfies all its positive literals. -/
theorem no_negative_self_loop (G : Network V) (v : V)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) : ¬ G.negative v v := by
  intro edge
  let x : V → Prop := fun j => G.positive j v
  have localEdge : negativeLocal G x v v :=
    ⟨edge, fun _ _ input => input, fun j _ input positive => disjoint j v positive input⟩
  have derivative := local_negative_derivative G x v v localEdge (fun p => disjoint v v p edge)
  have cycle : MarkedWalk (DerivativePositive G x) (DerivativeNegative G x) v v [v] true :=
    MarkedWalk.neg derivative (MarkedWalk.nil v)
  exact noCycle x v [v] (by simp) cycle

/-- The restrictions on every finite minimal counterexample used in the basic
    anchored SAT encoding. The only external hypothesis is that every smaller
    dimension satisfies the fixed-point theorem. -/
structure FiniteMinimalConditions (G : Network (Fin n)) : Prop where
  zeroFaces : ZeroFacesFixed G
  positiveAcyclic : acyclic G.positive
  noPositiveLoop : ∀ v, ¬ G.positive v v
  noNegativeLoop : ∀ v, ¬ G.negative v v
  nonemptyInputs : ∀ v, ∃ j, G.positive j v ∨ G.negative j v
  negativeOutgoing : ∀ v, ∃ i, G.negative v i
  unaryPositiveOutgoing : ∀ v (u : {j : Fin n // j ≠ v}) (negative : Bool),
    (∀ a, G.positive a v ↔ a = u.val ∧ negative = false) →
    (∀ a, G.negative a v ↔ a = u.val ∧ negative = true) → ∃ i, G.positive v i
  outgoingToComplement : ∀ S : Fin n → Prop, (∃ v, S v) → (∃ v, ¬ S v) →
    ∃ j i, S j ∧ ¬ S i ∧ (G.positive j i ∨ G.negative j i)

theorem finite_minimal_conditions (G : Network (Fin n))
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    FiniteMinimalConditions G := by
  classical
  have subtypes := smaller_dimensions_imply_proper_subtypes n smaller
  have faces := zero_faces_of_smaller_fixed G noCycle subtypes
  have dag := positive_acyclic G faces noFixed
  have noLoop : ∀ v, ¬ G.positive v v := fun v edge => dag v v edge (Reach.refl v)
  refine ⟨faces, dag, noLoop, fun v => no_negative_self_loop G v disjoint noCycle, ?_, ?_, ?_, ?_⟩
  · intro v
    by_cases someInput : ∃ j, G.positive j v ∨ G.negative j v
    · exact someInput
    · exfalso
      apply minimal_no_constant_row G v True noCycle noFixed subtypes
      intro x
      constructor
      · intro _; trivial
      · intro _
        exact ⟨fun j edge => False.elim (someInput ⟨j, Or.inl edge⟩),
          fun j edge => False.elim (someInput ⟨j, Or.inr edge⟩)⟩
  · intro v
    exact minimal_has_negative_outgoing G v disjoint noCycle noFixed (noLoop v) subtypes
  · intro v u negative positiveInput negativeInput
    exact minimal_unary_positive_outgoing G v u negative disjoint noCycle noFixed positiveInput negativeInput subtypes
  · intro S nonempty proper
    obtain ⟨j, i, jS, iS, edge⟩ := minimal_incoming_to_subset G (fun v => ¬ S v) proper
      (by obtain ⟨v, member⟩ := nonempty; exact ⟨v, fun absent => absent member⟩) noCycle noFixed subtypes
    exact ⟨j, i, Classical.not_not.mp jS, iS, edge⟩

/-- A disjoint-input theorem in the current dimension extends to networks
    with contradictory literals when all smaller dimensions are known. Such
    a contradictory row is identically false and can be restricted away. -/
theorem finite_fixed_of_disjoint (n : Nat)
    (smaller : ∀ m, m < n → ∀ G : Network (Fin m), NoDerivativeNegativeCycle G → ∃ x, fixed G x)
    (disjointFixed : ∀ G : Network (Fin n),
      (∀ a b, G.positive a b → ¬ G.negative a b) → NoDerivativeNegativeCycle G → ∃ x, fixed G x)
    (G : Network (Fin n)) (noCycle : NoDerivativeNegativeCycle G) : ∃ x, fixed G x := by
  classical
  by_cases disjoint : ∀ a b, G.positive a b → ¬ G.negative a b
  · exact disjointFixed G disjoint noCycle
  · by_cases fixedExists : ∃ x, fixed G x
    · exact fixedExists
    · exfalso
      have noFixed : ∀ x, ¬ fixed G x := fun x h => fixedExists ⟨x,h⟩
      have conflict : ∃ a b, G.positive a b ∧ G.negative a b := by
        by_cases conflict : ∃ a b, G.positive a b ∧ G.negative a b
        · exact conflict
        · exact False.elim (disjoint (fun a b p neg => conflict ⟨a,b,p,neg⟩))
      obtain ⟨a, b, p, neg⟩ := conflict
      apply minimal_no_constant_row G b False noCycle noFixed (smaller_dimensions_imply_proper_subtypes n smaller)
      intro x
      exact ⟨fun out => (out.2 a neg) (out.1 a p), False.elim⟩

/-- Disjoint-input fixed-point results in all dimensions through `n` prove
    the unrestricted conjunction theorem in those dimensions by induction. -/
theorem finite_range_fixed (n : Nat)
    (disjointFixed : ∀ m, m ≤ n → ∀ G : Network (Fin m),
      (∀ a b, G.positive a b → ¬ G.negative a b) → NoDerivativeNegativeCycle G → ∃ x, fixed G x) :
    ∀ m, m ≤ n → ∀ G : Network (Fin m), NoDerivativeNegativeCycle G → ∃ x, fixed G x := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro bound G noCycle
    exact finite_fixed_of_disjoint m (fun k less => ih k less (by omega)) (disjointFixed m bound) G noCycle

#print axioms finite_range_fixed
#print axioms finite_minimal_conditions
#print axioms freeVerticesRelabel
#print axioms smaller_dimensions_imply_proper_subtypes

end AndNet
