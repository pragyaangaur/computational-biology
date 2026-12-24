module

public import PositiveClosure

@[expose] public section

namespace AndNet

/-- A kernel is an independent set that every vertex outside the set reaches
    by one outgoing arc. -/
def IsKernel (edge : V → V → Prop) (set : V → Prop) : Prop :=
  (∀ u v, edge u v → set u → ¬ set v) ∧ (∀ u, ¬ set u → ∃ v, edge u v ∧ set v)

/-- The kernel condition is the fixed-point system of a negative and-net with
    all graph edges reversed. -/
theorem kernel_iff_negative_equations (edge : V → V → Prop) (set : V → Prop) :
    IsKernel edge set ↔ ∀ u, set u ↔ ∀ v, edge u v → ¬ set v := by
  classical
  constructor
  · intro kernel u
    constructor
    · intro member v arc
      exact kernel.1 u v arc member
    · intro noNeighbor
      by_cases member : set u
      · exact member
      · obtain ⟨v, arc, present⟩ := kernel.2 u member
        exact False.elim (noNeighbor v arc present)
  · intro equations
    constructor
    · intro u v arc member
      exact (equations u).mp member v arc
    · intro u absent
      by_cases neighbor : ∃ v, edge u v ∧ set v
      · exact neighbor
      · exfalso
        apply absent
        apply (equations u).mpr
        intro v arc member
        exact neighbor ⟨v, arc, member⟩

/-- The unsigned expansion introduces one subdivision vertex for each positive
    signed edge. A negative signed edge remains an ordinary unsigned edge. -/
abbrev Subdivision (G : Network V) := {edge : V × V // G.positive edge.1 edge.2}
abbrev ExpansionVertex (G : Network V) := Sum V (Subdivision G)

/-- The expanded graph is oriented in reverse, so its kernels encode the
    original and-net's conjunction equations. -/
def expansionArc (G : Network V) : ExpansionVertex G → ExpansionVertex G → Prop
  | .inl target, .inl source => G.negative source target
  | .inl target, .inr edge => edge.val.2 = target
  | .inr edge, .inl source => edge.val.1 = source
  | .inr _, .inr _ => False

def expansionState (G : Network V) (x : V → Prop) : ExpansionVertex G → Prop
  | .inl v => x v
  | .inr edge => ¬ x edge.val.1

/-- Every fixed point of an and-net yields a kernel after edge subdivision. -/
theorem fixed_to_expansion_kernel (G : Network V) (x : V → Prop) (h : fixed G x) :
    IsKernel (expansionArc G) (expansionState G x) := by
  classical
  apply (kernel_iff_negative_equations _ _).mpr
  intro vertex
  cases vertex with
  | inl target =>
    change x target ↔ ∀ v, expansionArc G (.inl target) v → ¬ expansionState G x v
    constructor
    · intro member v arc
      cases v with
      | inl source => exact ((h target).mpr member).2 source arc
      | inr edge =>
        change ¬¬ x edge.val.1
        intro absent
        apply absent
        have eq : edge.val.2 = target := arc
        exact ((h target).mpr member).1 edge.val.1 (eq ▸ edge.property)
    · intro noNeighbor
      apply (h target).mp
      constructor
      · intro source positive
        let aux : Subdivision G := ⟨(source, target), positive⟩
        have hn := noNeighbor (.inr aux) rfl
        exact Classical.not_not.mp hn
      · intro source negative
        exact noNeighbor (.inl source) negative
  | inr edge =>
    change ¬ x edge.val.1 ↔ ∀ v, expansionArc G (.inr edge) v → ¬ expansionState G x v
    constructor
    · intro absent v arc
      cases v with
      | inl source =>
        change edge.val.1 = source at arc
        subst source
        exact absent
      | inr other => exact False.elim arc
    · intro noNeighbor
      exact noNeighbor (.inl edge.val.1) rfl

/-- At a kernel, every subdivision vertex has the complement of its source's
    value. Projecting the kernel to the original vertices gives a fixed point. -/
theorem expansion_kernel_to_fixed (G : Network V) (set : ExpansionVertex G → Prop)
    (kernel : IsKernel (expansionArc G) set) : fixed G (fun i => set (.inl i)) := by
  classical
  have equations := (kernel_iff_negative_equations _ _).mp kernel
  have auxValue : ∀ edge : Subdivision G, set (.inr edge) ↔ ¬ set (.inl edge.val.1) := by
    intro edge
    constructor
    · intro member
      exact (equations (.inr edge)).mp member (.inl edge.val.1) rfl
    · intro absent
      apply (equations (.inr edge)).mpr
      intro v arc
      cases v with
      | inl source =>
        change edge.val.1 = source at arc
        subst source
        exact absent
      | inr other => exact False.elim arc
  intro target
  constructor
  · intro out
    apply (equations (.inl target)).mpr
    intro v arc
    cases v with
    | inl source => exact out.2 source arc
    | inr edge =>
      intro member
      have absent := (auxValue edge).mp member
      have eq : edge.val.2 = target := arc
      exact absent (out.1 edge.val.1 (eq ▸ edge.property))
  · intro member
    have noNeighbor := (equations (.inl target)).mp member
    constructor
    · intro source positive
      let edge : Subdivision G := ⟨(source, target), positive⟩
      by_cases present : set (.inl source)
      · exact present
      · exact False.elim (noNeighbor (.inr edge) rfl ((auxValue edge).mpr present))
    · intro source negative
      exact noNeighbor (.inl source) negative

/-- Fixed-point existence and expanded-kernel existence are equivalent. -/
theorem fixed_iff_expansion_kernel (G : Network V) :
    (∃ x, fixed G x) ↔ ∃ set, IsKernel (expansionArc G) set := by
  constructor
  · rintro ⟨x, fixedX⟩
    exact ⟨expansionState G x, fixed_to_expansion_kernel G x fixedX⟩
  · rintro ⟨set, kernel⟩
    exact ⟨fun i => set (.inl i), expansion_kernel_to_fixed G set kernel⟩

/-- Contract an auxiliary vertex towards the original source of its positive
    edge. The indicator accounts for half of a subdivided edge at endpoints. -/
def contractVertex (G : Network V) : ExpansionVertex G → V
  | .inl v => v
  | .inr edge => edge.val.1

def auxiliary (G : Network V) : ExpansionVertex G → Bool
  | .inl _ => false
  | .inr _ => true

def originalVertices (G : Network V) (vertices : List (ExpansionVertex G)) : List V :=
  vertices.filterMap fun vertex => match vertex with
    | .inl v => some v
    | .inr _ => none

/-- Contract an unsigned walk into a signed walk in the reversed original
    graph. Removing subdivision vertices preserves its parity when both
    endpoints are original vertices. -/
theorem contract_expansion_walk (G : Network V) {u v : ExpansionVertex G}
    {vertices : List (ExpansionVertex G)} {parity : Bool}
    (walk : MarkedWalk (fun _ _ => False) (expansionArc G) u v vertices parity) :
    MarkedWalk (fun a b => G.positive b a) (fun a b => G.negative b a)
      (contractVertex G u) (contractVertex G v) (originalVertices G vertices)
      ((parity ^^ auxiliary G u) ^^ auxiliary G v) := by
  induction walk with
  | nil u =>
    cases u <;> exact MarkedWalk.nil _
  | pos edge tail ih => exact False.elim edge
  | @neg a b c vertices parity edge tail ih =>
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        change G.negative b a at edge
        have h := MarkedWalk.neg (positive := fun a b => G.positive b a)
          (negative := fun a b => G.negative b a) edge ih
        cases parity <;> cases c <;>
          simpa [contractVertex, originalVertices, auxiliary] using h
      | inr b =>
        have eq : b.val.2 = a := edge
        have positive : G.positive b.val.1 a := eq ▸ b.property
        have h := MarkedWalk.pos (positive := fun a b => G.positive b a)
          (negative := fun a b => G.negative b a) positive ih
        cases parity <;> cases c <;>
          simpa [contractVertex, originalVertices, auxiliary] using h
    | inr a =>
      cases b with
      | inl b =>
        have eq : a.val.1 = b := edge
        subst b
        cases parity <;> cases c <;>
          simpa [contractVertex, originalVertices, auxiliary] using ih
      | inr b => exact False.elim edge

/-- The original vertices of a simple expanded cycle are still distinct. -/
theorem originalVertices_nodup (G : Network V) (vertices : List (ExpansionVertex G))
    (distinct : vertices.Nodup) : (originalVertices G vertices).Nodup := by
  induction vertices with
  | nil => simp [originalVertices]
  | cons head tail ih =>
    obtain ⟨fresh, unique⟩ := List.nodup_cons.mp distinct
    cases head with
    | inr edge => simpa [originalVertices] using ih unique
    | inl v =>
      simp only [originalVertices, List.filterMap_cons, List.nodup_cons]
      refine ⟨?_, ih unique⟩
      intro member
      obtain ⟨vertex, originalMember, found⟩ := List.mem_filterMap.mp member
      cases vertex with
      | inr aux => contradiction
      | inl w =>
        have eq : w = v := Option.some.inj found
        subst w
        exact fresh originalMember

/-- An odd simple expanded cycle starting at an original vertex contracts to
    a negative simple cycle of the reversed signed graph. -/
theorem contract_odd_simple_cycle (G : Network V) (u : V)
    (vertices : List (ExpansionVertex G)) (distinct : vertices.Nodup)
    (cycle : MarkedWalk (fun _ _ => False) (expansionArc G) (.inl u) (.inl u) vertices true) :
    (originalVertices G vertices).Nodup ∧
      MarkedWalk (fun a b => G.positive b a) (fun a b => G.negative b a) u u
        (originalVertices G vertices) true := by
  exact ⟨originalVertices_nodup G vertices distinct, contract_expansion_walk G cycle⟩

#print axioms contract_odd_simple_cycle
#print axioms fixed_iff_expansion_kernel

end AndNet
