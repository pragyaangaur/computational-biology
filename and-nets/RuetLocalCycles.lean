module

public import Std

@[expose] public section

namespace AndNet

structure Arc where
  source : Nat
  target : Nat
  negative : Bool
  positiveRequirements : List Nat
  negativeRequirements : List Nat
  deriving DecidableEq

def Satisfies (x : Nat → Bool) (positive negative : List Nat) : Prop :=
  (∀ i, i ∈ positive → x i = true) ∧ (∀ i, i ∈ negative → x i = false)

def compatible (positive negative : List Nat) : Bool :=
  !(positive.any fun i => negative.contains i)

theorem compatible_of_satisfies {x : Nat → Bool} {p n : List Nat}
    (h : Satisfies x p n) : compatible p n = true := by
  have noConflict : p.any (fun i => n.contains i) = false := by
    apply List.any_eq_false.mpr
    intro i hi hn
    have hp := h.1 i hi
    have hz := h.2 i (List.contains_iff_mem.mp hn)
    exact Bool.noConfusion (hp.symm.trans hz)
  unfold compatible
  rw [noConflict]
  rfl

theorem satisfies_append {x : Nat → Bool} {p n q m : List Nat}
    (h : Satisfies x p n) (g : Satisfies x q m) : Satisfies x (p ++ q) (n ++ m) := by
  constructor
  · intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact h.1 i hi
    · exact g.1 i hi
  · intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact h.2 i hi
    · exact g.2 i hi

/-- A local signed walk with distinct source vertices and prescribed length, endpoints, and sign parity. -/
inductive LocalWalk (arcs : List Arc) (x : Nat → Bool) : List Nat → Nat → Nat → Nat → Bool → Prop where
  | nil (seen : List Nat) (u : Nat) : LocalWalk arcs x seen 0 u u false
  | cons {e : Arc} {seen : List Nat} {len v : Nat} {parity : Bool}
      (member : e ∈ arcs) (fresh : e.source ∉ seen)
      (active : Satisfies x e.positiveRequirements e.negativeRequirements)
      (tail : LocalWalk arcs x (e.source :: seen) len e.target v parity) :
      LocalWalk arcs x seen (len+1) e.source v (e.negative ^^ parity)

/-- Search walks with a fixed length, accumulating the requirements that must
    hold for the entire walk at a single state. -/
def findWalk (arcs : List Arc) : Nat → List Nat → Nat → Nat → Bool → List Nat → List Nat → Bool
  | 0, _, current, target, parity, p, n => (current == target) && !parity && compatible p n
  | fuel+1, seen, current, target, parity, p, n =>
      !seen.contains current && arcs.any fun e =>
        e.source == current && compatible (p ++ e.positiveRequirements) (n ++ e.negativeRequirements) &&
          findWalk arcs fuel (current :: seen) e.target target (parity ^^ e.negative)
            (p ++ e.positiveRequirements) (n ++ e.negativeRequirements)

theorem xor_cancel_right (x y : Bool) : ((x ^^ y) ^^ x) = y := by cases x <;> cases y <;> rfl

/-- A genuine simple local walk cannot be lost by the finite search. -/
theorem findWalk_complete {arcs : List Arc} {x : Nat → Bool} {seen : List Nat}
    {len u v : Nat} {parity : Bool}
    (walk : LocalWalk arcs x seen len u v parity) (p n : List Nat) (h : Satisfies x p n) :
    findWalk arcs len seen u v parity p n = true := by
  induction walk generalizing p n with
  | nil seen u => simp [findWalk, compatible_of_satisfies h]
  | @cons e seen len v parity member fresh active tail ih =>
    have joined := satisfies_append h active
    have unused : seen.contains e.source = false := by
      cases q : seen.contains e.source
      · rfl
      · exact False.elim (fresh (List.contains_iff_mem.mp q))
    unfold findWalk
    rw [unused]
    simp only [Bool.not_false, Bool.true_and]
    apply List.any_eq_true.mpr
    refine ⟨e, member, ?_⟩
    simp only [BEq.refl, compatible_of_satisfies joined, Bool.true_and]
    rw [xor_cancel_right]
    exact ih _ _ joined

/-- Distinct sources bound any local walk by the size of its vertex list. -/
theorem LocalWalk.length_le_vertices {arcs : List Arc} {x : Nat → Bool}
    {seen : List Nat} {len u v : Nat} {parity : Bool}
    (walk : LocalWalk arcs x seen len u v parity) (vertices : List Nat)
    (sources : ∀ e ∈ arcs, e.source ∈ vertices)
    (distinct : seen.Nodup) (subset : seen ⊆ vertices) :
    len + seen.length ≤ vertices.length := by
  induction walk with
  | nil seen u => simpa using distinct.length_le_of_subset subset
  | @cons e seen len v parity member fresh active tail ih =>
    have distinct' : (e.source :: seen).Nodup := List.nodup_cons.mpr ⟨fresh, distinct⟩
    have subset' : e.source :: seen ⊆ vertices := by
      intro a ha
      rcases List.mem_cons.mp ha with eq | rest
      · subst a
        exact sources e member
      · exact subset rest
    have bound := ih distinct' subset'
    simp only [List.length_cons] at bound
    omega

/-- A nonempty local walk starts in the source set. -/
theorem LocalWalk.source_mem {arcs : List Arc} {x : Nat → Bool}
    {seen : List Nat} {len u v : Nat} {parity : Bool}
    (walk : LocalWalk arcs x seen len u v parity) (vertices : List Nat)
    (sources : ∀ e ∈ arcs, e.source ∈ vertices) (nonempty : 0 < len) :
    u ∈ vertices := by
  cases walk with
  | nil => omega
  | cons member _ _ _ => exact sources _ member

/-- The positive and negative input lists of Ruet's twelve-variable witness. -/
def ruetRows : List (List Nat × List Nat) :=
  [([], [2,9,10]), ([], [4,3,11]), ([], [0,5,6]), ([], [1,7,8]),
    ([0,5], []), ([0], []), ([1,7], []), ([1], []),
    ([2,9], []), ([2], []), ([3,11], []), ([3], [])]

/-- Generate the global edges and their off-predecessor local requirements. -/
def ruetArcs : List Arc := (List.range 12).flatMap fun i =>
  let row := ruetRows[i]!
  let mk (j : Nat) (negative : Bool) : Arc :=
    ⟨j, i, negative, row.1.filter (· != j), row.2.filter (· != j)⟩
  row.1.map (fun j => mk j false) ++ row.2.map (fun j => mk j true)

def ruetBadWalk : Bool := (List.range 12).any fun u =>
  (List.range 12).any fun k => findWalk ruetArcs (k+1) [] u u true [] []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ruet_search_false : ruetBadWalk = false := by decide

/-- No simple local signed closed walk of odd parity and length at most twelve occurs
    in the witness. In particular no negative simple cycle can occur. -/
theorem ruet_no_negative_local_walk (x : Nat → Bool) (u len : Nat)
    (hu : u < 12) (hpos : 0 < len) (hbound : len ≤ 12) :
    ¬ LocalWalk ruetArcs x [] len u u true := by
  intro walk
  have empty : Satisfies x [] [] := by simp [Satisfies]
  have found := findWalk_complete walk [] [] empty
  have bad : ruetBadWalk = true := by
    unfold ruetBadWalk
    apply List.any_eq_true.mpr
    refine ⟨u, List.mem_range.mpr hu, ?_⟩
    apply List.any_eq_true.mpr
    refine ⟨len-1, List.mem_range.mpr (by omega), ?_⟩
    have eq : len - 1 + 1 = len := by omega
    simpa only [eq] using found
  rw [ruet_search_false] at bad
  contradiction

/-- All sources in the generated witness belong to its twelve vertices. -/
theorem ruet_sources : ∀ e ∈ ruetArcs, e.source ∈ List.range 12 := by
  have checked : ruetArcs.all (fun e => (List.range 12).contains e.source) = true := by decide
  intro e member
  exact List.contains_iff_mem.mp (List.all_eq_true.mp checked e member)

/-- Every nonempty simple negative local closed walk is excluded, with its
    finite length bound derived from the distinct-source invariant. -/
theorem ruet_no_negative_cycle (x : Nat → Bool) (u len : Nat) (hpos : 0 < len) :
    ¬ LocalWalk ruetArcs x [] len u u true := by
  intro walk
  have hu := walk.source_mem (List.range 12) ruet_sources hpos
  have bound := walk.length_le_vertices (List.range 12) ruet_sources (by simp) (by simp)
  exact ruet_no_negative_local_walk x u len (List.mem_range.mp hu) hpos (by simpa using bound) walk

#print axioms ruet_search_false
#print axioms ruet_no_negative_local_walk
#print axioms ruet_no_negative_cycle

end AndNet
