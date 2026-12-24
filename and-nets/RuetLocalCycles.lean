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

/-- A finite network is given by its positive and negative input lists. -/
abbrev Rows := List (List Nat × List Nat)

/-- Generate the global edges and their off-predecessor local requirements. -/
def rowArcs (rows : Rows) : List Arc := (List.range rows.length).flatMap fun i =>
  let row := rows[i]!
  let mk (j : Nat) (negative : Bool) : Arc :=
    ⟨j, i, negative, row.1.filter (· != j), row.2.filter (· != j)⟩
  row.1.map (fun j => mk j false) ++ row.2.map (fun j => mk j true)

def allSourcesInRange (rows : Rows) : Bool :=
  (rowArcs rows).all (fun e => (List.range rows.length).contains e.source)

def badWalk (rows : Rows) : Bool := (List.range rows.length).any fun u =>
  (List.range rows.length).any fun k => findWalk (rowArcs rows) (k+1) [] u u true [] []

/-- A finite search excluding every simple negative local cycle is sound for any
    concrete and-net whose input variables are within its vertex set. -/
theorem no_negative_cycle_of_search (rows : Rows) (sources : allSourcesInRange rows = true)
    (search : badWalk rows = false) (x : Nat → Bool) (u len : Nat) (hpos : 0 < len) :
    ¬ LocalWalk (rowArcs rows) x [] len u u true := by
  intro walk
  have inRange : ∀ e ∈ rowArcs rows, e.source ∈ List.range rows.length := by
    intro e member
    exact List.contains_iff_mem.mp (List.all_eq_true.mp sources e member)
  have hu := List.mem_range.mp (walk.source_mem (List.range rows.length) inRange hpos)
  have bound := walk.length_le_vertices (List.range rows.length) inRange (by simp) (by simp)
  have hbound : len ≤ rows.length := by simpa using bound
  have empty : Satisfies x [] [] := by simp [Satisfies]
  have found := findWalk_complete walk [] [] empty
  have bad : badWalk rows = true := by
    unfold badWalk
    apply List.any_eq_true.mpr
    refine ⟨u, List.mem_range.mpr hu, ?_⟩
    apply List.any_eq_true.mpr
    refine ⟨len-1, List.mem_range.mpr (by omega), ?_⟩
    have eq : len - 1 + 1 = len := by omega
    simpa only [eq] using found
  rw [search] at bad
  contradiction

/-- All Boolean words of a specified length. -/
def booleanWords : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (booleanWords n).map (false :: ·) ++ (booleanWords n).map (true :: ·)

theorem booleanWords_complete (n : Nat) (x : Fin n → Bool) : List.ofFn x ∈ booleanWords n := by
  induction n with
  | zero => simp [booleanWords]
  | succ n ih =>
    rw [List.ofFn_succ]
    have tail := ih (fun i => x i.succ)
    cases bit : x 0 with
    | false =>
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨_, tail, rfl⟩
    | true =>
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨_, tail, rfl⟩

def wordState (word : List Bool) (i : Nat) : Bool := word.getD i false

theorem wordState_complete (n : Nat) (x : Nat → Bool) (i : Nat) (h : i < n) :
    wordState (List.ofFn (fun j : Fin n => x j)) i = x i := by
  simp [wordState, List.getD_eq_getElem?_getD, h]

def rowValue (row : List Nat × List Nat) (x : Nat → Bool) : Bool :=
  row.1.all x && row.2.all (fun j => !x j)

def rowInputsInRange (rows : Rows) : Bool :=
  rows.all (fun row => (row.1 ++ row.2).all (fun j => j < rows.length))

def hasFixedPoint (rows : Rows) : Bool :=
  (booleanWords rows.length).any fun word =>
    (List.range rows.length).all fun i => rowValue rows[i]! (wordState word) == wordState word i

theorem rowValue_congr (row : List Nat × List Nat) (x y : Nat → Bool)
    (agree : ∀ j ∈ row.1 ++ row.2, x j = y j) : rowValue row x = rowValue row y := by
  apply Bool.eq_iff_iff.mpr
  simp only [rowValue, Bool.and_eq_true, List.all_eq_true]
  constructor <;> intro h <;> constructor
  · intro j hj
    rw [← agree j (List.mem_append_left _ hj)]
    exact h.1 j hj
  · intro j hj
    rw [← agree j (List.mem_append_right _ hj)]
    exact h.2 j hj
  · intro j hj
    rw [agree j (List.mem_append_left _ hj)]
    exact h.1 j hj
  · intro j hj
    rw [agree j (List.mem_append_right _ hj)]
    exact h.2 j hj

/-- If exhaustive Boolean-word evaluation finds no fixed point, the concrete
    network has no fixed point among arbitrary assignments to its coordinates. -/
theorem no_fixed_point_of_search (rows : Rows) (inputs : rowInputsInRange rows = true)
    (search : hasFixedPoint rows = false) (x : Nat → Bool) :
    ¬ ∀ i, i < rows.length → rowValue rows[i]! x = x i := by
  intro fixed
  let word := List.ofFn (fun j : Fin rows.length => x j)
  have agree : ∀ i, i < rows.length → wordState word i = x i :=
    fun i hi => wordState_complete rows.length x i hi
  have wordMem : word ∈ booleanWords rows.length := booleanWords_complete _ _
  have found : hasFixedPoint rows = true := by
    unfold hasFixedPoint
    apply List.any_eq_true.mpr
    refine ⟨word, wordMem, List.all_eq_true.mpr ?_⟩
    intro i hi
    have bound := List.mem_range.mp hi
    apply beq_iff_eq.mpr
    have rowMem : rows[i]! ∈ rows := by
      rw [getElem!_pos rows i bound]
      exact List.getElem_mem bound
    have valid := List.all_eq_true.mp inputs rows[i]! rowMem
    rw [rowValue_congr _ _ x (fun j hj => agree j (of_decide_eq_true (List.all_eq_true.mp valid j hj)))]
    rw [fixed i bound, agree i bound]
  rw [search] at found
  contradiction

/-- The positive and negative input lists of Ruet's twelve-variable witness. -/
def ruetRows : Rows :=
  [([], [2,9,10]), ([], [4,3,11]), ([], [0,5,6]), ([], [1,7,8]),
    ([0,5], []), ([0], []), ([1,7], []), ([1], []),
    ([2,9], []), ([2], []), ([3,11], []), ([3], [])]

theorem ruet_inputs : rowInputsInRange ruetRows = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ruet_fixed_search_false : hasFixedPoint ruetRows = false := by decide

theorem ruet_no_fixed_point_rows (x : Nat → Bool) :
    ¬ ∀ i, i < ruetRows.length → rowValue ruetRows[i]! x = x i :=
  no_fixed_point_of_search ruetRows ruet_inputs ruet_fixed_search_false x

def ruetArcs : List Arc := rowArcs ruetRows

def ruetBadWalk : Bool := badWalk ruetRows

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ruet_search_false : ruetBadWalk = false := by decide

theorem ruet_sources : allSourcesInRange ruetRows = true := by decide

/-- Every nonempty simple negative local closed walk is excluded. -/
theorem ruet_no_negative_cycle (x : Nat → Bool) (u len : Nat) (hpos : 0 < len) :
    ¬ LocalWalk ruetArcs x [] len u u true :=
  no_negative_cycle_of_search ruetRows ruet_sources ruet_search_false x u len hpos

/-- A version with the explicit finite length bound. -/
theorem ruet_no_negative_local_walk (x : Nat → Bool) (u len : Nat)
    (_hu : u < 12) (hpos : 0 < len) (_hbound : len ≤ 12) :
    ¬ LocalWalk ruetArcs x [] len u u true :=
  ruet_no_negative_cycle x u len hpos

#print axioms no_fixed_point_of_search
#print axioms ruet_no_fixed_point_rows
#print axioms no_negative_cycle_of_search

#print axioms ruet_search_false
#print axioms ruet_no_negative_local_walk
#print axioms ruet_no_negative_cycle

end AndNet
