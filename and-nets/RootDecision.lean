module

public import PositiveOrdering
public import FiniteDecision
public import FaceEncoding
public import SharedCircuit
public import FlatAssertions
public import NaryCircuit
public import StrongEncoding
public import AncestorOrderEncoding
public import RankedEncoding
public import CycleRefinement
public import NegativeOnly
public import SinglePositiveTarget
public import SinglePositiveSource
public import SinglePositiveSink
public import TwoPositiveSources
public import ActivationCoverage
public import ParityClosureEncoding
public import RootLexOrdering
public import ExprSimplification
public import RootCounters

@[expose] public section

namespace AndNet

def positiveOrderAssertions (n roots : Nat) : List (Expr (InputAtom (Fin n))) :=
  ((List.finRange n).flatMap fun i =>
    ((List.finRange n).filter (fun j => i.val ≤ j.val)).map fun j => .not (positiveAtom j i)) ++
  ((List.finRange n).map fun i =>
    let somePositive := Expr.any ((List.finRange n).map (fun j => positiveAtom j i))
    if i.val < roots then .not somePositive else somePositive)

theorem positive_order_assertions_valid (G : Network (Fin n)) (roots : Nat)
    (order : ∀ i j, G.positive i j → i.val < j.val)
    (root : ∀ i, (∀ u, ¬ G.positive u i) ↔ i.val < roots) :
    ∀ e ∈ positiveOrderAssertions n roots, e.evaluate (assignmentOfNetwork G) = true := by
  classical
  intro e member
  rcases List.mem_append.mp member with topological | rootMember
  · obtain ⟨i,_,found⟩ := List.mem_flatMap.mp topological
    obtain ⟨j,jMember,rfl⟩ := List.mem_map.mp found
    have opposite := of_decide_eq_true (List.mem_filter.mp jMember).2
    simp only [Expr.evaluate]
    have absent : (positiveAtom j i).evaluate (assignmentOfNetwork G) = false := by
      apply Bool.eq_false_iff.mpr
      intro positive
      have strict := order j i ((positive_atom_iff G j i).mp positive)
      omega
    rw [absent]
    rfl
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp rootMember
    have anyIff : (Expr.any ((List.finRange n).map (fun j => positiveAtom j i))).evaluate
        (assignmentOfNetwork G) = true ↔ ∃ u, G.positive u i := by
      simp [Expr.any_evaluate, List.any_eq_true, positive_atom_iff]
    by_cases before : i.val < roots
    · simp only [before, ite_eq_left, Expr.evaluate]
      have absent : (Expr.any ((List.finRange n).map (fun j => positiveAtom j i))).evaluate
          (assignmentOfNetwork G) = false := by
        apply Bool.eq_false_iff.mpr
        rintro h
        obtain ⟨u,edge⟩ := anyIff.mp h
        exact (root i).mpr before u edge
      rw [absent]
      rfl
    · simp only [before, ite_false]
      apply anyIff.mpr
      by_cases existsInput : ∃ u, G.positive u i
      · exact existsInput
      · exact False.elim (before ((root i).mp (fun u edge => existsInput ⟨u,edge⟩)))

/-- In an ordered positive graph, every vertex has a positive path from
some root, counting a zero-length path for a root itself. -/
theorem ordered_root_reaches (G : Network (Fin n)) (roots : Nat)
    (order : ∀ i j, G.positive i j → i.val < j.val)
    (root : ∀ i, (∀ u, ¬ G.positive u i) ↔ i.val < roots) (v : Fin n) :
    ∃ u, u.val < roots ∧ Reach G.positive u v := by
  classical
  suffices aux : ∀ value : Nat, ∀ v : Fin n, v.val = value →
      ∃ u, u.val < roots ∧ Reach G.positive u v from aux v.val v rfl
  intro value
  induction value using Nat.strongRecOn with
  | ind k ih =>
    intro v equal
    by_cases isRoot : v.val < roots
    · exact ⟨v,isRoot,Reach.refl v⟩
    · have existsInput : ∃ u, G.positive u v := by
        by_cases hasInput : ∃ u, G.positive u v
        · exact hasInput
        · exact False.elim (isRoot ((root v).mp (fun u edge => hasInput ⟨u,edge⟩)))
      obtain ⟨j,edge⟩ := existsInput
      have earlier := order j v edge
      obtain ⟨u,ur,reach⟩ := ih j.val (by omega) j rfl
      exact ⟨u,ur,Reach.trans reach (Reach.cons edge (Reach.refl v))⟩

/-- A nonempty minimal counterexample cannot have fewer than two positive
roots. With a unique root, its required negative outgoing arc would enter
one of its positive descendants. -/
theorem minimum_two_positive_roots (G : Network (Fin n)) (nonempty : 0 < n)
    (roots : Nat) (order : ∀ i j, G.positive i j → i.val < j.val)
    (root : ∀ i, (∀ u, ¬ G.positive u i) ↔ i.val < roots)
    (conditions : FiniteMinimalConditions G)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x) : 2 ≤ roots := by
  classical
  let first : Fin n := ⟨0, nonempty⟩
  obtain ⟨u, rootU, _⟩ := ordered_root_reaches G roots order root first
  by_cases enough : 2 ≤ roots
  · exact enough
  · exfalso
    have one : roots = 1 := by omega
    obtain ⟨j,negative⟩ := conditions.negativeOutgoing first
    obtain ⟨ancestor, rootA, path⟩ := ordered_root_reaches G roots order root j
    have eq : ancestor = first := Fin.ext (by simp [first]; omega)
    rw [eq] at path
    have localNoCycle : NoNegativeCycle G := by
      intro x start vertices distinct cycle
      exact no_local_negative_walk_of_derivative G noCycle disjoint x start cycle.unmarked
    exact positive_closure_of_no_negative_cycle G j first j conditions.zeroFaces noFixed localNoCycle
      path (Reach.refl j) negative

/-- A minimum counterexample has at least one positive edge, so its root
count is strictly smaller than the dimension. -/
theorem minimum_root_count_upper (G : Network (Fin n)) (roots : Nat) (bound : roots ≤ n)
    (root : ∀ i, (∀ u, ¬ G.positive u i) ↔ i.val < roots)
    (conditions : FiniteMinimalConditions G)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x) : roots < n := by
  obtain ⟨j,i,positive⟩ := minimum_has_positive_edge G conditions disjoint noCycle noFixed
  by_cases less : roots < n
  · exact less
  · have equal : roots = n := by omega
    have rootI := (root i).mpr (by rw [equal]; exact i.isLt)
    exact False.elim (rootI j positive)

/-- A minimum counterexample needs at least two coordinates with positive
inputs, by the single-positive-target fixed-point theorem. -/
theorem minimum_root_count_strict_upper (G : Network (Fin n)) (roots : Nat) (bound : roots ≤ n)
    (root : ∀ i, (∀ u, ¬ G.positive u i) ↔ i.val < roots)
    (conditions : FiniteMinimalConditions G)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    roots + 1 < n := by
  have upper := minimum_root_count_upper G roots bound root conditions disjoint noCycle noFixed
  by_cases strict : roots + 1 < n
  · exact strict
  · exfalso
    have equal : roots + 1 = n := by omega
    let v : Fin n := ⟨roots,upper⟩
    have single : ∀ j i, G.positive j i → i = v := by
      intro j i positive
      have notRoot : ¬ i.val < roots := fun before => (root i).mpr before j positive
      apply Fin.ext
      change i.val = roots
      have := i.isLt
      omega
    obtain ⟨x,h⟩ := single_positive_target_fixed G v single disjoint noCycle smaller
    exact noFixed x h

def rootAssertions (n roots maxCycle fuel faces : Nat) : List (Expr (InputAtom (Fin n))) :=
  minimalAssertions (List.finRange n) (finiteStates n) (boundedCycles n maxCycle) fuel ++
    finiteFaceAssertions n faces ++ positiveOrderAssertions n roots

def rootFormula (n roots maxCycle fuel faces : Nat) : Std.Sat.CNF Nat :=
  numberFormula (compileSharedAssertions (rootAssertions n roots maxCycle fuel faces))

def strongRootAssertions (n roots maxCycle fuel faces : Nat) : List (Expr (InputAtom (Fin n))) :=
  strongAssertions n maxCycle fuel faces ++ positiveOrderAssertions n roots

def strongRootFormula (n roots maxCycle fuel faces : Nat) : Std.Sat.CNF Nat :=
  numberFormula (compileSharedAssertions (strongRootAssertions n roots maxCycle fuel faces))

def orderedRootAssertions (n roots maxCycle fuel faces : Nat) : List (Expr (InputAtom (Fin n))) :=
  rankedAssertions n maxCycle fuel faces ++ positiveOrderAssertions n roots ++ ancestorCountOrderAssertions n

def orderedRootFormula (n roots maxCycle fuel faces : Nat) : Std.Sat.CNF Nat :=
  numberFormula (compileSharedAssertions (orderedRootAssertions n roots maxCycle fuel faces))

def degreeRootAssertions (n roots maxCycle fuel faces : Nat) : List (Expr (InputAtom (Fin n))) :=
  orderedRootAssertions n roots maxCycle fuel faces ++ ancestorDegreeOrderAssertions n

def degreeRootFormula (n roots maxCycle fuel faces : Nat) : Std.Sat.CNF Nat :=
  numberFormula (compileSharedAssertions (degreeRootAssertions n roots maxCycle fuel faces))

def lexRootAssertions (n roots maxCycle fuel faces : Nat) : List (Expr (InputAtom (Fin n))) :=
  degreeRootAssertions n roots maxCycle fuel faces ++ rootLexAssertions n

/-- Require local SCC rankings at the proper faces where two positive
roots are held at zero. These witnesses are already constrained by the
symbolic face equations when face depth is two. -/
def rootPairRankingAssertions (n roots : Nat) : List (Expr (InputAtom (Fin n))) :=
  ((List.finRange n).filter fun i => i.val < roots).flatMap fun i =>
    ((List.finRange n).filter fun j => i.val < j.val && j.val < roots).flatMap fun j =>
      faceRankingAssertions n [(i,false),(j,false)]

theorem root_pair_ranking_assertions_valid (G : Network (Fin n)) (roots : Nat)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) :
    ∀ e ∈ rootPairRankingAssertions n roots, e.evaluate (assignmentOfNetwork G) = true := by
  intro e member
  obtain ⟨i,_,remaining⟩ := List.mem_flatMap.mp member
  obtain ⟨j,_,found⟩ := List.mem_flatMap.mp remaining
  exact face_ranking_assertions_valid G [(i,false),(j,false)] disjoint noCycle e found

def pairRootAssertions (n roots maxCycle fuel faces : Nat) : List (Expr (InputAtom (Fin n))) :=
  degreeRootAssertions n roots maxCycle fuel faces ++ rootPairRankingAssertions n roots

/-- Values determined by the root prefix and strict positive topological
ordering. Positive ancestry includes the zero-length path. -/
def rootKnownValue (roots : Nat) : InputAtom (Fin n) → Option Bool
  | .pos j i => if i.val < roots ∨ i.val ≤ j.val then some false else none
  | .neg j i => if j = i then some false else none
  | .ancestor j i =>
    if j = i then some true else if i.val < roots ∨ i.val ≤ j.val then some false else none
  | .threshold sources _ _ count =>
    if count = 0 then some true else if sources.length < count then some false else none
  | _ => none

theorem ordered_reach_le (G : Network (Fin n))
    (order : ∀ i j, G.positive i j → i.val < j.val) {i j : Fin n}
    (reach : Reach G.positive i j) : i.val ≤ j.val := by
  induction reach with
  | refl => exact Nat.le_refl _
  | cons edge _ ih => exact Nat.le_trans (Nat.le_of_lt (order _ _ edge)) ih

theorem root_known_value_valid (G : Network (Fin n)) (roots : Nat)
    (conditions : FiniteMinimalConditions G)
    (order : ∀ i j, G.positive i j → i.val < j.val)
    (root : ∀ i, (∀ u, ¬ G.positive u i) ↔ i.val < roots) :
    ∀ a value, rootKnownValue roots a = some value → assignmentOfNetwork G a = value := by
  classical
  intro a value known
  cases a with
  | pos j i =>
    simp only [rootKnownValue] at known
    split at known
    · rename_i forbidden
      cases known
      apply Bool.eq_false_iff.mpr
      intro present
      have edge : G.positive j i := by simpa [assignmentOfNetwork] using present
      rcases forbidden with before | backwards
      · exact (root i).mpr before j edge
      · exact (Nat.not_lt_of_ge backwards) (order j i edge)
    · contradiction
  | neg j i =>
    simp only [rootKnownValue] at known
    split at known
    · rename_i equal
      cases known
      subst j
      simp [assignmentOfNetwork,conditions.noNegativeLoop]
    · contradiction
  | ancestor j i =>
    simp only [rootKnownValue] at known
    split at known
    · rename_i equal
      cases known
      subst j
      simp [assignmentOfNetwork,Reach.refl]
    · rename_i different
      split at known
      · rename_i forbidden
        cases known
        apply Bool.eq_false_iff.mpr
        intro present
        have reach : Reach G.positive j i := by simpa [assignmentOfNetwork] using present
        rcases forbidden with before | backwards
        · rcases Reach.last_or_same reach with equal | ⟨u,_,edge⟩
          · exact different equal
          · exact (root i).mpr before u edge
        · have le := ordered_reach_le G order reach
          exact different (Fin.ext (Nat.le_antisymm le backwards))
      · contradiction
  | threshold sources target ancestors count =>
    simp only [rootKnownValue] at known
    split at known
    · rename_i zero
      cases known
      subst count
      simp [assignmentOfNetwork]
    · split at known
      · rename_i tooLarge
        cases known
        apply Bool.eq_false_iff.mpr
        intro present
        have enough : count ≤ (sources.filter (fun j =>
          decide (if ancestors then Reach G.positive j target else G.negative j target))).length := by
          simpa [assignmentOfNetwork] using present
        have bound := List.length_filter_le (fun j =>
          decide (if ancestors then Reach G.positive j target else G.negative j target)) sources
        omega
      · contradiction
  | zeroAlternateReach _ _ | unionReach _ _ _ _ | unionRank _ _ _ _ | unionColor _ _ _ | activationRank _ _ _ _ | activationColor _ _ _ | face _ _ | faceRank _ _ _ _ | faceColor _ _ _ => contradiction

def compactAssertions (n roots : Nat) (base : List (Expr (InputAtom (Fin n)))) : List (Expr (InputAtom (Fin n))) :=
  (base.map (Expr.simplifyWith (rootKnownValue roots))).filter
    (fun e => match e with | .constant true => false | _ => true) ++
  positiveOrderAssertions n roots ++ (List.finRange n).map fun i => .not (negativeAtom i i)

def compactRootAssertions (n roots maxCycle fuel faces : Nat) : List (Expr (InputAtom (Fin n))) :=
  compactAssertions n roots (lexRootAssertions n roots maxCycle fuel faces)

def counterRootBase (n roots maxCycle fuel faces : Nat) : List (Expr (InputAtom (Fin n))) :=
  rankedAssertions n maxCycle fuel faces ++ positiveOrderAssertions n roots ++
    thresholdDefinitions n ++ counterRootOrdering n

def counterRootAssertions (n roots maxCycle fuel faces : Nat) : List (Expr (InputAtom (Fin n))) :=
  compactAssertions n roots (counterRootBase n roots maxCycle fuel faces)

/-- Every strict ancestor has a final positive edge from an earlier vertex. -/
def exactAncestryAssertions (n : Nat) : List (Expr (InputAtom (Fin n))) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => j != i).map fun j =>
      .or (.not (ancestorAtom j i))
        (Expr.any (((List.finRange n).filter fun k => k.val < i.val).map fun k =>
          .and (ancestorAtom j k) (positiveAtom k i)))

theorem exact_ancestry_assertions_valid (G : Network (Fin n))
    (order : ∀ i j, G.positive i j → i.val < j.val) :
    ∀ e ∈ exactAncestryAssertions n, e.evaluate (assignmentOfNetwork G) = true := by
  classical
  intro e member
  obtain ⟨i,_,rest⟩ := List.mem_flatMap.mp member
  obtain ⟨j,jMember,rfl⟩ := List.mem_map.mp rest
  have different : j ≠ i := by
    simpa using (List.mem_filter.mp jMember).2
  simp only [Expr.evaluate,Bool.or_eq_true]
  by_cases reach : Reach G.positive j i
  · apply Or.inr
    rcases Reach.last_or_same reach with eq | ⟨k,pre,last⟩
    · exact False.elim (different eq)
    · rw [Expr.any_evaluate]
      apply List.any_eq_true.mpr
      refine ⟨.and (ancestorAtom j k) (positiveAtom k i), List.mem_map.mpr
        ⟨k,List.mem_filter.mpr ⟨List.mem_finRange k,decide_eq_true (order k i last)⟩,rfl⟩,?_⟩
      simp only [Expr.evaluate,Bool.and_eq_true]
      exact ⟨(ancestor_atom_iff G j k).mpr pre,(positive_atom_iff G k i).mpr last⟩
  · apply Or.inl
    have absent : (ancestorAtom j i).evaluate (assignmentOfNetwork G) = false :=
      Bool.eq_false_iff.mpr (fun present => reach ((ancestor_atom_iff G j i).mp present))
    rw [absent]
    rfl

def exactRootAssertions (n roots maxCycle fuel faces : Nat) : List (Expr (InputAtom (Fin n))) :=
  compactAssertions n roots (counterRootBase n roots maxCycle fuel faces ++ exactAncestryAssertions n)

/-- Every assignment of the positive roots specifies a proper face with
a fixed point on the remaining coordinates and a valid local rank/coloring. -/
def rootFaceAssertions (n roots : Nat) : List (Expr (InputAtom (Fin n))) :=
  let coordinates := (List.finRange n).take roots
  if coordinates = [] then [] else
    (stateWords coordinates.length).flatMap fun bits =>
      let values : Fin n → Bool := fun i => bits.getD i.val false
      symbolicFace n coordinates values ++
        faceRankingAssertions n (coordinates.map fun i => (i,values i))

theorem root_face_assertions_valid (G : Network (Fin n)) (roots : Nat)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    ∀ e ∈ rootFaceAssertions n roots, e.evaluate (assignmentOfNetwork G) = true := by
  intro e member
  by_cases empty : (List.finRange n).take roots = []
  · simp [rootFaceAssertions,empty] at member
  · simp only [rootFaceAssertions,empty,ite_false] at member
    obtain ⟨bits,_,rest⟩ := List.mem_flatMap.mp member
    rcases List.mem_append.mp rest with face | ranks
    · exact symbolic_face_valid G _ _ empty noCycle noFixed smaller e face
    · exact face_ranking_assertions_valid G _ disjoint noCycle e ranks

def faceRootAssertions (n roots maxCycle fuel faces : Nat) : List (Expr (InputAtom (Fin n))) :=
  exactRootAssertions n roots maxCycle fuel faces ++ rootFaceAssertions n roots

def otherRootCoordinates (n roots : Nat) (v : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun i => decide (i.val < roots ∧ i ≠ v)

theorem other_root_mem (v i : Fin n) (roots : Nat) :
    i ∈ otherRootCoordinates n roots v ↔ i.val < roots ∧ i ≠ v := by
  simp [otherRootCoordinates]

/-- When every positive root other than v is pinned to zero, a fixed point
of that face must activate v. Otherwise all vertices would be zero, but
v's negative-only conjunction would evaluate to true. -/
theorem singleton_root_face_true (G : Network (Fin n)) (roots : Nat) (v : Fin n)
    (vRoot : v.val < roots) (nonempty : otherRootCoordinates n roots v ≠ [])
    (order : ∀ i j, G.positive i j → i.val < j.val)
    (root : ∀ i, (∀ u, ¬ G.positive u i) ↔ i.val < roots)
    (noCycle : NoDerivativeNegativeCycle G)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    (faceAtom ((otherRootCoordinates n roots v).map fun i => (i,false)) v).evaluate
      (assignmentOfNetwork G) = true := by
  classical
  let coordinates := otherRootCoordinates n roots v
  let data := coordinates.map fun i => (i,false)
  let state := selectedFace G data
  have selected := selected_face_valid G coordinates (fun _ => false) nonempty noCycle smaller
  have zero : ∀ i, i ∈ coordinates → ¬ state i := by
    intro i member trueI
    have impossible := (selected.1 i false (List.mem_map.mpr ⟨i,member,rfl⟩)).mp trueI
    contradiction
  have free : ∀ i, i ∉ coordinates → (output G state i ↔ state i) := by
    intro i absent
    apply selected.2 i
    rintro ⟨b,member⟩
    obtain ⟨j,belongs,eq⟩ := List.mem_map.mp member
    cases eq
    exact absent belongs
  apply (face_atom_iff G data v).mpr
  apply Classical.byContradiction
  intro absentV
  have allZero : ∀ i, ¬ state i := by
    intro i
    obtain ⟨u,uRoot,reach⟩ := ordered_root_reaches G roots order root i
    have zeroU : ¬ state u := by
      by_cases eq : u = v
      · simpa [eq] using absentV
      · exact zero u ((other_root_mem v u roots).mpr ⟨uRoot,eq⟩)
    exact zero_face_descendant_state G (fun j => j ∈ coordinates) state u i zero free zeroU reach
  have vFree : v ∉ coordinates := by
    intro h
    exact ((other_root_mem v v roots).mp h).2 rfl
  have out : output G state v :=
    ⟨fun j positive => False.elim ((root v).mpr vRoot j positive), fun j _ => allZero j⟩
  exact absentV ((free v vFree).mp out)

def singletonRootAssertions (n roots : Nat) : List (Expr (InputAtom (Fin n))) :=
  ((List.finRange n).filter fun v => v.val < roots).flatMap fun v =>
    let coordinates := otherRootCoordinates n roots v
    if coordinates = [] then [] else
      symbolicFace n coordinates (fun _ => false) ++ zeroFacePropagation n coordinates ++
        [faceAtom (coordinates.map fun i => (i,false)) v]

theorem singleton_root_assertions_valid (G : Network (Fin n)) (roots : Nat)
    (order : ∀ i j, G.positive i j → i.val < j.val)
    (root : ∀ i, (∀ u, ¬ G.positive u i) ↔ i.val < roots)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    ∀ e ∈ singletonRootAssertions n roots, e.evaluate (assignmentOfNetwork G) = true := by
  intro e member
  obtain ⟨v,vMember,rest⟩ := List.mem_flatMap.mp member
  have vRoot := of_decide_eq_true (List.mem_filter.mp vMember).2
  by_cases empty : otherRootCoordinates n roots v = []
  · simp [empty] at rest
  · simp only [empty,ite_false,List.mem_append,List.mem_singleton] at rest
    rcases rest with (face | zero) | eq
    · exact symbolic_face_valid G _ _ empty noCycle noFixed smaller e face
    · exact zero_face_propagation_valid G _ empty noCycle smaller e zero
    · subst e
      exact singleton_root_face_true G roots v vRoot empty order root noCycle smaller

def singletonFaceRootAssertions (n roots maxCycle fuel faces : Nat) : List (Expr (InputAtom (Fin n))) :=
  exactRootAssertions n roots maxCycle fuel faces ++ singletonRootAssertions n roots

/-- Each vertex can be excluded as the sole positive-edge source. -/
def twoPositiveSourceAssertions (n : Nat) : List (Expr (InputAtom (Fin n))) :=
  (List.finRange n).map fun i =>
    Expr.any (((List.finRange n).filter fun j => j != i).flatMap fun j =>
      (List.finRange n).map fun k => positiveAtom j k)

theorem two_positive_source_assertions_valid (G : Network (Fin n))
    (conditions : FiniteMinimalConditions G)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    ∀ e ∈ twoPositiveSourceAssertions n, e.evaluate (assignmentOfNetwork G) = true := by
  classical
  intro e member
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
  have other : ∃ j k, j ≠ i ∧ G.positive j k := by
    apply Classical.byContradiction
    intro absent
    have single : ∀ j k, G.positive j k → j = i := by
      intro j k positive
      by_cases eq : j = i
      · exact eq
      · exact False.elim (absent ⟨j,k,eq,positive⟩)
    obtain ⟨x,h⟩ := single_positive_source_fixed G i single
      (conditions.noPositiveLoop i) disjoint noCycle smaller
    exact noFixed x h
  obtain ⟨j,k,different,positive⟩ := other
  rw [Expr.any_evaluate]
  apply List.any_eq_true.mpr
  refine ⟨positiveAtom j k, List.mem_flatMap.mpr
    ⟨j,List.mem_filter.mpr ⟨List.mem_finRange j,by simpa using different⟩,
      List.mem_map.mpr ⟨k,List.mem_finRange k,rfl⟩⟩,
    (positive_atom_iff G j k).mpr positive⟩

def sourceRootAssertions (n roots maxCycle fuel faces : Nat) : List (Expr (InputAtom (Fin n))) :=
  singletonFaceRootAssertions n roots maxCycle fuel faces ++ twoPositiveSourceAssertions n

/-- Include the local rank constraints at the all-zero state and at every
state with a single active coordinate. These complete clamped faces are
independent of the particular fixed points selected for proper subfaces. -/
def sparseStateRankAssertions (n : Nat) : List (Expr (InputAtom (Fin n))) :=
  let coordinates := List.finRange n
  if coordinates = [] then [] else
    ((fun _ : Fin n => false) :: (coordinates.map fun j i => decide (i = j))).flatMap fun values =>
      symbolicFace n coordinates values ++ faceRankingAssertions n (coordinates.map fun i => (i,values i))

theorem sparse_state_rank_assertions_valid (G : Network (Fin n))
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    ∀ e ∈ sparseStateRankAssertions n, e.evaluate (assignmentOfNetwork G) = true := by
  intro e member
  by_cases empty : List.finRange n = []
  · simp [sparseStateRankAssertions,empty] at member
  · simp only [sparseStateRankAssertions,empty,ite_false] at member
    obtain ⟨values,_,found⟩ := List.mem_flatMap.mp member
    rcases List.mem_append.mp found with face | rank
    · exact symbolic_face_valid G _ values empty noCycle noFixed smaller e face
    · exact face_ranking_assertions_valid G _ disjoint noCycle e rank

def stateRootAssertions (n roots maxCycle fuel faces : Nat) : List (Expr (InputAtom (Fin n))) :=
  sourceRootAssertions n roots maxCycle fuel faces ++ sparseStateRankAssertions n

/-- Refuting every possible positive root count proves the dimension theorem
directly, without any internal anchor-existence premise. -/
theorem root_partition_formula_sound_nonempty (n maxCycle fuel faces : Nat) (nonempty : 0 < n)
    (unsat : ∀ roots, 2 ≤ roots → roots < n → (rootFormula n roots maxCycle fuel faces).Unsat)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x)
    (G : Network (Fin n)) (noCycle : NoDerivativeNegativeCycle G) : ∃ x, fixed G x := by
  classical
  apply finite_fixed_of_disjoint n smaller _ G noCycle
  intro original disjoint originalNoCycle
  by_cases found : ∃ x, fixed original x
  · exact found
  · have noFixed : ∀ x, ¬ fixed original x := fun x h => found ⟨x,h⟩
    have conditions := finite_minimal_conditions original disjoint originalNoCycle noFixed smaller
    obtain ⟨normal,normalDisjoint,normalNoCycle,normalNoFixed,normalized⟩ :=
      normalized_minimum_counterexample original conditions disjoint originalNoCycle noFixed
    have normalConditions := finite_minimal_conditions normal normalDisjoint normalNoCycle normalNoFixed smaller
    obtain ⟨r,roots,bound,order,root⟩ := positive_root_partition_exists normal normalConditions.positiveAcyclic
    let H := relabelNetwork normal r
    have hDisjoint : ∀ a b, H.positive a b → ¬ H.negative a b := fun a b => normalDisjoint _ _
    have hNoCycle := relabel_no_negative_cycle normal r normalNoCycle
    have hNoFixed : ∀ x, ¬ fixed H x := fun x fixed => normalNoFixed _ (relabel_fixed normal r x fixed)
    have hConditions := finite_minimal_conditions H hDisjoint hNoCycle hNoFixed smaller
    have hNormalized := relabel_normalized_unary normal r normalized
    have rootLower := minimum_two_positive_roots H nonempty roots order root hConditions hDisjoint hNoCycle hNoFixed
    have rootUpper := minimum_root_count_upper H roots bound root hConditions hDisjoint hNoCycle hNoFixed
    have satisfied : ∀ e ∈ rootAssertions n roots maxCycle fuel faces,
        e.evaluate (assignmentOfNetwork H) = true := by
      intro e member
      simp only [rootAssertions,List.mem_append] at member
      rcases member with (minimal | face) | ordered
      · exact minimal_assertions_valid H (finiteStates n) (boundedCycles n maxCycle) fuel
          (boundedCycles_valid n maxCycle) hConditions hNormalized hDisjoint hNoCycle hNoFixed smaller e minimal
      · exact finite_face_assertions_valid H faces hNoCycle smaller e face
      · exact positive_order_assertions_valid H roots order root e ordered
    exact False.elim (unsat_compilation_refutes _ (shared_unsat_refutes _
      ((numberFormula_unsat_iff _).mp (unsat roots rootLower rootUpper))) ⟨_,satisfied⟩)

theorem strong_root_partition_formula_sound (n maxCycle fuel faces : Nat) (nonempty : 0 < n)
    (unsat : ∀ roots, 2 ≤ roots → roots < n → (strongRootFormula n roots maxCycle fuel faces).Unsat)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x)
    (G : Network (Fin n)) (noCycle : NoDerivativeNegativeCycle G) : ∃ x, fixed G x := by
  classical
  apply finite_fixed_of_disjoint n smaller _ G noCycle
  intro original disjoint originalNoCycle
  by_cases found : ∃ x, fixed original x
  · exact found
  · have noFixed : ∀ x, ¬ fixed original x := fun x h => found ⟨x,h⟩
    have conditions := finite_minimal_conditions original disjoint originalNoCycle noFixed smaller
    obtain ⟨normal,normalDisjoint,normalNoCycle,normalNoFixed,normalized⟩ :=
      normalized_minimum_counterexample original conditions disjoint originalNoCycle noFixed
    have normalConditions := finite_minimal_conditions normal normalDisjoint normalNoCycle normalNoFixed smaller
    obtain ⟨r,roots,bound,order,root⟩ := positive_root_partition_exists normal normalConditions.positiveAcyclic
    let H := relabelNetwork normal r
    have hDisjoint : ∀ a b, H.positive a b → ¬ H.negative a b := fun a b => normalDisjoint _ _
    have hNoCycle := relabel_no_negative_cycle normal r normalNoCycle
    have hNoFixed : ∀ x, ¬ fixed H x := fun x fixed => normalNoFixed _ (relabel_fixed normal r x fixed)
    have hConditions := finite_minimal_conditions H hDisjoint hNoCycle hNoFixed smaller
    have hNormalized := relabel_normalized_unary normal r normalized
    have rootLower := minimum_two_positive_roots H nonempty roots order root hConditions hDisjoint hNoCycle hNoFixed
    have rootUpper := minimum_root_count_upper H roots bound root hConditions hDisjoint hNoCycle hNoFixed
    have satisfied : ∀ e ∈ strongRootAssertions n roots maxCycle fuel faces,
        e.evaluate (assignmentOfNetwork H) = true := by
      intro e member
      simp only [strongRootAssertions,List.mem_append] at member
      rcases member with structural | ordered
      · exact strong_assertions_valid H maxCycle fuel faces hConditions hNormalized hDisjoint hNoCycle hNoFixed smaller e structural
      · exact positive_order_assertions_valid H roots order root e ordered
    exact False.elim (unsat_compilation_refutes _ (shared_unsat_refutes _
      ((numberFormula_unsat_iff _).mp (unsat roots rootLower rootUpper))) ⟨_,satisfied⟩)

theorem ordered_root_partition_formula_sound (n maxCycle fuel faces : Nat) (nonempty : 0 < n)
    (unsat : ∀ roots, 2 ≤ roots → roots < n → (orderedRootFormula n roots maxCycle fuel faces).Unsat)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x)
    (G : Network (Fin n)) (noCycle : NoDerivativeNegativeCycle G) : ∃ x, fixed G x := by
  classical
  apply finite_fixed_of_disjoint n smaller _ G noCycle
  intro original disjoint originalNoCycle
  by_cases found : ∃ x, fixed original x
  · exact found
  · have noFixed : ∀ x, ¬ fixed original x := fun x h => found ⟨x,h⟩
    have conditions := finite_minimal_conditions original disjoint originalNoCycle noFixed smaller
    obtain ⟨normal,normalDisjoint,normalNoCycle,normalNoFixed,normalized⟩ :=
      normalized_minimum_counterexample original conditions disjoint originalNoCycle noFixed
    have normalConditions := finite_minimal_conditions normal normalDisjoint normalNoCycle normalNoFixed smaller
    obtain ⟨r,roots,bound,order,root,sorted⟩ := positive_sorted_root_partition_exists normal normalConditions.positiveAcyclic
    let H := relabelNetwork normal r
    have hDisjoint : ∀ a b, H.positive a b → ¬ H.negative a b := fun a b => normalDisjoint _ _
    have hNoCycle := relabel_no_negative_cycle normal r normalNoCycle
    have hNoFixed : ∀ x, ¬ fixed H x := fun x fixed => normalNoFixed _ (relabel_fixed normal r x fixed)
    have hConditions := finite_minimal_conditions H hDisjoint hNoCycle hNoFixed smaller
    have hNormalized := relabel_normalized_unary normal r normalized
    have rootLower := minimum_two_positive_roots H nonempty roots order root hConditions hDisjoint hNoCycle hNoFixed
    have rootUpper := minimum_root_count_upper H roots bound root hConditions hDisjoint hNoCycle hNoFixed
    have satisfied : ∀ e ∈ orderedRootAssertions n roots maxCycle fuel faces,
        e.evaluate (assignmentOfNetwork H) = true := by
      intro e member
      simp only [orderedRootAssertions,List.mem_append] at member
      rcases member with (structural | ordered) | ancestors
      · exact ranked_assertions_valid H maxCycle fuel faces hConditions hNormalized hDisjoint hNoCycle hNoFixed smaller e structural
      · exact positive_order_assertions_valid H roots order root e ordered
      · exact ancestor_count_order_assertions_valid H sorted e ancestors
    exact False.elim (unsat_compilation_refutes _ (shared_unsat_refutes _
      ((numberFormula_unsat_iff _).mp (unsat roots rootLower rootUpper))) ⟨_,satisfied⟩)

theorem degree_root_partition_formula_sound (n maxCycle fuel faces : Nat) (nonempty : 0 < n)
    (unsat : ∀ roots, 2 ≤ roots → roots < n → (degreeRootFormula n roots maxCycle fuel faces).Unsat)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x)
    (G : Network (Fin n)) (noCycle : NoDerivativeNegativeCycle G) : ∃ x, fixed G x := by
  classical
  apply finite_fixed_of_disjoint n smaller _ G noCycle
  intro original disjoint originalNoCycle
  by_cases found : ∃ x, fixed original x
  · exact found
  · have noFixed : ∀ x, ¬ fixed original x := fun x h => found ⟨x,h⟩
    have conditions := finite_minimal_conditions original disjoint originalNoCycle noFixed smaller
    obtain ⟨normal,normalDisjoint,normalNoCycle,normalNoFixed,normalized⟩ :=
      normalized_minimum_counterexample original conditions disjoint originalNoCycle noFixed
    have normalConditions := finite_minimal_conditions normal normalDisjoint normalNoCycle normalNoFixed smaller
    obtain ⟨r,roots,bound,order,root,sorted⟩ := positive_degree_sorted_root_partition_exists normal normalConditions.positiveAcyclic
    let H := relabelNetwork normal r
    have hDisjoint : ∀ a b, H.positive a b → ¬ H.negative a b := fun a b => normalDisjoint _ _
    have hNoCycle := relabel_no_negative_cycle normal r normalNoCycle
    have hNoFixed : ∀ x, ¬ fixed H x := fun x fixed => normalNoFixed _ (relabel_fixed normal r x fixed)
    have hConditions := finite_minimal_conditions H hDisjoint hNoCycle hNoFixed smaller
    have hNormalized := relabel_normalized_unary normal r normalized
    have rootLower := minimum_two_positive_roots H nonempty roots order root hConditions hDisjoint hNoCycle hNoFixed
    have rootUpper := minimum_root_count_upper H roots bound root hConditions hDisjoint hNoCycle hNoFixed
    have satisfied : ∀ e ∈ degreeRootAssertions n roots maxCycle fuel faces,
        e.evaluate (assignmentOfNetwork H) = true := by
      intro e member
      simp only [degreeRootAssertions,orderedRootAssertions,List.mem_append] at member
      rcases member with ((structural | ordered) | ancestors) | degree
      · exact ranked_assertions_valid H maxCycle fuel faces hConditions hNormalized hDisjoint hNoCycle hNoFixed smaller e structural
      · exact positive_order_assertions_valid H roots order root e ordered
      · exact ancestor_count_order_assertions_valid H (fun i j before => (sorted i j before).1) e ancestors
      · exact ancestor_degree_order_assertions_valid H sorted e degree
    exact False.elim (unsat_compilation_refutes _ (shared_unsat_refutes _
      ((numberFormula_unsat_iff _).mp (unsat roots rootLower rootUpper))) ⟨_,satisfied⟩)

theorem root_partition_formula_sound (n maxCycle fuel faces : Nat)
    (unsat : ∀ roots ≤ n, (rootFormula n roots maxCycle fuel faces).Unsat)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x)
    (G : Network (Fin n)) (noCycle : NoDerivativeNegativeCycle G) : ∃ x, fixed G x := by
  by_cases nonempty : 0 < n
  · exact root_partition_formula_sound_nonempty n maxCycle fuel faces nonempty
      (fun roots _ upper => unsat roots (Nat.le_of_lt upper)) smaller G noCycle
  · have zero : n = 0 := by omega
    subst n
    exact ⟨fun _ => False, fun i => Fin.elim0 i⟩

def refinedRootAssertions (ordered : Bool) (n roots maxCycle fuel faces : Nat) (refinement : CycleRefinement n) :
    List (Expr (InputAtom (Fin n))) :=
  (if ordered then orderedRootAssertions n roots maxCycle fuel faces else strongRootAssertions n roots maxCycle fuel faces) ++
    refinementAssertions refinement

def refinedCompactRootAssertions (n roots maxCycle fuel faces : Nat) (refinement : CycleRefinement n) :
    List (Expr (InputAtom (Fin n))) :=
  compactRootAssertions n roots maxCycle fuel faces ++ refinementAssertions refinement

def refinedRootFormula (ordered : Bool) (n roots maxCycle fuel faces : Nat) (refinement : CycleRefinement n) :
    Std.Sat.CNF Nat :=
  numberFormula (compileSharedAssertions (refinedRootAssertions ordered n roots maxCycle fuel faces refinement))

theorem refined_root_partition_formula_sound (ordered : Bool) (n maxCycle fuel faces : Nat)
    (nonempty : 0 < n) (refinements : Nat → CycleRefinement n)
    (unsat : ∀ roots, 2 ≤ roots → roots < n →
      (refinedRootFormula ordered n roots maxCycle fuel faces (refinements roots)).Unsat)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x)
    (G : Network (Fin n)) (noCycle : NoDerivativeNegativeCycle G) : ∃ x, fixed G x := by
  classical
  apply finite_fixed_of_disjoint n smaller _ G noCycle
  intro original disjoint originalNoCycle
  by_cases found : ∃ x, fixed original x
  · exact found
  · have noFixed : ∀ x, ¬ fixed original x := fun x h => found ⟨x,h⟩
    have conditions := finite_minimal_conditions original disjoint originalNoCycle noFixed smaller
    obtain ⟨normal,normalDisjoint,normalNoCycle,normalNoFixed,normalized⟩ :=
      normalized_minimum_counterexample original conditions disjoint originalNoCycle noFixed
    have normalConditions := finite_minimal_conditions normal normalDisjoint normalNoCycle normalNoFixed smaller
    obtain ⟨r,roots,bound,order,root,sorted⟩ := positive_sorted_root_partition_exists normal normalConditions.positiveAcyclic
    let H := relabelNetwork normal r
    have hDisjoint : ∀ a b, H.positive a b → ¬ H.negative a b := fun a b => normalDisjoint _ _
    have hNoCycle := relabel_no_negative_cycle normal r normalNoCycle
    have hNoFixed : ∀ x, ¬ fixed H x := fun x fixed => normalNoFixed _ (relabel_fixed normal r x fixed)
    have hConditions := finite_minimal_conditions H hDisjoint hNoCycle hNoFixed smaller
    have hNormalized := relabel_normalized_unary normal r normalized
    have rootLower := minimum_two_positive_roots H nonempty roots order root hConditions hDisjoint hNoCycle hNoFixed
    have rootUpper := minimum_root_count_upper H roots bound root hConditions hDisjoint hNoCycle hNoFixed
    have satisfied : ∀ e ∈ refinedRootAssertions ordered n roots maxCycle fuel faces (refinements roots),
        e.evaluate (assignmentOfNetwork H) = true := by
      intro e member
      rcases List.mem_append.mp member with base | extra
      · cases ordered with
        | false =>
          simp only [Bool.false_eq_true,ite_false,strongRootAssertions,List.mem_append] at base
          rcases base with structural | orderMember
          · exact strong_assertions_valid H maxCycle fuel faces hConditions hNormalized hDisjoint hNoCycle hNoFixed smaller e structural
          · exact positive_order_assertions_valid H roots order root e orderMember
        | true =>
          simp only [ite_true,orderedRootAssertions,List.mem_append] at base
          rcases base with (structural | orderMember) | ancestors
          · exact ranked_assertions_valid H maxCycle fuel faces hConditions hNormalized hDisjoint hNoCycle hNoFixed smaller e structural
          · exact positive_order_assertions_valid H roots order root e orderMember
          · exact ancestor_count_order_assertions_valid H sorted e ancestors
      · exact refinement_assertions_valid H _ hDisjoint hNoCycle e extra
    exact False.elim (unsat_compilation_refutes _ (shared_unsat_refutes _
      ((numberFormula_unsat_iff _).mp (unsat roots rootLower rootUpper))) ⟨_,satisfied⟩)

/-- Every candidate positive sink must fail to receive a positive path
from at least one positive-input target. -/
def twoPositiveSinkAssertions (n roots : Nat) : List (Expr (InputAtom (Fin n))) :=
  (List.finRange n).map fun v => Expr.any
    (((List.finRange n).filter fun i => roots ≤ i.val).map fun i => .not (ancestorAtom i v))

theorem two_positive_sink_assertions_valid (G : Network (Fin n)) (roots : Nat)
    (root : ∀ i, (∀ u, ¬ G.positive u i) ↔ i.val < roots)
    (conditions : FiniteMinimalConditions G)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    ∀ e ∈ twoPositiveSinkAssertions n roots, e.evaluate (assignmentOfNetwork G) = true := by
  classical
  intro e member
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp member
  have other : ∃ i, roots ≤ i.val ∧ ¬ Reach G.positive i v := by
    apply Classical.byContradiction
    intro absent
    have single : ∀ j i, G.positive j i → Reach G.positive i v := by
      intro j i positive
      have nonroot : roots ≤ i.val := by
        by_cases before : i.val < roots
        · exact False.elim ((root i).mpr before j positive)
        · omega
      by_cases reach : Reach G.positive i v
      · exact reach
      · exact False.elim (absent ⟨i,nonroot,reach⟩)
    obtain ⟨x,h⟩ := single_positive_sink_fixed G v single conditions.positiveAcyclic disjoint noCycle smaller
    exact noFixed x h
  obtain ⟨i,nonroot,unreachable⟩ := other
  rw [Expr.any_evaluate]
  apply List.any_eq_true.mpr
  refine ⟨.not (ancestorAtom i v), List.mem_map.mpr
    ⟨i,List.mem_filter.mpr ⟨List.mem_finRange i,decide_eq_true nonroot⟩,rfl⟩,?_⟩
  simp only [Expr.evaluate]
  rw [Bool.eq_false_iff.mpr (fun h => unreachable ((ancestor_atom_iff G i v).mp h))]
  rfl

def sinkRootAssertions (n roots maxCycle fuel faces : Nat) : List (Expr (InputAtom (Fin n))) :=
  sourceRootAssertions n roots maxCycle fuel faces ++ twoPositiveSinkAssertions n roots

def activationRootAssertions (n roots maxCycle fuel faces : Nat) : List (Expr (InputAtom (Fin n))) :=
  sourceRootAssertions n roots maxCycle fuel faces ++ rootActivationAssertions n roots

def unionRootAssertions (n roots maxCycle fuel faces : Nat) : List (Expr (InputAtom (Fin n))) :=
  sourceRootAssertions n roots maxCycle fuel faces ++
    compactAssertions n roots (rootActivationAssertions n roots ++ rootUnionAssertions n roots)

def sinkUnionRootAssertions (n roots maxCycle fuel faces : Nat) : List (Expr (InputAtom (Fin n))) :=
  unionRootAssertions n roots maxCycle fuel faces ++ twoPositiveSinkAssertions n roots

/-- Exclude every choice of two possible positive-edge sources. -/
def threePositiveSourceAssertions (n : Nat) : List (Expr (InputAtom (Fin n))) :=
  (List.finRange n).flatMap fun p => (List.finRange n).map fun q => Expr.any
    (((List.finRange n).filter fun j => j != p && j != q).flatMap fun j =>
      (List.finRange n).map fun i => positiveAtom j i)

theorem three_positive_source_assertions_valid (G : Network (Fin n))
    (conditions : FiniteMinimalConditions G)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    ∀ e ∈ threePositiveSourceAssertions n, e.evaluate (assignmentOfNetwork G) = true := by
  classical
  intro e member
  obtain ⟨p,_,rest⟩ := List.mem_flatMap.mp member
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp rest
  have other : ∃ j i, j ≠ p ∧ j ≠ q ∧ G.positive j i := by
    apply Classical.byContradiction
    intro absent
    have sources : ∀ j i, G.positive j i → j = p ∨ j = q := by
      intro j i positive
      by_cases sameP : j = p
      · exact Or.inl sameP
      · by_cases sameQ : j = q
        · exact Or.inr sameQ
        · exact False.elim (absent ⟨j,i,sameP,sameQ,positive⟩)
    obtain ⟨j,i,positive⟩ := minimum_has_positive_edge G conditions disjoint noCycle noFixed
    rcases sources j i positive with eq | eq
    · subst j
      obtain ⟨x,fixedX⟩ := two_positive_sources_fixed G q p i positive
        (fun a b edge => (sources a b edge).symm) disjoint noCycle smaller
      exact noFixed x fixedX
    · subst j
      obtain ⟨x,fixedX⟩ := two_positive_sources_fixed G p q i positive sources disjoint noCycle smaller
      exact noFixed x fixedX
  obtain ⟨j,i,neP,neQ,positive⟩ := other
  rw [Expr.any_evaluate]
  apply List.any_eq_true.mpr
  refine ⟨positiveAtom j i,List.mem_flatMap.mpr
    ⟨j,List.mem_filter.mpr ⟨List.mem_finRange j,by simp [neP,neQ]⟩,
      List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩⟩,(positive_atom_iff G j i).mpr positive⟩

/-- No row can contain every coordinate that supplies a positive input. -/
def noUniversalPositiveRowAssertions (n : Nat) : List (Expr (InputAtom (Fin n))) :=
  (List.finRange n).map fun v => Expr.any ((List.finRange n).flatMap fun j =>
    (List.finRange n).map fun i => .and (positiveAtom j i) (.not (positiveAtom j v)))

theorem no_universal_positive_row_assertions_valid (G : Network (Fin n))
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    ∀ e ∈ noUniversalPositiveRowAssertions n, e.evaluate (assignmentOfNetwork G) = true := by
  classical
  intro e member
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp member
  have other : ∃ j i, G.positive j i ∧ ¬ G.positive j v := by
    apply Classical.byContradiction
    intro absent
    have cover : ∀ j i, G.positive j i → G.positive j v := by
      intro j i positive
      by_cases present : G.positive j v
      · exact present
      · exact False.elim (absent ⟨j,i,positive,present⟩)
    obtain ⟨x,h⟩ := universal_positive_input_row_fixed G v cover disjoint noCycle smaller
    exact noFixed x h
  obtain ⟨j,i,positive,absent⟩ := other
  rw [Expr.any_evaluate]
  apply List.any_eq_true.mpr
  refine ⟨.and (positiveAtom j i) (.not (positiveAtom j v)),List.mem_flatMap.mpr
    ⟨j,List.mem_finRange j,List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩⟩,?_⟩
  simp only [Expr.evaluate,Bool.and_eq_true]
  refine ⟨(positive_atom_iff G j i).mpr positive,?_⟩
  have value : (positiveAtom j v).evaluate (assignmentOfNetwork G) = false :=
    Bool.eq_false_iff.mpr (fun h => absent ((positive_atom_iff G j v).mp h))
  rw [value]
  rfl

def sourceThreeRootAssertions (n roots maxCycle fuel faces : Nat) : List (Expr (InputAtom (Fin n))) :=
  sinkRootAssertions n roots maxCycle fuel faces ++ threePositiveSourceAssertions n ++ noUniversalPositiveRowAssertions n

def sourceThreeUnionRootAssertions (n roots maxCycle fuel faces : Nat) : List (Expr (InputAtom (Fin n))) :=
  sinkUnionRootAssertions n roots maxCycle fuel faces ++ threePositiveSourceAssertions n ++ noUniversalPositiveRowAssertions n

def parityRootAssertions (n roots maxCycle fuel faces : Nat) : List (Expr (InputAtom (Fin n))) :=
  sourceThreeRootAssertions n roots maxCycle fuel faces ++ compactAssertions n roots (rootParityAssertions n roots)

/-- For every row and every exceptional source, there is another positive
source that the row does not receive. Thus at least two positive sources
are missing from every row. -/
def twoMissingPositiveRowAssertions (n : Nat) : List (Expr (InputAtom (Fin n))) :=
  (List.finRange n).flatMap fun v => (List.finRange n).map fun p => Expr.any
    (((List.finRange n).filter fun j => j != p).flatMap fun j =>
      (List.finRange n).map fun i => .and (positiveAtom j i) (.not (positiveAtom j v)))

theorem two_missing_positive_row_assertions_valid (G : Network (Fin n))
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    ∀ e ∈ twoMissingPositiveRowAssertions n, e.evaluate (assignmentOfNetwork G) = true := by
  classical
  intro e member
  obtain ⟨v,_,rest⟩ := List.mem_flatMap.mp member
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp rest
  have other : ∃ j i, j ≠ p ∧ G.positive j i ∧ ¬ G.positive j v := by
    apply Classical.byContradiction
    intro absent
    have cover : ∀ j i, G.positive j i → j = p ∨ G.positive j v := by
      intro j i positive
      by_cases same : j = p
      · exact Or.inl same
      · by_cases present : G.positive j v
        · exact Or.inr present
        · exact False.elim (absent ⟨j,i,same,positive,present⟩)
    obtain ⟨x,h⟩ := one_excluded_positive_source_row_fixed G p v cover disjoint noCycle smaller
    exact noFixed x h
  obtain ⟨j,i,different,positive,absent⟩ := other
  rw [Expr.any_evaluate]
  apply List.any_eq_true.mpr
  refine ⟨.and (positiveAtom j i) (.not (positiveAtom j v)),List.mem_flatMap.mpr
    ⟨j,List.mem_filter.mpr ⟨List.mem_finRange j,by simp [different]⟩,
      List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩⟩,?_⟩
  simp only [Expr.evaluate,Bool.and_eq_true]
  refine ⟨(positive_atom_iff G j i).mpr positive,?_⟩
  have value : (positiveAtom j v).evaluate (assignmentOfNetwork G) = false :=
    Bool.eq_false_iff.mpr (fun h => absent ((positive_atom_iff G j v).mp h))
  rw [value]
  rfl

def missingRootAssertions (n roots maxCycle fuel faces : Nat) : List (Expr (InputAtom (Fin n))) :=
  sourceThreeRootAssertions n roots maxCycle fuel faces ++ twoMissingPositiveRowAssertions n

/-- Two omitted positive sources must occur together among the inputs of some row. -/
def omittedPositiveSourceExpression (n : Nat) (v j : Fin n) : Expr (InputAtom (Fin n)) :=
  .and (positiveOutgoingExpression (List.finRange n) j) (.not (positiveAtom j v))

theorem omitted_positive_source_expression_iff (G : Network (Fin n)) (v j : Fin n) :
    (omittedPositiveSourceExpression n v j).evaluate (assignmentOfNetwork G) = true ↔
      (∃ z, G.positive j z) ∧ ¬ G.positive j v := by
  simp [omittedPositiveSourceExpression, Expr.evaluate, Bool.and_eq_true,
    Bool.eq_false_iff, positive_atom_iff, positive_outgoing_expression_iff G _ List.mem_finRange]

/-- Whether two vertices have signed edges to a common row. This expression
is independent of the row from which the positive sources are omitted. -/
def sourceCooccurrenceExpression (n : Nat) (j k : Fin n) : Expr (InputAtom (Fin n)) :=
  Expr.any ((List.finRange n).map fun i => .and (edgeExpression (j,i)) (edgeExpression (k,i)))

theorem source_cooccurrence_expression_iff (G : Network (Fin n)) (j k : Fin n) :
    (sourceCooccurrenceExpression n j k).evaluate (assignmentOfNetwork G) = true ↔
      ∃ i, (G.positive j i ∨ G.negative j i) ∧ (G.positive k i ∨ G.negative k i) := by
  simp [sourceCooccurrenceExpression, Expr.any_evaluate, List.any_eq_true, Expr.evaluate, edge_expr_network]

def cooccurringOmittedSourceAssertions (n : Nat) : List (Expr (InputAtom (Fin n))) :=
  (List.finRange n).map fun v => Expr.any ((List.finRange n).flatMap fun j =>
    (List.finRange n).map fun k => .and (.constant (decide (j ≠ k)))
      (.and (omittedPositiveSourceExpression n v j) (.and (omittedPositiveSourceExpression n v k)
        (sourceCooccurrenceExpression n j k))))

theorem cooccurring_omitted_source_assertions_valid (G : Network (Fin n))
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    ∀ e ∈ cooccurringOmittedSourceAssertions n, e.evaluate (assignmentOfNetwork G) = true := by
  classical
  intro e member
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp member
  let optional : Fin n → Prop := fun j => (∃ z, G.positive j z) ∧ ¬ G.positive j v
  have pair : ∃ i j k, j ≠ k ∧ optional j ∧ optional k ∧
      (G.positive j i ∨ G.negative j i) ∧ (G.positive k i ∨ G.negative k i) := by
    apply Classical.byContradiction
    intro absent
    have cover : ∀ j i, G.positive j i → optional j ∨ G.positive j v := by
      intro j i edge
      by_cases present : G.positive j v
      · exact Or.inr present
      · exact Or.inl ⟨⟨i,edge⟩,present⟩
    have unique : ∀ i j k, optional j → optional k →
        (G.positive j i ∨ G.negative j i) → (G.positive k i ∨ G.negative k i) → j = k := by
      intro i j k oj ok ej ek
      apply Classical.byContradiction
      intro different
      exact absent ⟨i,j,k,different,oj,ok,ej,ek⟩
    obtain ⟨x,h⟩ := isolated_optional_sources_fixed G v optional cover unique disjoint noCycle smaller
    exact noFixed x h
  obtain ⟨i,j,k,different,oj,ok,ej,ek⟩ := pair
  have ordered : ∃ j k, j ≠ k ∧ optional j ∧ optional k ∧
      ∃ i, (G.positive j i ∨ G.negative j i) ∧ (G.positive k i ∨ G.negative k i) :=
    ⟨j,k,different,oj,ok,i,ej,ek⟩
  simpa [Expr.any_evaluate, List.any_eq_true, Expr.evaluate,
    omitted_positive_source_expression_iff, source_cooccurrence_expression_iff, optional] using ordered

def cooccurringRootAssertions (n roots maxCycle fuel faces : Nat) : List (Expr (InputAtom (Fin n))) :=
  missingRootAssertions n roots maxCycle fuel faces ++ cooccurringOmittedSourceAssertions n

/-- A false positive input or a true negative input at the selected zero-face
fixed point, with a source omitted from the clamped row's positive inputs. -/
def omittedBlockerExpression (n : Nat) (v j i : Fin n) : Expr (InputAtom (Fin n)) :=
  let state := faceAtom [(v,false)] j
  .and (omittedPositiveSourceExpression n v j)
    (.or (.and (positiveAtom j i) (.not state)) (.and (negativeAtom j i) state))

theorem omitted_blocker_expression_iff (G : Network (Fin n)) (v j i : Fin n) :
    (omittedBlockerExpression n v j i).evaluate (assignmentOfNetwork G) = true ↔
      ((∃ z, G.positive j z) ∧ ¬ G.positive j v) ∧
      ((G.positive j i ∧ ¬ selectedFace G [(v,false)] j) ∨
        (G.negative j i ∧ selectedFace G [(v,false)] j)) := by
  simp [omittedBlockerExpression, Expr.evaluate, Bool.and_eq_true, Bool.or_eq_true,
    Bool.eq_false_iff, omitted_positive_source_expression_iff, positive_atom_iff, negative_atom_iff, face_atom_iff]

def omittedBlockerAssertions (n : Nat) : List (Expr (InputAtom (Fin n))) :=
  (List.finRange n).map fun v => Expr.any ((List.finRange n).flatMap fun i =>
    (List.finRange n).flatMap fun j => (List.finRange n).map fun k =>
      .and (.constant (decide (j ≠ k))) (.and (omittedBlockerExpression n v j i)
        (omittedBlockerExpression n v k i)))

/-- The selected singleton zero face has all free equations satisfied and
its clamped equation has output one in a minimum counterexample. -/
theorem selected_zero_face_output (G : Network (Fin n)) (v : Fin n)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    ¬ selectedFace G [(v,false)] v ∧ output G (selectedFace G [(v,false)]) v ∧
      (∀ i, i ≠ v → (output G (selectedFace G [(v,false)]) i ↔ selectedFace G [(v,false)] i)) := by
  classical
  let x := selectedFace G [(v,false)]
  have chosen : FaceChoice G [(v,false)] x := by
    simpa [x] using selected_face_valid G [v] (fun _ => false) (by simp) noCycle smaller
  have zeroV : ¬ x v := by
    intro present
    have impossible := (chosen.1 v false (by simp)).mp present
    contradiction
  have free : ∀ i, i ≠ v → (output G x i ↔ x i) := by
    intro i different
    apply chosen.2 i
    rintro ⟨b,member⟩
    have same : i = v := by simpa using congrArg Prod.fst (List.mem_singleton.mp member)
    exact different same
  have outV : output G x v := by
    apply Classical.byContradiction
    intro absent
    apply noFixed x
    intro i
    by_cases same : i = v
    · subst i
      exact ⟨fun h => False.elim (absent h),fun h => False.elim (zeroV h)⟩
    · exact free i same
  exact ⟨zeroV,outV,free⟩

theorem omitted_blocker_assertions_valid (G : Network (Fin n))
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    ∀ e ∈ omittedBlockerAssertions n, e.evaluate (assignmentOfNetwork G) = true := by
  classical
  intro e member
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp member
  let x := selectedFace G [(v,false)]
  obtain ⟨zeroV,outV,free⟩ := selected_zero_face_output G v noCycle noFixed smaller
  let optional : Fin n → Prop := fun j => (∃ z, G.positive j z) ∧ ¬ G.positive j v
  let blocker : Fin n → Fin n → Prop := fun i j =>
    (G.positive j i ∧ ¬ x j) ∨ (G.negative j i ∧ x j)
  have pair : ∃ i j k, j ≠ k ∧ (optional j ∧ blocker i j) ∧ (optional k ∧ blocker i k) := by
    apply Classical.byContradiction
    intro absent
    have cover : ∀ j i, G.positive j i → optional j ∨ G.positive j v := by
      intro j i edge
      by_cases present : G.positive j v
      · exact Or.inr present
      · exact Or.inl ⟨⟨i,edge⟩,present⟩
    have unique : ∀ i j k, optional j → optional k → blocker i j → blocker i k → j = k := by
      intro i j k oj ok bj bk
      apply Classical.byContradiction
      intro different
      exact absent ⟨i,j,k,different,⟨oj,bj⟩,⟨ok,bk⟩⟩
    obtain ⟨y,h⟩ := isolated_optional_blockers_fixed G v x zeroV outV free optional cover unique disjoint noCycle smaller
    exact noFixed y h
  simpa [Expr.any_evaluate, List.any_eq_true, Expr.evaluate,
    omitted_blocker_expression_iff, optional, blocker, x] using pair

def blockerRootAssertions (n roots maxCycle fuel faces : Nat) : List (Expr (InputAtom (Fin n))) :=
  (cooccurringRootAssertions n roots maxCycle fuel faces ++
    ((List.finRange n).flatMap fun v => symbolicFace n [v] (fun _ => false))) ++ omittedBlockerAssertions n

def zeroAlternateReachAtom (v i : V) : Expr (InputAtom V) := .atom (.zeroAlternateReach v i)

theorem zero_alternate_reach_atom_iff (G : Network V) (v i : V) :
    (zeroAlternateReachAtom v i).evaluate (assignmentOfNetwork G) = true ↔ zeroFaceAlternateReach G v i := by
  classical
  simp [zeroAlternateReachAtom, Expr.evaluate, assignmentOfNetwork]

def zeroAlternateStateExpr (n : Nat) (v j : Fin n) : Expr (InputAtom (Fin n)) :=
  .or (positiveAtom j v) (.and (omittedPositiveSourceExpression n v j) (faceAtom [(v,false)] j))

theorem zero_alternate_state_iff (G : Network (Fin n)) (v j : Fin n) :
    (zeroAlternateStateExpr n v j).evaluate (assignmentOfNetwork G) = true ↔
      optionalActivationState G v (selectedFace G [(v,false)]) (omittedPositiveSource G v) j := by
  simp [zeroAlternateStateExpr, Expr.evaluate, Bool.or_eq_true, Bool.and_eq_true, positive_atom_iff,
    omitted_positive_source_expression_iff, face_atom_iff, optionalActivationState, omittedPositiveSource]

def zeroAlternateEdgeExpr (n : Nat) (v a b : Fin n) : Expr (InputAtom (Fin n)) :=
  let left := faceAtom [(v,false)] a
  let right := faceAtom [(v,false)] b
  let requirements := localRequirementsExpr n (zeroAlternateStateExpr n v) a b
  .or (.and (.and (positiveAtom a b) requirements)
    (.or (.and left right) (.and (.not left) (.not right))))
    (.and (.and (negativeAtom a b) requirements)
    (.or (.and left (.not right)) (.and (.not left) right)))

theorem zero_alternate_edge_iff (G : Network (Fin n)) (v a b : Fin n) :
    (zeroAlternateEdgeExpr n v a b).evaluate (assignmentOfNetwork G) = true ↔
      alternatingLocalEdge G (selectedFace G [(v,false)])
        (optionalActivationState G v (selectedFace G [(v,false)]) (omittedPositiveSource G v)) a b := by
  classical
  by_cases left : selectedFace G [(v,false)] a <;> by_cases right : selectedFace G [(v,false)] b <;>
    simp [zeroAlternateEdgeExpr, Expr.evaluate, Bool.eq_false_iff, positive_atom_iff, negative_atom_iff,
      face_atom_iff, local_requirements_expr_iff G _ _ (zero_alternate_state_iff G v),
      alternatingLocalEdge, positiveLocal, negativeLocal, LocalRequirements, left, right]

def zeroAlternateClosureAssertions (n : Nat) (v : Fin n) : List (Expr (InputAtom (Fin n))) :=
  ([zeroAlternateReachAtom v v] ++ (List.finRange n).map fun j =>
    .or (.not (zeroAlternateReachAtom v j)) (.not (edgeExpression (j,v)))) ++
    ((List.finRange n).flatMap fun a => (List.finRange n).map fun b =>
      .or (.not (zeroAlternateReachAtom v a)) (.or (.not (zeroAlternateEdgeExpr n v a b)) (zeroAlternateReachAtom v b)))

theorem zero_alternate_closure_assertions_valid (G : Network (Fin n)) (v : Fin n)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    ∀ e ∈ zeroAlternateClosureAssertions n v, e.evaluate (assignmentOfNetwork G) = true := by
  classical
  obtain ⟨zeroV,outV,_⟩ := selected_zero_face_output G v noCycle noFixed smaller
  have cover : ∀ j i, G.positive j i → omittedPositiveSource G v j ∨ G.positive j v := by
    intro j i edge
    by_cases present : G.positive j v
    · exact Or.inr present
    · exact Or.inl ⟨⟨i,edge⟩,present⟩
  obtain ⟨noPositive,noNegative⟩ := optional_alternating_reach_avoids_inputs G v _ zeroV outV
    (omittedPositiveSource G v) cover disjoint noCycle
  intro e member
  rcases List.mem_append.mp member with base | transition
  · rcases List.mem_append.mp base with initial | avoidance
    · have same := List.mem_singleton.mp initial
      subst e
      exact (zero_alternate_reach_atom_iff G v v).mpr (Reach.refl v)
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp avoidance
      simp only [Expr.evaluate, Bool.or_eq_true]
      by_cases reachable : zeroFaceAlternateReach G v j
      · apply Or.inr
        have absent : (edgeExpression (j,v)).evaluate (assignmentOfNetwork G) = false := by
          apply Bool.eq_false_iff.mpr
          intro input
          rcases (edge_expr_network G j v).mp input with positive | negative
          · exact noPositive j positive reachable
          · exact noNegative j negative reachable
        rw [absent]
        rfl
      · apply Or.inl
        rw [Bool.eq_false_iff.mpr (fun h => reachable ((zero_alternate_reach_atom_iff G v j).mp h))]
        rfl
  · obtain ⟨a,_,rest⟩ := List.mem_flatMap.mp transition
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp rest
    simp only [Expr.evaluate, Bool.or_eq_true]
    by_cases reachable : (zeroAlternateReachAtom v a).evaluate (assignmentOfNetwork G) = true
    · apply Or.inr
      by_cases edge : (zeroAlternateEdgeExpr n v a b).evaluate (assignmentOfNetwork G) = true
      · apply Or.inr
        exact (zero_alternate_reach_atom_iff G v b).mpr
          (Reach.trans ((zero_alternate_reach_atom_iff G v a).mp reachable)
            (Reach.cons ((zero_alternate_edge_iff G v a b).mp edge) (Reach.refl b)))
      · apply Or.inl
        rw [Bool.eq_false_iff.mpr edge]
        rfl
    · apply Or.inl
      rw [Bool.eq_false_iff.mpr reachable]
      rfl

def reachableBlockerPairAssertion (n : Nat) (v : Fin n) : Expr (InputAtom (Fin n)) :=
  Expr.any ((List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j =>
    (List.finRange n).map fun k => .and (.not (zeroAlternateReachAtom v i))
      (.and (.constant (decide (j ≠ k))) (.and
        (.and (zeroAlternateReachAtom v j) (omittedBlockerExpression n v j i))
        (.and (zeroAlternateReachAtom v k) (omittedBlockerExpression n v k i)))))

theorem reachable_blocker_pair_assertion_valid (G : Network (Fin n)) (v : Fin n)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    (reachableBlockerPairAssertion n v).evaluate (assignmentOfNetwork G) = true := by
  classical
  let x := selectedFace G [(v,false)]
  let optional := omittedPositiveSource G v
  let blocker : Fin n → Fin n → Prop := fun i j =>
    (G.positive j i ∧ ¬ x j) ∨ (G.negative j i ∧ x j)
  obtain ⟨zeroV,outV,free⟩ := selected_zero_face_output G v noCycle noFixed smaller
  have cover : ∀ j i, G.positive j i → optional j ∨ G.positive j v := by
    intro j i edge
    by_cases present : G.positive j v
    · exact Or.inr present
    · exact Or.inl ⟨⟨i,edge⟩,present⟩
  have pair : ∃ i j k, ¬ zeroFaceAlternateReach G v i ∧ j ≠ k ∧
      (zeroFaceAlternateReach G v j ∧ optional j ∧ blocker i j) ∧
      (zeroFaceAlternateReach G v k ∧ optional k ∧ blocker i k) := by
    apply Classical.byContradiction
    intro absent
    have unique : ∀ i j k, ¬ optionalAlternatingReach G v x optional i →
        optionalAlternatingReach G v x optional j → optionalAlternatingReach G v x optional k →
        optional j → optional k → blocker i j → blocker i k → j = k := by
      intro i j k outside rj rk oj ok bj bk
      apply Classical.byContradiction
      intro different
      exact absent ⟨i,j,k,outside,different,⟨rj,oj,bj⟩,⟨rk,ok,bk⟩⟩
    obtain ⟨y,h⟩ := isolated_reachable_optional_blockers_fixed G v x zeroV outV free optional cover unique disjoint noCycle smaller
    exact noFixed y h
  simpa [reachableBlockerPairAssertion, Expr.any_evaluate, List.any_eq_true, Expr.evaluate, Bool.eq_false_iff,
    zero_alternate_reach_atom_iff, omitted_blocker_expression_iff, optional, omittedPositiveSource, blocker, x] using pair

def reachableBlockerRootAssertions (n roots maxCycle fuel faces : Nat) : List (Expr (InputAtom (Fin n))) :=
  blockerRootAssertions n roots maxCycle fuel faces ++ ((List.finRange n).flatMap fun v =>
    zeroAlternateClosureAssertions n v ++ [reachableBlockerPairAssertion n v])

def missingParityRootAssertions (n roots maxCycle fuel faces : Nat) : List (Expr (InputAtom (Fin n))) :=
  parityRootAssertions n roots maxCycle fuel faces ++ twoMissingPositiveRowAssertions n

/-- Two Boolean predicates partition a root-count case by the last vertex's
positive indegree and whether it receives a positive arc from a nonroot. -/
def lastPositiveInputs (n : Nat) : List (Expr (InputAtom (Fin n))) :=
  ((List.finRange n).filter fun i => i.val + 1 == n).flatMap fun i =>
    ((List.finRange n).filter fun j => j.val < i.val).map fun j => positiveAtom j i

def lastNonrootPositiveInput (n roots : Nat) : Expr (InputAtom (Fin n)) :=
  Expr.any (((List.finRange n).filter fun i => i.val + 1 == n).flatMap fun i =>
    ((List.finRange n).filter fun j => roots ≤ j.val ∧ j.val < i.val).map fun j => positiveAtom j i)

/-- With exactly two nonroot coordinates, a positive edge between them
would make the final coordinate the unique positive sink. -/
theorem two_target_no_nonroot_positive (G : Network (Fin n)) (roots : Nat) (count : roots+2 = n)
    (order : ∀ j i, G.positive j i → j.val < i.val)
    (root : ∀ i, (∀ u, ¬ G.positive u i) ↔ i.val < roots)
    (conditions : FiniteMinimalConditions G)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    ∀ j i, roots ≤ j.val → ¬ G.positive j i := by
  intro j i nonroot positive
  have before := order j i positive
  have jValue : j.val = roots := by have := i.isLt; omega
  have iValue : i.val = roots+1 := by have := i.isLt; omega
  have single : ∀ a b, G.positive a b → Reach G.positive b i := by
    intro a b edge
    have after : roots ≤ b.val := by
      by_cases earlier : b.val < roots
      · exact False.elim ((root b).mpr earlier a edge)
      · omega
    by_cases equal : b = i
    · subst b
      exact Reach.refl i
    · have different : b.val ≠ i.val := fun h => equal (Fin.ext h)
      have same : b = j := by
        apply Fin.ext
        have := b.isLt
        omega
      subst b
      exact Reach.cons positive (Reach.refl i)
  obtain ⟨x,h⟩ := single_positive_sink_fixed G i single conditions.positiveAcyclic disjoint noCycle smaller
  exact noFixed x h

theorem last_nonroot_positive_input_false (G : Network (Fin n)) (roots : Nat) (count : roots+2 = n)
    (order : ∀ j i, G.positive j i → j.val < i.val)
    (root : ∀ i, (∀ u, ¬ G.positive u i) ↔ i.val < roots)
    (conditions : FiniteMinimalConditions G)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    (lastNonrootPositiveInput n roots).evaluate (assignmentOfNetwork G) = false := by
  apply Bool.eq_false_iff.mpr
  intro present
  rw [lastNonrootPositiveInput,Expr.any_evaluate] at present
  obtain ⟨e,member,active⟩ := List.any_eq_true.mp present
  obtain ⟨i,_,rest⟩ := List.mem_flatMap.mp member
  obtain ⟨j,jMember,rfl⟩ := List.mem_map.mp rest
  have nonroot := (of_decide_eq_true (List.mem_filter.mp jMember).2).1
  exact two_target_no_nonroot_positive G roots count order root conditions disjoint noCycle noFixed smaller
    j i nonroot ((positive_atom_iff G j i).mp active)

/-- If only two vertices receive positive inputs, both are positive sinks.
The last (ancestor-count sorted) vertex must have at least two positive
inputs. Otherwise the entire positive graph has just two positive edges. -/
theorem two_target_last_positive_degree_ge_two (G : Network (Fin n)) (roots : Nat) (count : roots+2 = n)
    (order : ∀ j i, G.positive j i → j.val < i.val)
    (root : ∀ i, (∀ u, ¬ G.positive u i) ↔ i.val < roots)
    (sorted : RootDegreeSorted G)
    (conditions : FiniteMinimalConditions G)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    (atLeastExpr (lastPositiveInputs n) 2).evaluate (assignmentOfNetwork G) = true := by
  classical
  by_cases enough : (atLeastExpr (lastPositiveInputs n) 2).evaluate (assignmentOfNetwork G) = true
  · exact enough
  · exfalso
    let a : Fin n := ⟨roots,by omega⟩
    let b : Fin n := ⟨roots+1,by omega⟩
    have nonroot_of_positive : ∀ j i, G.positive j i → roots ≤ i.val := by
      intro j i edge
      by_cases earlier : i.val < roots
      · exact False.elim ((root i).mpr earlier j edge)
      · omega
    have getInput : ∀ i, roots ≤ i.val → ∃ j, G.positive j i := by
      intro i after
      by_cases found : ∃ j, G.positive j i
      · exact found
      · have earlier := (root i).mp (fun j h => found ⟨j,h⟩)
        omega
    obtain ⟨q,qPositive⟩ := getInput b (by change roots ≤ roots+1; omega)
    let selected := (lastPositiveInputs n).filter (Expr.evaluate (assignmentOfNetwork G))
    have small : selected.length < 2 := by
      by_cases bound : 2 ≤ selected.length
      · exact False.elim (enough ((at_least_expr_iff _ _ _).mpr bound))
      · omega
    have lastMember : ∀ j, G.positive j b → positiveAtom j b ∈ selected := by
      intro j positive
      apply List.mem_filter.mpr
      refine ⟨List.mem_flatMap.mpr ⟨b,List.mem_filter.mpr ⟨List.mem_finRange b,?_⟩,
        List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_finRange j,decide_eq_true (order j b positive)⟩,rfl⟩⟩,
        (positive_atom_iff G j b).mpr positive⟩
      apply beq_iff_eq.mpr
      change roots+1+1 = n
      omega
    have qUnique : ∀ j, G.positive j b → j = q := by
      intro j positive
      by_cases same : j = q
      · exact same
      · have unequal : positiveAtom j b ≠ positiveAtom q b := by
          intro equal
          apply same
          simpa [positiveAtom] using equal
        have subset : [positiveAtom j b,positiveAtom q b] ⊆ selected := by
          intro e member
          simp only [List.mem_cons,List.not_mem_nil,or_false] at member
          rcases member with rfl | rfl
          · exact lastMember j positive
          · exact lastMember q qPositive
        have unique : [positiveAtom j b,positiveAtom q b].Nodup := by simp [unequal]
        have bound := unique.length_le_of_subset subset
        simp only [List.length_cons,List.length_nil] at bound
        omega
    have qRoot : ∀ j, ¬ G.positive j q := by
      apply (root q).mpr
      by_cases nonroot : roots ≤ q.val
      · exact False.elim (two_target_no_nonroot_positive G roots count order root conditions disjoint noCycle noFixed smaller q b nonroot qPositive)
      · omega
    have qNe : q ≠ b := by
      intro eq
      subst q
      exact conditions.noPositiveLoop b qPositive
    have ancestorB : (positiveAncestors G b).length = 2 := by
      have only : ∀ j, j ∈ positiveAncestors G b ↔ j ∈ [b,q] := by
        intro j
        rw [positive_ancestor_mem]
        simp only [List.mem_cons,List.not_mem_nil,or_false]
        constructor
        · intro path
          rcases Reach.last_or_same path with eq | ⟨k,pre,positive⟩
          · exact Or.inl eq
          · have same := qUnique k positive
            subst k
            rcases Reach.last_or_same pre with eq | ⟨t,_,edge⟩
            · exact Or.inr eq
            · exact False.elim (qRoot t edge)
        · rintro (rfl | rfl)
          · exact Reach.refl b
          · exact Reach.cons qPositive (Reach.refl b)
      have perm := (List.perm_ext_iff_of_nodup (positive_ancestor_unique G b) (by simp [Ne.symm qNe])).mpr only
      simpa using perm.length_eq
    have ancestorA : (positiveAncestors G a).length ≤ 2 := by
      have earlier : a.val < b.val := by change roots < roots+1; omega
      have size := (sorted a b earlier).1
      omega
    obtain ⟨p,pPositive⟩ := getInput a (by change roots ≤ roots; omega)
    have pUnique : ∀ j, G.positive j a → j = p := by
      intro j positive
      by_cases same : j = p
      · exact same
      · have ap : a ≠ p := by intro eq; subst p; exact conditions.noPositiveLoop a pPositive
        have aj : a ≠ j := by intro eq; subst j; exact conditions.noPositiveLoop a positive
        have unique : [a,p,j].Nodup := by simp [ap,aj,Ne.symm same]
        have subset : [a,p,j] ⊆ positiveAncestors G a := by
          intro k member
          simp only [List.mem_cons,List.not_mem_nil,or_false] at member
          apply (positive_ancestor_mem G k a).mpr
          rcases member with rfl | rfl | rfl
          · exact Reach.refl a
          · exact Reach.cons pPositive (Reach.refl a)
          · exact Reach.cons positive (Reach.refl a)
        have bound := unique.length_le_of_subset subset
        simp only [List.length_cons,List.length_nil] at bound
        omega
    have target : ∀ j i, G.positive j i → i = a ∨ i = b := by
      intro j i positive
      have after := nonroot_of_positive j i positive
      by_cases same : i = a
      · exact Or.inl same
      · apply Or.inr
        have different : i.val ≠ roots := fun h => same (Fin.ext h)
        apply Fin.ext
        change i.val = roots+1
        have := i.isLt
        omega
    have sources : ∀ j i, G.positive j i → j = p ∨ j = q := by
      intro j i positive
      rcases target j i positive with rfl | rfl
      · exact Or.inl (pUnique j positive)
      · exact Or.inr (qUnique j positive)
    have unary : ∀ i j k, G.positive j i → G.positive k i → j = k := by
      intro i j k first second
      rcases target j i first with rfl | rfl
      · exact (pUnique j first).trans (pUnique k second).symm
      · exact (qUnique j first).trans (qUnique k second).symm
    obtain ⟨x,h⟩ := two_positive_sources_unary_targets_fixed G p q b qPositive sources unary disjoint noCycle smaller
    exact noFixed x h

def splitLiteral (e : Expr A) (value : Bool) : Expr A :=
  if value then e else .not e

theorem split_literal_valid (e : Expr A) (assignment : A → Bool) (value : Bool)
    (h : e.evaluate assignment = value) : (splitLiteral e value).evaluate assignment = true := by
  cases value <;> simp [splitLiteral,Expr.evaluate,h]

def rootSplitAssertions (n roots mask : Nat) : List (Expr (InputAtom (Fin n))) :=
  [splitLiteral (atLeastExpr (lastPositiveInputs n) 2) (mask % 2 == 1),
    splitLiteral (lastNonrootPositiveInput n roots) (mask / 2 == 1)]

theorem root_split_covers (n roots : Nat) (assignment : InputAtom (Fin n) → Bool) :
    ∃ mask, mask < 4 ∧ ∀ e ∈ rootSplitAssertions n roots mask, e.evaluate assignment = true := by
  cases first : (atLeastExpr (lastPositiveInputs n) 2).evaluate assignment <;>
    cases second : (lastNonrootPositiveInput n roots).evaluate assignment
  · refine ⟨0,by decide,?_⟩
    intro e member
    simp only [rootSplitAssertions,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> apply split_literal_valid <;> simp [first,second]
  · refine ⟨2,by decide,?_⟩
    intro e member
    simp only [rootSplitAssertions,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> apply split_literal_valid <;> simp [first,second]
  · refine ⟨1,by decide,?_⟩
    intro e member
    simp only [rootSplitAssertions,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> apply split_literal_valid <;> simp [first,second]
  · refine ⟨3,by decide,?_⟩
    intro e member
    simp only [rootSplitAssertions,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> apply split_literal_valid <;> simp [first,second]

def rootMain (args : List String) : IO UInt32 := do
  let checkOnly := args.head? == some "--check"
  let mapOnly := args.head? == some "--map"
  let rest := if checkOnly || mapOnly then args.drop 1 else args
  let refinementPath : Option String := if rest.head? == some "--refine" then rest[1]? else none
  let rest := if refinementPath.isSome then rest.drop 2 else rest
  let split ← if rest.head? == some "--split" then do
    let some mask := rest[1]?.bind String.toNat? | throw (IO.userError "Expected root split mask")
    if mask ≥ 4 then throw (IO.userError "Root split mask must be below four")
    pure (some mask)
  else pure none
  let rest := if split.isSome then rest.drop 2 else rest
  let strong := rest.head? == some "--strong"
  let ordered := rest.head? == some "--ordered"
  let degree := rest.head? == some "--degree"
  let pair := rest.head? == some "--pair"
  let lex := rest.head? == some "--lex"
  let compact := rest.head? == some "--compact"
  let counter := rest.head? == some "--counter"
  let exactReach := rest.head? == some "--exact"
  let rootFaces := rest.head? == some "--root-faces"
  let singletonFaces := rest.head? == some "--singleton-faces"
  let source := rest.head? == some "--source"
  let state := rest.head? == some "--state-ranks"
  let activation := rest.head? == some "--activation-ranks"
  let union := rest.head? == some "--union-ranks"
  let sink := rest.head? == some "--sink"
  let sinkUnion := rest.head? == some "--sink-union"
  let sourceThree := rest.head? == some "--source-three"
  let sourceThreeUnion := rest.head? == some "--source-three-union"
  let parity := rest.head? == some "--parity-closure"
  let naryMissing := rest.head? == some "--nary-missing-sources"
  let flatMissing := rest.head? == some "--flat-missing-sources"
  let missing := rest.head? == some "--missing-sources" || flatMissing || naryMissing
  let missingParity := rest.head? == some "--missing-parity"
  let cooccurring := rest.head? == some "--cooccurring-sources"
  let reachableBlockers := rest.head? == some "--nary-reachable-blockers"
  let naryBlockers := rest.head? == some "--nary-omitted-blockers"
  let flatBlockers := rest.head? == some "--flat-omitted-blockers"
  let blockers := rest.head? == some "--omitted-blockers" || flatBlockers || naryBlockers || reachableBlockers
  let rest := if strong || ordered || degree || pair || lex || compact || counter || exactReach || rootFaces || singletonFaces || source || state || activation || union || sink || sinkUnion || sourceThree || sourceThreeUnion || parity || missing || missingParity || cooccurring || blockers then rest.drop 1 else rest
  match rest with
  | [dimension, rootCount, maxCycle, fuel, faces, path] =>
    let some n := dimension.toNat? | throw (IO.userError "Expected dimension")
    let some roots := rootCount.toNat? | throw (IO.userError "Expected root count")
    let some k := maxCycle.toNat? | throw (IO.userError "Expected maximum cycle length")
    let some depth := fuel.toNat? | throw (IO.userError "Expected positive reachability depth")
    let some faceDepth := faces.toNat? | throw (IO.userError "Expected face depth")
    let assertions := if reachableBlockers then reachableBlockerRootAssertions n roots k depth faceDepth
      else if blockers then blockerRootAssertions n roots k depth faceDepth
      else if cooccurring then cooccurringRootAssertions n roots k depth faceDepth
      else if missingParity then missingParityRootAssertions n roots k depth faceDepth
      else if missing then missingRootAssertions n roots k depth faceDepth
      else if parity then parityRootAssertions n roots k depth faceDepth
      else if sourceThreeUnion then sourceThreeUnionRootAssertions n roots k depth faceDepth
      else if sourceThree then sourceThreeRootAssertions n roots k depth faceDepth
      else if sinkUnion then sinkUnionRootAssertions n roots k depth faceDepth
      else if sink then sinkRootAssertions n roots k depth faceDepth
      else if union then unionRootAssertions n roots k depth faceDepth
      else if activation then activationRootAssertions n roots k depth faceDepth
      else if state then stateRootAssertions n roots k depth faceDepth
      else if source then sourceRootAssertions n roots k depth faceDepth
      else if singletonFaces then singletonFaceRootAssertions n roots k depth faceDepth
      else if rootFaces then faceRootAssertions n roots k depth faceDepth
      else if exactReach then exactRootAssertions n roots k depth faceDepth
      else if counter then counterRootAssertions n roots k depth faceDepth
      else if compact then compactRootAssertions n roots k depth faceDepth
      else if lex then lexRootAssertions n roots k depth faceDepth
      else if pair then pairRootAssertions n roots k depth faceDepth
      else if degree then degreeRootAssertions n roots k depth faceDepth
      else if ordered then orderedRootAssertions n roots k depth faceDepth
      else if strong then strongRootAssertions n roots k depth faceDepth else rootAssertions n roots k depth faceDepth
    let assertions ← if let some file := refinementPath then
      if strong || ordered || compact || sink || sourceThree || sinkUnion || parity || missing || missingParity || cooccurring || blockers then
        pure (assertions ++ refinementAssertions (← readCycleRefinement n file))
      else throw (IO.userError "Refinement is unavailable for this formula variant")
    else pure assertions
    let assertions := match split with
      | some mask => assertions ++ rootSplitAssertions n roots mask
      | none => assertions
    let raw := if naryMissing || naryBlockers || reachableBlockers then compileNaryAssertions assertions
      else if flatMissing || flatBlockers then compileFlatAssertions assertions else compileSharedAssertions assertions
    if mapOnly then
      exportNetworkMap n raw path
      return 0
    let formula := numberFormula raw
    if checkOnly then
      if let .proved count _ ← StreamingLRAT.checkCertificate formula path then
        IO.println s!"Root partition formal formula LRAT verified ({formula.clauses.size} clauses, {count} actions)"
        return 0
      IO.eprintln "LRAT verification failed"
      return 1
    exportDIMACS formula path
    IO.println s!"{formula.numLiterals} variables, {formula.clauses.size} clauses"
    return 0
  | _ =>
    IO.eprintln "Usage: root_decision [--check|--map] [--refine FILE] [--split MASK] [--strong|--ordered|--degree|--pair|--lex|--compact|--counter|--exact|--root-faces|--singleton-faces|--source|--state-ranks|--activation-ranks|--union-ranks|--sink|--sink-union|--source-three|--source-three-union|--parity-closure|--missing-sources|--missing-parity|--cooccurring-sources|--omitted-blockers|--flat-missing-sources|--flat-omitted-blockers|--nary-missing-sources|--nary-omitted-blockers|--nary-reachable-blockers] DIMENSION ROOTS MAX_CYCLE REACH_DEPTH FACES FILE"
    return 2

#print axioms degree_root_partition_formula_sound
#print axioms refined_root_partition_formula_sound
#print axioms ordered_root_partition_formula_sound
#print axioms strong_root_partition_formula_sound
#print axioms root_partition_formula_sound_nonempty
#print axioms root_partition_formula_sound
#print axioms minimum_two_positive_roots
#print axioms minimum_root_count_upper

end AndNet

