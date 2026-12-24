module

public import MixedRootEncoding

@[expose] public section

namespace AndNet

/-- Place the two positive-input targets first, followed by the roots. -/
def targetFront (n roots : Nat) (count : roots+2 = n) (i : Fin n) : Fin n :=
  if h : i.val < 2 then ⟨roots+i.val,by omega⟩ else ⟨i.val-2,by have := i.isLt; omega⟩

def targetBack (n roots : Nat) (count : roots+2 = n) (i : Fin n) : Fin n :=
  if h : i.val < roots then ⟨i.val+2,by omega⟩ else ⟨i.val-roots,by have := i.isLt; omega⟩

def targetFrontRelabel (n roots : Nat) (count : roots+2 = n) : VertexRelabel (Fin n) (Fin n) where
  forward := targetFront n roots count
  backward := targetBack n roots count
  leftInverse i := by
    apply Fin.ext
    by_cases first : i.val < 2
    · have notBelow : ¬ roots+i.val < roots := by omega
      simp [targetFront, targetBack, first, notBelow] <;> omega
    · have below : i.val - 2 < roots := by have := i.isLt; omega
      simp [targetFront, targetBack, first, below] <;> omega
  rightInverse i := by
    apply Fin.ext
    by_cases root : i.val < roots
    · have notFirst : ¬ i.val + 2 < 2 := by omega
      simp [targetBack, targetFront, root, notFirst] <;> omega
    · have first : i.val - roots < 2 := by have := i.isLt; omega
      simp [targetBack, targetFront, root, first] <;> omega

/-- Encode the outgoing positive-edge pattern to the two target labels. -/
noncomputable def twoTargetKey (G : Network (Fin n)) (zero one j : Fin n) : Nat := by
  classical
  exact (if G.positive j zero then 1 else 0) + (if G.positive j one then 2 else 0)

theorem two_target_key_lt_four (G : Network (Fin n)) (zero one j : Fin n) :
    twoTargetKey G zero one j < 4 := by
  classical
  by_cases first : G.positive j zero <;> by_cases second : G.positive j one <;>
    simp [twoTargetKey,first,second]

/-- After moving targets to labels zero and one, sorting only the roots by
outgoing positive-edge pattern leaves every possible positive edge in the
same two target rows. -/
theorem grouped_two_target_relabel_exists (G : Network (Fin n)) (roots : Nat) (count : roots+2 = n)
    (order : ∀ j i, G.positive j i → j.val < i.val)
    (root : ∀ i, (∀ u, ¬ G.positive u i) ↔ i.val < roots)
    (conditions : FiniteMinimalConditions G)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    ∃ first second : VertexRelabel (Fin n) (Fin n),
      let K := relabelNetwork (relabelNetwork G first) second
      (∀ j i, K.positive j i → 2 ≤ j.val ∧ i.val < 2) ∧
      (∀ i j : Fin n, 2 ≤ i.val → i.val < j.val →
        twoTargetKey K ⟨0,by omega⟩ ⟨1,by omega⟩ i ≤ twoTargetKey K ⟨0,by omega⟩ ⟨1,by omega⟩ j) := by
  classical
  let first := targetFrontRelabel n roots count
  let H := relabelNetwork G first
  let zero : Fin n := ⟨0,by omega⟩
  let one : Fin n := ⟨1,by omega⟩
  have shapeH : ∀ j i, H.positive j i → 2 ≤ j.val ∧ i.val < 2 := by
    intro j i positive
    have original : G.positive (first.forward j) (first.forward i) := positive
    have target : roots ≤ (first.forward i).val := by
      by_cases before : (first.forward i).val < roots
      · exact False.elim ((root (first.forward i)).mpr before (first.forward j) original)
      · omega
    have source : (first.forward j).val < roots := by
      by_cases before : (first.forward j).val < roots
      · exact before
      · exact False.elim (two_target_no_nonroot_positive G roots count order root conditions disjoint noCycle noFixed smaller _ _ (by omega) original)
    constructor
    · by_cases before : j.val < 2
      · have impossible : roots+j.val < roots := by simpa [first,targetFrontRelabel,targetFront,before] using source
        omega
      · omega
    · by_cases before : i.val < 2
      · exact before
      · have impossible : roots ≤ i.val-2 := by simpa [first,targetFrontRelabel,targetFront,before] using target
        have bound := i.isLt
        omega
  obtain ⟨second, preserves, sorted⟩ := sorting_preserves_prefix n 2 (by omega) (twoTargetKey H zero one)
  let K := relabelNetwork H second
  refine ⟨first,second,?_⟩
  constructor
  · intro j i positive
    have shape := shapeH (second.forward j) (second.forward i) positive
    constructor
    · by_cases before : j.val < 2
      · rw [preserves j before] at shape
        omega
      · omega
    · have equal : second.forward i = i := by
        apply second.injective
        exact preserves (second.forward i) shape.2
      simpa [equal] using shape.2
  · intro i j after ordered
    have keyEq : ∀ u, twoTargetKey K zero one u = twoTargetKey H zero one (second.forward u) := by
      intro u
      have zeroFixed := preserves zero (by simp [zero])
      have oneFixed := preserves one (by simp [one])
      simp [twoTargetKey,K,relabelNetwork,zeroFixed,oneFixed]
    change twoTargetKey K zero one i ≤ twoTargetKey K zero one j
    rw [keyEq,keyEq]
    exact sorted i j after ordered

/-- The three thresholds of a sorted four-valued suffix are prefixes. -/
theorem sorted_target_cuts (n : Nat) (size : 2 ≤ n) (key : Fin n → Nat)
    (sorted : ∀ i j : Fin n, 2 ≤ i.val → i.val < j.val → key i ≤ key j) :
    ∃ first second third : Nat, 2 ≤ first ∧ first ≤ second ∧ second ≤ third ∧ third ≤ n ∧
      ∀ i : Fin n, 2 ≤ i.val →
        (key i < 1 ↔ i.val < first) ∧ (key i < 2 ↔ i.val < second) ∧ (key i < 3 ↔ i.val < third) := by
  have cutExists (threshold : Nat) : ∃ k ≤ n, 2 ≤ k ∧
      ∀ i : Fin n, 2 ≤ i.val → (key i < threshold ↔ i.val < k) := by
    obtain ⟨k, bound, initial⟩ := finite_prefix_exists (fun i : Fin n => i.val < 2 ∨ key i < threshold) (by
      intro i j ordered belongs
      by_cases before : i.val < 2
      · exact Or.inl before
      · apply Or.inr
        rcases belongs with earlier | small
        · omega
        · exact Nat.lt_of_le_of_lt (sorted i j (by omega) ordered) small)
    have lower : 2 ≤ k := by
      let one : Fin n := ⟨1,by omega⟩
      have present : one.val < 2 := by change 1 < 2; decide
      have before := (initial one).mp (Or.inl present)
      change 1 < k at before
      omega
    refine ⟨k,bound,lower,fun i after => ?_⟩
    simpa [show ¬ i.val < 2 by omega] using initial i
  obtain ⟨first, boundF, lowerF, cutF⟩ := cutExists 1
  obtain ⟨second,boundS,lowerS,cutS⟩ := cutExists 2
  obtain ⟨third,boundT,lowerT,cutT⟩ := cutExists 3
  have FS : first ≤ second := by
    by_cases le : first ≤ second
    · exact le
    · let i : Fin n := ⟨second,by omega⟩
      have small := (cutF i (by simp [i,lowerS])).mpr (by simp [i] <;> omega)
      have before := (cutS i (by simp [i,lowerS])).mp (show key i < 2 by omega)
      simp [i] at before
  have ST : second ≤ third := by
    by_cases le : second ≤ third
    · exact le
    · let i : Fin n := ⟨third,by omega⟩
      have small := (cutS i (by simp [i,lowerT])).mpr (by simp [i] <;> omega)
      have before := (cutT i (by simp [i,lowerT])).mp (show key i < 3 by omega)
      simp [i] at before
  exact ⟨first,second,third,lowerF,FS,ST,boundT,fun i after => ⟨cutF i after,cutS i after,cutT i after⟩⟩

/-- The four consecutive groups have no positive output, output only to
label zero, output only to label one, and output to both targets. -/
structure TargetTemplate where
  first : Nat
  second : Nat
  third : Nat
  deriving DecidableEq

def TargetTemplate.valid (template : TargetTemplate) (n : Nat) : Prop :=
  2 ≤ template.first ∧ template.first+2 ≤ template.second ∧
    template.second+2 ≤ template.third ∧ template.third ≤ n

def TargetTemplate.key (template : TargetTemplate) (j : Nat) : Nat :=
  if j < template.first then 0 else if j < template.second then 1 else if j < template.third then 2 else 3

def TargetTemplate.positive (template : TargetTemplate) (j i : Fin n) : Bool :=
  if j.val < 2 then false else if i.val = 0 then
    template.key j.val == 1 || template.key j.val == 3
  else if i.val = 1 then template.key j.val == 2 || template.key j.val == 3 else false

theorem another_omitted_positive_source (G : Network (Fin n)) (v p : Fin n)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    ∃ j i, j ≠ p ∧ G.positive j i ∧ ¬ G.positive j v := by
  classical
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

/-- Each target has at least two positive sources that the other target misses. -/
theorem exclusive_target_sources (G : Network (Fin n)) (size : 2 ≤ n)
    (shape : ∀ j i, G.positive j i → 2 ≤ j.val ∧ i.val < 2)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    (∀ p, ∃ j, j ≠ p ∧ 2 ≤ j.val ∧ twoTargetKey G ⟨0,by omega⟩ ⟨1,by omega⟩ j = 1) ∧
    (∀ p, ∃ j, j ≠ p ∧ 2 ≤ j.val ∧ twoTargetKey G ⟨0,by omega⟩ ⟨1,by omega⟩ j = 2) := by
  classical
  let zero : Fin n := ⟨0,by omega⟩
  let one : Fin n := ⟨1,by omega⟩
  constructor
  · intro p
    obtain ⟨j,i,different,present,absent⟩ := another_omitted_positive_source G one p disjoint noCycle noFixed smaller
    have geometry := shape j i present
    have target : i = zero := by
      apply Fin.ext
      have notOne : i.val ≠ 1 := fun h => absent (show G.positive j one from (Fin.ext h : i = one) ▸ present)
      change i.val = 0
      omega
    subst i
    refine ⟨j,different,geometry.1,?_⟩
    change twoTargetKey G zero one j = 1
    simp [twoTargetKey,present,absent]
  · intro p
    obtain ⟨j,i,different,present,absent⟩ := another_omitted_positive_source G zero p disjoint noCycle noFixed smaller
    have geometry := shape j i present
    have target : i = one := by
      apply Fin.ext
      have notZero : i.val ≠ 0 := fun h => absent (show G.positive j zero from (Fin.ext h : i = zero) ▸ present)
      change i.val = 1
      omega
    subst i
    refine ⟨j,different,geometry.1,?_⟩
    change twoTargetKey G zero one j = 2
    simp [twoTargetKey,present,absent]

/-- The sorted two-target positive graph is completely determined by three
cuts, with at least two exclusive positive sources for each target. -/
theorem sorted_two_target_template_exists (G : Network (Fin n)) (size : 2 ≤ n)
    (shape : ∀ j i, G.positive j i → 2 ≤ j.val ∧ i.val < 2)
    (sorted : ∀ i j : Fin n, 2 ≤ i.val → i.val < j.val →
      twoTargetKey G ⟨0,by omega⟩ ⟨1,by omega⟩ i ≤ twoTargetKey G ⟨0,by omega⟩ ⟨1,by omega⟩ j)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    ∃ template : TargetTemplate, template.valid n ∧
      ∀ j i, G.positive j i ↔ template.positive j i = true := by
  classical
  let zero : Fin n := ⟨0,by omega⟩
  let one : Fin n := ⟨1,by omega⟩
  let key := twoTargetKey G zero one
  obtain ⟨first,second,third,lower,FS,ST,upper,cuts⟩ := sorted_target_cuts n size key sorted
  obtain ⟨exclusiveZero,exclusiveOne⟩ := exclusive_target_sources G size shape disjoint noCycle noFixed smaller
  have exclusiveZeroBounds : ∀ j, 2 ≤ j.val → key j = 1 → first ≤ j.val ∧ j.val < second := by
    intro j after value
    obtain ⟨f,s,_⟩ := cuts j after
    change key j = 1 at value
    rw [value] at f s
    simp at f s
    exact ⟨by omega,s⟩
  have exclusiveOneBounds : ∀ j, 2 ≤ j.val → key j = 2 → second ≤ j.val ∧ j.val < third := by
    intro j after value
    obtain ⟨_,s,t⟩ := cuts j after
    rw [value] at s t
    simp at s t
    exact ⟨by omega,t⟩
  have widthZero : first+2 ≤ second := by
    obtain ⟨j,_,afterJ,keyJ⟩ := exclusiveZero zero
    obtain ⟨k,different,afterK,keyK⟩ := exclusiveZero j
    have jBound := exclusiveZeroBounds j afterJ keyJ
    have kBound := exclusiveZeroBounds k afterK keyK
    have distinct : k.val ≠ j.val := fun h => different (Fin.ext h)
    omega
  have widthOne : second+2 ≤ third := by
    obtain ⟨j,_,afterJ,keyJ⟩ := exclusiveOne zero
    obtain ⟨k,different,afterK,keyK⟩ := exclusiveOne j
    have jBound := exclusiveOneBounds j afterJ keyJ
    have kBound := exclusiveOneBounds k afterK keyK
    have distinct : k.val ≠ j.val := fun h => different (Fin.ext h)
    omega
  let template : TargetTemplate := ⟨first,second,third⟩
  refine ⟨template,⟨lower,widthZero,widthOne,upper⟩,?_⟩
  have pattern : ∀ j : Fin n, 2 ≤ j.val → template.key j.val = key j := by
    intro j after
    obtain ⟨f,s,t⟩ := cuts j after
    have bounded : key j < 4 := two_target_key_lt_four G zero one j
    by_cases beforeF : j.val < first
    · have small := f.mpr beforeF
      simp [TargetTemplate.key,template,beforeF] <;> omega
    · by_cases beforeS : j.val < second
      · have notSmall := fun h => beforeF (f.mp h)
        have small := s.mpr beforeS
        simp [TargetTemplate.key,template,beforeF,beforeS] <;> omega
      · by_cases beforeT : j.val < third
        · have notSmall := fun h => beforeS (s.mp h)
          have small := t.mpr beforeT
          simp [TargetTemplate.key,template,beforeF,beforeS,beforeT] <;> omega
        · have notSmall := fun h => beforeT (t.mp h)
          simp [TargetTemplate.key,template,beforeF,beforeS,beforeT] <;> omega
  intro j i
  by_cases before : j.val < 2
  · have absent : ¬ G.positive j i := fun present => by have := (shape j i present).1; omega
    simp [TargetTemplate.positive,before,absent]
  · have after : 2 ≤ j.val := by omega
    by_cases targetZero : i.val = 0
    · have same : i = zero := Fin.ext targetZero
      subst i
      by_cases firstPresent : G.positive j zero <;> by_cases secondPresent : G.positive j one <;>
        simp [TargetTemplate.positive, before, zero, pattern j after, key, twoTargetKey, firstPresent, secondPresent]
    · by_cases targetOne : i.val = 1
      · have same : i = one := Fin.ext targetOne
        subst i
        by_cases firstPresent : G.positive j zero <;> by_cases secondPresent : G.positive j one <;>
          simp [TargetTemplate.positive, before, one, pattern j after, key, twoTargetKey, firstPresent, secondPresent]
      · have absent : ¬ G.positive j i := fun present => by have := (shape j i present).2; omega
        simp [TargetTemplate.positive,before,targetZero,targetOne,absent]

/-- Enumerate every admissible choice of the three group boundaries. -/
def targetTemplates (n : Nat) : List TargetTemplate :=
  (((List.range (n+1)).flatMap fun first => (List.range (n+1)).flatMap fun second =>
    (List.range (n+1)).map fun third => (⟨first,second,third⟩ : TargetTemplate))).filter
      (fun template => decide (2 ≤ template.first ∧ template.first+2 ≤ template.second ∧
        template.second+2 ≤ template.third ∧ template.third ≤ n))

theorem target_template_mem (n : Nat) (template : TargetTemplate) :
    template ∈ targetTemplates n ↔ template.valid n := by
  rcases template with ⟨first,second,third⟩
  constructor
  · intro member
    have checked := (List.mem_filter.mp member).2
    change decide (2 ≤ first ∧ first+2 ≤ second ∧ second+2 ≤ third ∧ third ≤ n) = true at checked
    change 2 ≤ first ∧ first+2 ≤ second ∧ second+2 ≤ third ∧ third ≤ n
    exact of_decide_eq_true checked
  · intro valid
    change 2 ≤ first ∧ first+2 ≤ second ∧ second+2 ≤ third ∧ third ≤ n at valid
    obtain ⟨lower,FS,ST,upper⟩ := valid
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨first,List.mem_range.mpr (by omega),
      List.mem_flatMap.mpr ⟨second,List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨third,List.mem_range.mpr (by omega),rfl⟩⟩⟩,?_⟩
    change decide (2 ≤ first ∧ first+2 ≤ second ∧ second+2 ≤ third ∧ third ≤ n) = true
    exact decide_eq_true ⟨lower,FS,ST,upper⟩

theorem template_positive_shape (template : TargetTemplate) (j i : Fin n)
    (edge : template.positive j i = true) : 2 ≤ j.val ∧ i.val < 2 := by
  constructor
  · by_cases before : j.val < 2
    · simp [TargetTemplate.positive,before] at edge
    · omega
  · by_cases after : i.val < 2
    · exact after
    · have notZero : i.val ≠ 0 := by omega
      have notOne : i.val ≠ 1 := by omega
      by_cases before : j.val < 2 <;> simp [TargetTemplate.positive,before,notZero,notOne] at edge

theorem template_positive_reach_iff (G : Network (Fin n)) (template : TargetTemplate)
    (templateMatches : ∀ j i, G.positive j i ↔ template.positive j i = true) (j i : Fin n) :
    Reach G.positive j i ↔ j = i ∨ G.positive j i := by
  constructor
  · intro path
    rcases Reach.last_or_same path with same | ⟨k,pre,edge⟩
    · exact Or.inl same
    · rcases Reach.last_or_same pre with equal | ⟨t,_,previous⟩
      · subst k
        exact Or.inr edge
      · have first := (template_positive_shape template k i ((templateMatches k i).mp edge)).1
        have second := (template_positive_shape template t k ((templateMatches t k).mp previous)).2
        omega
  · rintro (rfl | edge)
    · exact Reach.refl _
    · exact Reach.cons edge (Reach.refl _)

/-- Every positive edge and every positive ancestor is known in a template. -/
def targetTemplateKnownValue (template : TargetTemplate) : InputAtom (Fin n) → Option Bool
  | .pos j i => some (template.positive j i)
  | .neg j i => if j = i then some false else none
  | .ancestor j i => some ((j == i) || template.positive j i)
  | _ => none

theorem target_template_known_value_valid (G : Network (Fin n)) (template : TargetTemplate)
    (templateMatches : ∀ j i, G.positive j i ↔ template.positive j i = true)
    (conditions : FiniteMinimalConditions G) :
    ∀ atom value, targetTemplateKnownValue template atom = some value → assignmentOfNetwork G atom = value := by
  classical
  intro atom value known
  cases atom with
  | pos j i =>
    simp only [targetTemplateKnownValue,Option.some.injEq] at known
    subst value
    apply Bool.eq_iff_iff.mpr
    simpa [assignmentOfNetwork] using templateMatches j i
  | neg j i =>
    simp only [targetTemplateKnownValue] at known
    split at known
    · rename_i same
      subst i
      cases known
      apply Bool.eq_false_iff.mpr
      intro present
      exact conditions.noNegativeLoop j (by simpa [assignmentOfNetwork] using present)
    · contradiction
  | ancestor j i =>
    simp only [targetTemplateKnownValue,Option.some.injEq] at known
    subst value
    apply Bool.eq_iff_iff.mpr
    simp [assignmentOfNetwork, template_positive_reach_iff G template templateMatches, templateMatches j i]
  | _ => contradiction

def targetTemplateLiterals (n : Nat) (template : TargetTemplate) : List (Expr (InputAtom (Fin n))) :=
  ((List.finRange n).flatMap fun i => (List.finRange n).map fun j =>
    splitLiteral (positiveAtom j i) (template.positive j i)) ++
    ((List.finRange n).map fun i => .not (negativeAtom i i))

theorem target_template_literals_valid (G : Network (Fin n)) (template : TargetTemplate)
    (templateMatches : ∀ j i, G.positive j i ↔ template.positive j i = true)
    (conditions : FiniteMinimalConditions G) :
    ∀ e ∈ targetTemplateLiterals n template, e.evaluate (assignmentOfNetwork G) = true := by
  intro e member
  rcases List.mem_append.mp member with fixed | loops
  · obtain ⟨i,_,rest⟩ := List.mem_flatMap.mp fixed
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp rest
    apply split_literal_valid
    have value := target_template_known_value_valid G template templateMatches conditions (.pos j i)
      (template.positive j i) rfl
    exact value
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp loops
    simp only [Expr.evaluate]
    rw [Bool.eq_false_iff.mpr (fun h => conditions.noNegativeLoop i ((negative_atom_iff G i i).mp h))]
    rfl

/-- Enumerate the activation states using only predecessors that are actual
positive inputs in this template. -/
def targetActivationKeys (n : Nat) (template : TargetTemplate) : List (Fin n × Option (Fin n)) :=
  ((List.finRange n).filter fun i => i.val < 2).flatMap fun i =>
    (none :: (((List.finRange n).filter fun j => template.positive j i).map some)).map fun predecessor => (i,predecessor)

def targetActivationData (n : Nat) (template : TargetTemplate) : List (List (Fin n × Option (Fin n))) :=
  let keys := targetActivationKeys n template
  [[]] ++ keys.map (fun key => [key]) ++ ((keys.flatMap fun first =>
    (keys.filter fun second => first.1.val < second.1.val).map fun second => [first,second]))

def targetParityAssertions (n : Nat) (template : TargetTemplate) : List (Expr (InputAtom (Fin n))) :=
  (targetActivationData n template).flatMap (unionParityAssertions n)

theorem target_parity_assertions_valid (G : Network (Fin n)) (template : TargetTemplate)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b) (noCycle : NoDerivativeNegativeCycle G) :
    ∀ e ∈ targetParityAssertions n template, e.evaluate (assignmentOfNetwork G) = true := by
  intro e member
  obtain ⟨data,_,found⟩ := List.mem_flatMap.mp member
  exact union_parity_assertions_valid G data disjoint noCycle e found

def targetTemplateBase (n maxCycle fuel faces : Nat) (template : TargetTemplate) : List (Expr (InputAtom (Fin n))) :=
  rankedAssertions n maxCycle fuel faces ++ twoMissingPositiveRowAssertions n ++
    ((List.finRange n).flatMap fun v => symbolicFace n [v] (fun _ => false) ++
      zeroAlternateClosureAssertions n v ++ [reachableBlockerPairAssertion n v]) ++ targetParityAssertions n template

theorem target_template_base_valid (G : Network (Fin n)) (maxCycle fuel faces : Nat) (template : TargetTemplate)
    (conditions : FiniteMinimalConditions G) (normalized : ∀ i j s, UnaryRow G i j s → s = false)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    ∀ e ∈ targetTemplateBase n maxCycle fuel faces template, e.evaluate (assignmentOfNetwork G) = true := by
  intro e member
  simp only [targetTemplateBase,List.mem_append] at member
  rcases member with ((ranked | missing) | reach) | parity
  · exact ranked_assertions_valid G maxCycle fuel faces conditions normalized disjoint noCycle noFixed smaller e ranked
  · exact two_missing_positive_row_assertions_valid G disjoint noCycle noFixed smaller e missing
  · obtain ⟨v,_,extra⟩ := List.mem_flatMap.mp reach
    rcases List.mem_append.mp extra with state | pair
    · rcases List.mem_append.mp state with face | closure
      · exact symbolic_face_valid G [v] (fun _ => false) (by simp) noCycle noFixed smaller e face
      · exact zero_alternate_closure_assertions_valid G v disjoint noCycle noFixed smaller e closure
    · have same := List.mem_singleton.mp pair
      subst e
      exact reachable_blocker_pair_assertion_valid G v disjoint noCycle noFixed smaller
  · exact target_parity_assertions_valid G template disjoint noCycle e parity

def targetTemplateAssertions (n maxCycle fuel faces : Nat) (template : TargetTemplate) : List (Expr (InputAtom (Fin n))) :=
  ((targetTemplateBase n maxCycle fuel faces template).map (Expr.simplifyWith (targetTemplateKnownValue template))).filter
    (fun e => match e with | .constant true => false | _ => true) ++ targetTemplateLiterals n template

def targetTemplateFormula (n maxCycle fuel faces : Nat) (template : TargetTemplate) : Std.Sat.CNF Nat :=
  numberFormula (compileNaryAssertions (targetTemplateAssertions n maxCycle fuel faces template))

theorem target_template_assertions_valid (G : Network (Fin n)) (maxCycle fuel faces : Nat) (template : TargetTemplate)
    (templateMatches : ∀ j i, G.positive j i ↔ template.positive j i = true)
    (conditions : FiniteMinimalConditions G) (normalized : ∀ i j s, UnaryRow G i j s → s = false)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    ∀ e ∈ targetTemplateAssertions n maxCycle fuel faces template, e.evaluate (assignmentOfNetwork G) = true := by
  intro e member
  rcases List.mem_append.mp member with simplified | fixed
  · obtain ⟨original,belongs,rfl⟩ := List.mem_map.mp (List.mem_filter.mp simplified).1
    rw [Expr.simplify_with_eval _ _ (target_template_known_value_valid G template templateMatches conditions)]
    exact target_template_base_valid G maxCycle fuel faces template conditions normalized disjoint noCycle noFixed smaller original belongs
  · exact target_template_literals_valid G template templateMatches conditions e fixed

/-- A checked refutation may use its own cycle and face depth. -/
structure TargetTemplateCase (n : Nat) (template : TargetTemplate) where
  maxCycle : Nat
  fuel : Nat
  faces : Nat
  unsat : (targetTemplateFormula n maxCycle fuel faces template).Unsat

/-- Refuting every fixed positive template excludes the entire two-target
root count without using any symmetry assumption about the negative graph. -/
theorem two_target_template_refutations_sound (G : Network (Fin n)) (roots : Nat)
    (count : roots+2 = n) (certificates : ∀ template, template.valid n → TargetTemplateCase n template)
    (order : ∀ j i, G.positive j i → j.val < i.val)
    (root : ∀ i, (∀ u, ¬ G.positive u i) ↔ i.val < roots)
    (conditions : FiniteMinimalConditions G) (normalized : ∀ i j s, UnaryRow G i j s → s = false)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) : False := by
  classical
  obtain ⟨first,second,shape,sorted⟩ := grouped_two_target_relabel_exists G roots count order root conditions disjoint noCycle noFixed smaller
  let H := relabelNetwork G first
  let K := relabelNetwork H second
  have hDisjoint : ∀ a b, H.positive a b → ¬ H.negative a b := fun a b => disjoint _ _
  have hNoCycle := relabel_no_negative_cycle G first noCycle
  have hNoFixed : ∀ x, ¬ fixed H x := fun x fixed => noFixed _ (relabel_fixed G first x fixed)
  have hNormalized := relabel_normalized_unary G first normalized
  have kDisjoint : ∀ a b, K.positive a b → ¬ K.negative a b := fun a b => hDisjoint _ _
  have kNoCycle := relabel_no_negative_cycle H second hNoCycle
  have kNoFixed : ∀ x, ¬ fixed K x := fun x fixed => hNoFixed _ (relabel_fixed H second x fixed)
  have kNormalized := relabel_normalized_unary H second hNormalized
  have kConditions := finite_minimal_conditions K kDisjoint kNoCycle kNoFixed smaller
  obtain ⟨template,valid,templateMatches⟩ := sorted_two_target_template_exists K (by omega) shape sorted kDisjoint kNoCycle kNoFixed smaller
  let certificate := certificates template valid
  have satisfies := target_template_assertions_valid K certificate.maxCycle certificate.fuel certificate.faces template
    templateMatches kConditions kNormalized kDisjoint kNoCycle kNoFixed smaller
  exact nary_unsat_refutes _ ((numberFormula_unsat_iff _).mp certificate.unsat) ⟨_,satisfies⟩

/-- Compose the ordinary root partitions with the complete set of fixed
positive templates for the highest admissible root count. -/
theorem mixed_root_partition_template_sound (n : Nat) (nonempty : 0 < n)
    (ordinary : ∀ roots, 2 ≤ roots → roots+2 < n → RootCaseCertificate n roots)
    (templates : ∀ template, template.valid n → TargetTemplateCase n template)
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
    obtain ⟨r,roots,bound,order,root,sorted,lex⟩ := positive_lex_sorted_root_partition_exists normal normalConditions.positiveAcyclic
    let H := relabelNetwork normal r
    have hDisjoint : ∀ a b, H.positive a b → ¬ H.negative a b := fun a b => normalDisjoint _ _
    have hNoCycle := relabel_no_negative_cycle normal r normalNoCycle
    have hNoFixed : ∀ x, ¬ fixed H x := fun x fixed => normalNoFixed _ (relabel_fixed normal r x fixed)
    have hConditions := finite_minimal_conditions H hDisjoint hNoCycle hNoFixed smaller
    have hNormalized := relabel_normalized_unary normal r normalized
    have rootLower := minimum_two_positive_roots H nonempty roots order root hConditions hDisjoint hNoCycle hNoFixed
    have rootUpper := minimum_root_count_strict_upper H roots bound root hConditions hDisjoint hNoCycle hNoFixed smaller
    by_cases highest : roots+2 = n
    · exact False.elim (two_target_template_refutations_sound H roots highest templates order root hConditions hNormalized
        hDisjoint hNoCycle hNoFixed smaller)
    · let certificate := ordinary roots rootLower (by omega)
      have satisfied := root_case_assertions_valid H roots certificate.config hConditions hNormalized hDisjoint
        hNoCycle hNoFixed smaller order root sorted lex
      exact False.elim (certificate.sound ⟨_,satisfied⟩)

#print axioms mixed_root_partition_template_sound

#print axioms two_target_template_refutations_sound

#print axioms sorted_two_target_template_exists

#print axioms grouped_two_target_relabel_exists
#print axioms sorted_target_cuts

end AndNet
