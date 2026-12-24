module

public import TwoTargetTemplates
public import GroupedRootOrdering

@[expose] public section

namespace AndNet

/-- One checked grouped-root case, with its own solver parameters. -/
structure GroupedRootCase (n roots : Nat) where
  maxCycle : Nat
  fuel : Nat
  faces : Nat
  sound : ¬ ∃ assignment : InputAtom (Fin n) → Bool,
    ∀ e ∈ groupedRootAssertions n roots maxCycle fuel faces, e.evaluate assignment = true

def GroupedRootCase.ofUnsat (maxCycle fuel faces : Nat)
    (unsat : (groupedRootFormula n roots maxCycle fuel faces).Unsat) : GroupedRootCase n roots :=
  ⟨maxCycle,fuel,faces,nary_unsat_refutes _ ((numberFormula_unsat_iff _).mp unsat)⟩

def GroupedRootCase.ofSplit (maxCycle fuel faces : Nat)
    (unsat : ∀ mask, mask < 4 → (groupedRootSplitFormula n roots maxCycle fuel faces mask).Unsat) :
    GroupedRootCase n roots := by
  refine ⟨maxCycle,fuel,faces,?_⟩
  rintro ⟨assignment,satisfied⟩
  obtain ⟨mask,bound,split⟩ := root_split_covers n roots assignment
  apply nary_unsat_refutes _ ((numberFormula_unsat_iff _).mp (unsat mask bound))
  refine ⟨assignment,fun e member => ?_⟩
  rcases List.mem_append.mp member with base | extra
  · exact satisfied e base
  · exact split e extra

/-- One first-target degree can be excluded directly or by four complementary
last-target masks. -/
structure GroupedDegreeCase (n roots maxCycle fuel faces degree : Nat) : Type where
  sound : ¬ ∃ assignment : InputAtom (Fin n) → Bool,
    ∀ e ∈ groupedRootDegreeSplitAssertions n roots maxCycle fuel faces degree, e.evaluate assignment = true

def GroupedDegreeCase.ofUnsat
    (unsat : (groupedRootDegreeSplitFormula n roots maxCycle fuel faces degree).Unsat) :
    GroupedDegreeCase n roots maxCycle fuel faces degree :=
  ⟨nary_unsat_refutes _ ((numberFormula_unsat_iff _).mp unsat)⟩

structure GroupedDegreeMaskCase (n roots maxCycle fuel faces degree mask : Nat) : Type where
  sound : ¬ ∃ assignment : InputAtom (Fin n) → Bool,
    ∀ e ∈ groupedRootDegreeMaskAssertions n roots maxCycle fuel faces degree mask, e.evaluate assignment = true

def GroupedDegreeMaskCase.ofUnsat
    (unsat : (groupedRootDegreeMaskFormula n roots maxCycle fuel faces degree mask).Unsat) :
    GroupedDegreeMaskCase n roots maxCycle fuel faces degree mask :=
  ⟨nary_unsat_refutes _ ((numberFormula_unsat_iff _).mp unsat)⟩

/-- A refutation of a whole root mask applies to every first-target degree
within that mask. -/
def GroupedDegreeMaskCase.ofRootMaskUnsat
    (unsat : (groupedRootSplitFormula n roots maxCycle fuel faces mask).Unsat) :
    GroupedDegreeMaskCase n roots maxCycle fuel faces degree mask := by
  refine ⟨?_⟩
  rintro ⟨assignment,satisfied⟩
  apply nary_unsat_refutes _ ((numberFormula_unsat_iff _).mp unsat)
  refine ⟨assignment,fun e member => ?_⟩
  rcases List.mem_append.mp member with base | extra
  · exact satisfied e (List.mem_append_left _ (List.mem_append_left _ base))
  · exact satisfied e (List.mem_append_right _ extra)

def GroupedDegreeCase.ofMaskCases
    (cases : ∀ mask, mask < 4 → GroupedDegreeMaskCase n roots maxCycle fuel faces degree mask) :
    GroupedDegreeCase n roots maxCycle fuel faces degree := by
  refine ⟨?_⟩
  rintro ⟨assignment,satisfied⟩
  obtain ⟨mask,bound,split⟩ := root_split_covers n roots assignment
  apply (cases mask bound).sound
  refine ⟨assignment,fun e member => ?_⟩
  rcases List.mem_append.mp member with base | extra
  · exact satisfied e base
  · exact split e extra

def GroupedDegreeCase.ofMasks
    (unsat : ∀ mask, mask < 4 → (groupedRootDegreeMaskFormula n roots maxCycle fuel faces degree mask).Unsat) :
    GroupedDegreeCase n roots maxCycle fuel faces degree :=
  GroupedDegreeCase.ofMaskCases (fun mask bound => GroupedDegreeMaskCase.ofUnsat (unsat mask bound))

/-- Under a fixed cutoff, a mask can be checked using the simplified
formula or a previously verified first-target degree mask. -/
structure GroupedCutMaskCase (n roots maxCycle fuel faces cut mask : Nat) : Type where
  sound : ∀ assignment : InputAtom (Fin n) → Bool,
    (∀ a value, groupedCutStructuralKnownValue roots cut a = some value → assignment a = value) →
    (∀ e ∈ groupedRootAssertions n roots maxCycle fuel faces, e.evaluate assignment = true) →
    (∀ e ∈ rootSplitAssertions n roots mask, e.evaluate assignment = true) → False

def GroupedCutMaskCase.ofStructuralUnsat
    (unsat : (groupedRootStructuralCutMaskFormula n roots maxCycle fuel faces cut mask).Unsat) :
    GroupedCutMaskCase n roots maxCycle fuel faces cut mask := by
  refine ⟨?_⟩
  intro assignment known satisfied split
  apply nary_unsat_refutes _ ((numberFormula_unsat_iff _).mp unsat)
  refine ⟨assignment,fun e member => ?_⟩
  rcases List.mem_append.mp member with base | extra
  · exact grouped_structural_cut_assertions_valid assignment known satisfied e base
  · exact split e extra

structure GroupedSecondMaskCase (n roots maxCycle fuel faces cut mask second : Nat) : Type where
  sound : ¬ ∃ assignment : InputAtom (Fin n) → Bool,
    ∀ e ∈ groupedRootSecondMaskAssertions n roots maxCycle fuel faces cut mask second, e.evaluate assignment = true

def GroupedSecondMaskCase.ofUnsat
    (unsat : (groupedRootSecondMaskFormula n roots maxCycle fuel faces cut mask second).Unsat) :
    GroupedSecondMaskCase n roots maxCycle fuel faces cut mask second :=
  ⟨nary_unsat_refutes _ ((numberFormula_unsat_iff _).mp unsat)⟩

def GroupedSecondMaskCase.ofPair
    (unsat : ∀ shared : Bool, (groupedRootSecondPairFormula n roots maxCycle fuel faces cut mask second shared).Unsat) :
    GroupedSecondMaskCase n roots maxCycle fuel faces cut mask second := by
  refine ⟨?_⟩
  rintro ⟨assignment,satisfied⟩
  let shared := (lastRootToSecondTarget n roots).evaluate assignment
  apply nary_unsat_refutes _ ((numberFormula_unsat_iff _).mp (unsat shared))
  refine ⟨assignment,fun e member => ?_⟩
  rcases List.mem_append.mp member with base | extra
  · exact satisfied e base
  · have same := List.mem_singleton.mp extra
    subst e
    exact split_literal_valid _ _ _ rfl

structure GroupedSecondSourceCase (n roots maxCycle fuel faces cut mask source : Nat) : Type where
  sound : ∀ assignment : InputAtom (Fin n) → Bool,
    (∀ a value, secondSourceKnownValue roots source a = some value → assignment a = value) →
    (∀ e ∈ groupedRootSecondMaskAssertions n roots maxCycle fuel faces cut mask 0, e.evaluate assignment = true) → False

def GroupedSecondSourceCase.ofUnsat
    (unsat : (groupedRootSecondSourceFormula n roots maxCycle fuel faces cut mask source).Unsat) :
    GroupedSecondSourceCase n roots maxCycle fuel faces cut mask source := by
  refine ⟨?_⟩
  intro assignment known satisfied
  apply nary_unsat_refutes _ ((numberFormula_unsat_iff _).mp unsat)
  refine ⟨assignment,fun e member => ?_⟩
  rcases List.mem_append.mp member with simplified | literal
  · obtain ⟨original,belongs,rfl⟩ := List.mem_map.mp (List.mem_filter.mp simplified).1
    rw [Expr.simplify_with_eval _ _ known]
    exact satisfied original belongs
  · obtain ⟨i,iMember,rest⟩ := List.mem_flatMap.mp literal
    obtain ⟨j,jMember,rfl⟩ := List.mem_map.mp rest
    have iValue : i.val = roots+1 := of_decide_eq_true (List.mem_filter.mp iMember).2
    have jBefore : j.val < roots+1 := of_decide_eq_true (List.mem_filter.mp jMember).2
    apply split_literal_valid
    exact known (.pos j i) _ (by simp [secondSourceKnownValue,iValue,jBefore])

/-- The binary shared-parent refutation discharges every exact-source case
whose unique second parent gives the corresponding binary value. -/
def GroupedSecondSourceCase.ofPairUnsat (proper : roots+1 < n) (nonempty : 0 < roots)
    (unsat : (groupedRootSecondPairFormula n roots maxCycle fuel faces cut mask 0 (decide (roots-1 = source))).Unsat) :
    GroupedSecondSourceCase n roots maxCycle fuel faces cut mask source := by
  refine ⟨?_⟩
  intro assignment known satisfied
  let p : Fin n := ⟨roots-1,by omega⟩
  let q : Fin n := ⟨roots+1,proper⟩
  have selected : lastRootToSecondTarget n roots = positiveAtom p q := by
    unfold lastRootToSecondTarget
    split
    · rfl
    · rename_i absent
      exact False.elim (absent ⟨nonempty,proper⟩)
  have value : (lastRootToSecondTarget n roots).evaluate assignment = decide (roots-1 = source) := by
    rw [selected]
    change assignment (.pos p q) = decide (roots-1 = source)
    have before : roots-1 < roots+1 := by omega
    exact known (.pos p q) _ (by simp [secondSourceKnownValue,p,q,before])
  apply nary_unsat_refutes _ ((numberFormula_unsat_iff _).mp unsat)
  refine ⟨assignment,fun e member => ?_⟩
  rcases List.mem_append.mp member with base | extra
  · exact satisfied e base
  · have same := List.mem_singleton.mp extra
    subst e
    exact split_literal_valid _ _ _ value

def GroupedSecondMaskCase.ofSourceCases (proper : roots+1 < n)
    (cases : ∀ source, source ≤ roots+1 → GroupedSecondSourceCase n roots maxCycle fuel faces cut mask source) :
    GroupedSecondMaskCase n roots maxCycle fuel faces cut mask 0 := by
  refine ⟨?_⟩
  rintro ⟨assignment,satisfied⟩
  have second : ∀ e ∈ groupedSecondTargetAssertions n roots 0, e.evaluate assignment = true :=
    fun e member => satisfied e (List.mem_append_right _ member)
  obtain ⟨source,bound,known⟩ := second_source_covers n roots proper assignment second
  exact (cases source bound).sound assignment known satisfied

def GroupedSecondMaskCase.ofSources (proper : roots+1 < n)
    (unsat : ∀ source, source ≤ roots+1 → (groupedRootSecondSourceFormula n roots maxCycle fuel faces cut mask source).Unsat) :
    GroupedSecondMaskCase n roots maxCycle fuel faces cut mask 0 :=
  GroupedSecondMaskCase.ofSourceCases proper (fun source bound => GroupedSecondSourceCase.ofUnsat (unsat source bound))

def GroupedCutMaskCase.ofSecondCases
    (cases : ∀ second, second < 4 → GroupedSecondMaskCase n roots maxCycle fuel faces cut mask second) :
    GroupedCutMaskCase n roots maxCycle fuel faces cut mask := by
  refine ⟨?_⟩
  intro assignment known satisfied split
  obtain ⟨second,bound,secondSplit⟩ := grouped_second_target_covers n roots assignment
  apply (cases second bound).sound
  refine ⟨assignment,fun e member => ?_⟩
  rcases List.mem_append.mp member with first | extraSecond
  · rcases List.mem_append.mp first with base | extra
    · exact grouped_structural_cut_assertions_valid assignment known satisfied e base
    · exact split e extra
  · exact secondSplit e extraSecond

def GroupedCutMaskCase.ofSecondMasks
    (unsat : ∀ second, second < 4 → (groupedRootSecondMaskFormula n roots maxCycle fuel faces cut mask second).Unsat) :
    GroupedCutMaskCase n roots maxCycle fuel faces cut mask :=
  GroupedCutMaskCase.ofSecondCases (fun second bound => GroupedSecondMaskCase.ofUnsat (unsat second bound))

def GroupedCutMaskCase.ofDegreeMask (proper : roots < n)
    (certificate : GroupedDegreeMaskCase n roots maxCycle fuel faces (roots-cut) mask) :
    GroupedCutMaskCase n roots maxCycle fuel faces cut mask := by
  refine ⟨?_⟩
  intro assignment known satisfied split
  apply certificate.sound
  refine ⟨assignment,fun e member => ?_⟩
  rcases List.mem_append.mp member with degreeBase | extra
  · rcases List.mem_append.mp degreeBase with base | degree
    · exact satisfied e base
    · exact grouped_cut_degree_covers n roots cut proper assignment
        (fun a value h => known a value (grouped_cut_structural_extends roots cut a value h)) e degree
  · exact split e extra

def GroupedCutCase.ofMaskCases
    (cases : ∀ mask, mask < 4 → GroupedCutMaskCase n roots maxCycle fuel faces cut mask) :
    GroupedCutCase n roots maxCycle fuel faces cut := by
  refine ⟨?_⟩
  intro assignment known satisfied
  obtain ⟨mask,bound,split⟩ := root_split_covers n roots assignment
  exact (cases mask bound).sound assignment known satisfied split

def GroupedCutCase.ofDegree (proper : roots < n)
    (certificate : GroupedDegreeCase n roots maxCycle fuel faces (roots-cut)) :
    GroupedCutCase n roots maxCycle fuel faces cut := by
  refine ⟨?_⟩
  intro assignment known satisfied
  apply certificate.sound
  refine ⟨assignment,fun e member => ?_⟩
  rcases List.mem_append.mp member with base | degree
  · exact satisfied e base
  · exact grouped_cut_degree_covers n roots cut proper assignment
      (fun a value h => known a value (grouped_cut_structural_extends roots cut a value h)) e degree

def GroupedRootCase.ofDegreeCases (maxCycle fuel faces : Nat)
    (cases : ∀ degree, degree ≤ roots → GroupedDegreeCase n roots maxCycle fuel faces degree) :
    GroupedRootCase n roots := by
  refine ⟨maxCycle,fuel,faces,?_⟩
  rintro ⟨assignment,satisfied⟩
  obtain ⟨degree,bound,split⟩ := grouped_degree_covers n roots assignment
  apply (cases degree bound).sound
  refine ⟨assignment,fun e member => ?_⟩
  rcases List.mem_append.mp member with base | extra
  · exact satisfied e base
  · exact split e extra

def GroupedRootCase.ofDegreeSplit (maxCycle fuel faces : Nat)
    (unsat : ∀ degree, degree ≤ roots → (groupedRootDegreeSplitFormula n roots maxCycle fuel faces degree).Unsat) :
    GroupedRootCase n roots :=
  GroupedRootCase.ofDegreeCases maxCycle fuel faces (fun degree bound => GroupedDegreeCase.ofUnsat (unsat degree bound))

/-- A root-count case can use the original ordering, the positive-pattern
ordering, or an exhaustive family of fixed two-target templates. -/
inductive HybridRootEvidence (n roots : Nat) where
  | ordinary (certificate : RootCaseCertificate n roots)
  | grouped (certificate : GroupedRootCase n roots)
  | activation (maxCycle fuel faces : Nat) (unsat : (groupedRootActivationFormula n roots maxCycle fuel faces).Unsat)
  | cut (maxCycle fuel faces : Nat) (cases : ∀ cut, cut ≤ roots → GroupedCutCase n roots maxCycle fuel faces cut)
  | templates (count : roots+2 = n) (certificates : ∀ template, template.valid n → TargetTemplateCase n template)

theorem hybrid_root_case_refutes (G : Network (Fin n)) (roots : Nat) (bound : roots ≤ n)
    (certificate : HybridRootEvidence n roots)
    (conditions : FiniteMinimalConditions G) (normalized : ∀ i j s, UnaryRow G i j s → s = false)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x)
    (order : ∀ j i, G.positive j i → j.val < i.val)
    (root : ∀ i, (∀ u, ¬ G.positive u i) ↔ i.val < roots)
    (sorted : RootDegreeSorted G) (lex : RootLexLeader G) : False := by
  cases certificate with
  | ordinary proof =>
    have satisfied := root_case_assertions_valid G roots proof.config conditions normalized disjoint
      noCycle noFixed smaller order root sorted lex
    exact proof.sound ⟨_,satisfied⟩
  | grouped proof =>
    exact grouped_root_assignment_refutes G roots proof.maxCycle proof.fuel proof.faces bound proof.sound normalized
      disjoint noCycle noFixed smaller order root sorted
  | activation maxCycle fuel faces unsat =>
    exact grouped_root_activation_refutes G roots maxCycle fuel faces bound unsat normalized
      disjoint noCycle noFixed smaller order root sorted
  | cut maxCycle fuel faces cases =>
    have upper := minimum_root_count_strict_upper G roots bound root conditions disjoint noCycle noFixed smaller
    exact grouped_root_cut_cases_refute G roots maxCycle fuel faces (by omega) cases normalized
      disjoint noCycle noFixed smaller order root sorted
  | templates count proofs =>
    exact two_target_template_refutations_sound G roots count proofs order root conditions normalized disjoint
      noCycle noFixed smaller

/-- Compose arbitrary choices of verified encodings independently for every
structurally admissible root count. -/
theorem hybrid_root_partition_sound (n : Nat) (nonempty : 0 < n)
    (certificates : ∀ roots, 2 ≤ roots → roots+1 < n → HybridRootEvidence n roots)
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
    exact False.elim (hybrid_root_case_refutes H roots bound (certificates roots rootLower rootUpper)
      hConditions hNormalized hDisjoint hNoCycle hNoFixed smaller order root sorted lex)

#print axioms hybrid_root_partition_sound

end AndNet
