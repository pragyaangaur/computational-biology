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
  unsat : (groupedRootFormula n roots maxCycle fuel faces).Unsat

/-- A root-count case can use the original ordering, the positive-pattern
ordering, or an exhaustive family of fixed two-target templates. -/
inductive HybridRootEvidence (n roots : Nat) where
  | ordinary (certificate : RootCaseCertificate n roots)
  | grouped (certificate : GroupedRootCase n roots)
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
    exact grouped_root_formula_refutes G roots proof.maxCycle proof.fuel proof.faces bound proof.unsat normalized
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
