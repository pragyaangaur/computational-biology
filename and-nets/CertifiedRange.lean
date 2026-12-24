module

public import SharedDecision
public import InternalAnchorDecision
public import MixedRootEncoding
public import TwoTargetTemplates
public import HybridRootEncoding
public import RuetWitness

@[expose] public section

namespace AndNet

/-- In hosted composition a proof is staged on demand and removed as soon as
its checked unsatisfiability proof is available. Ordinary local replay accepts
existing files exactly as before. -/
def checkRangeCertificate (formula : Std.Sat.CNF Nat) (path : System.FilePath) :
    IO (StreamingLRAT.Result formula) := do
  let some run ← IO.getEnv "AND_NET_RANGE_RUN_ID" |
    return ← StreamingLRAT.checkCertificate formula path
  let some helper ← IO.getEnv "AND_NET_RANGE_HELPER" |
    throw (IO.userError "Missing remote certificate helper")
  let staged ← IO.Process.output {cmd := "python3", args := #[helper,"fetch-proof",run,path.toString]}
  if staged.exitCode != 0 then throw (IO.userError staged.stderr)
  try
    StreamingLRAT.checkCertificate formula path
  finally
    let released ← IO.Process.output {cmd := "python3", args := #[helper,"release-proof",path.toString]}
    if released.exitCode != 0 then throw (IO.userError released.stderr)

/-- Evidence that the fixed-point property holds in every dimension through n. -/
structure FixedRange (n : Nat) : Type where
  sound : ∀ m, m ≤ n → ∀ G : Network (Fin m), NoDerivativeNegativeCycle G → ∃ x, fixed G x

/-- Certified exclusions below a concrete counterexample give the exact
minimum dimension, in the derivative formulation of the conjecture. -/
def IsMinimumCounterexampleDimension (n : Nat) : Prop :=
  FixedPointCounterexample n ∧ ∀ m, FixedPointCounterexample m → n ≤ m

theorem exact_minimum_from_range (lower : FixedRange n) (upper : FixedPointCounterexample (n+1)) :
    IsMinimumCounterexampleDimension (n+1) := by
  refine ⟨upper,?_⟩
  intro m ⟨G,noCycle,noFixed⟩
  by_cases enough : n+1 ≤ m
  · exact enough
  · obtain ⟨x,h⟩ := lower.sound m (by omega) G noCycle
    exact False.elim (noFixed x h)

theorem ruet_is_minimum_of_range (lower : FixedRange 11) : IsMinimumCounterexampleDimension 12 :=
  exact_minimum_from_range lower ruet_counterexample

def FixedRange.extend (lower : FixedRange n)
    (next : ∀ G : Network (Fin (n+1)), NoDerivativeNegativeCycle G → ∃ x, fixed G x) :
    FixedRange (n+1) :=
  ⟨fun m bound G noCycle => by
    by_cases old : m ≤ n
    · exact lower.sound m old G noCycle
    · have equal : m = n+1 := by omega
      subst m
      exact next G noCycle⟩

def directRangeStep (lower : FixedRange n) (unsat : (finiteFormula (n+1)).Unsat) : FixedRange (n+1) :=
  lower.extend (fun G noCycle =>
    finite_fixed_of_disjoint (n+1) (fun m less => lower.sound m (by omega))
      (fun H disjoint noCycleH => finite_formula_sound (n+1) unsat H disjoint noCycleH) G noCycle)

def minimumRangeStep (lower : FixedRange n) (maxCycle fuel faces : Nat)
    (unsat : (sharedMinimumFormula (n+1) maxCycle fuel faces).Unsat) : FixedRange (n+1) :=
  lower.extend (shared_minimum_formula_sound (n+1) maxCycle fuel faces unsat
    (fun m less => lower.sound m (by omega)))

def strongRangeStep (lower : FixedRange n) (maxCycle fuel faces : Nat)
    (unsat : (strongFormula (n+1) maxCycle fuel faces).Unsat) : FixedRange (n+1) :=
  lower.extend (strong_formula_sound (n+1) maxCycle fuel faces unsat
    (fun m less => lower.sound m (by omega)))

def expandedRangeStep (lower : FixedRange n) (maxCycle fuel faces : Nat)
    (unsat : (expandedFormula (n+1) maxCycle fuel faces).Unsat) : FixedRange (n+1) :=
  lower.extend (expanded_formula_sound (n+1) maxCycle fuel faces unsat
    (fun m less => lower.sound m (by omega)))

def rankedRangeStep (lower : FixedRange n) (maxCycle fuel faces : Nat)
    (unsat : (rankedFormula (n+1) maxCycle fuel faces).Unsat) : FixedRange (n+1) :=
  lower.extend (ranked_formula_sound (n+1) maxCycle fuel faces unsat
    (fun m less => lower.sound m (by omega)))

def finiteAnchorParameters (n : Nat) : List (AnchorParameters n) :=
  (List.range n).flatMap fun k => (List.range k).filterMap fun d =>
    if h : 2 ≤ k ∧ k < n ∧ 0 < d ∧ d < k then
      some ⟨k,d,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
    else none

theorem finite_anchor_parameters_complete (p : AnchorParameters n) : p ∈ finiteAnchorParameters n := by
  unfold finiteAnchorParameters
  apply List.mem_flatMap.mpr
  refine ⟨p.length,List.mem_range.mpr p.lengthUpper,?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨p.distance,List.mem_range.mpr p.distanceUpper,?_⟩
  have h : 2 ≤ p.length ∧ p.length < n ∧ 0 < p.distance ∧ p.distance < p.length :=
    ⟨p.lengthLower,p.lengthUpper,p.distancePositive,p.distanceUpper⟩
  simp only [h]
  cases p
  rfl

def anchorVariantFormula (ordered compact : Bool) (p : AnchorParameters n) (maxCycle fuel faces : Nat) :=
  if compact then compactAnchoredFormula p maxCycle fuel faces else canonicalAnchoredFormula ordered p maxCycle fuel faces

structure AnchorBatch (ordered compact : Bool) (n maxCycle fuel faces : Nat) (cases : List (AnchorParameters n)) : Type where
  sound : ∀ p ∈ cases, (anchorVariantFormula ordered compact p maxCycle fuel faces).Unsat

def replayAnchorBatch (ordered compact : Bool) (n maxCycle fuel faces : Nat) (directory : System.FilePath) :
    (cases : List (AnchorParameters n)) → IO (Option (AnchorBatch ordered compact n maxCycle fuel faces cases))
  | [] => pure (some ⟨fun p member => False.elim (List.not_mem_nil member)⟩)
  | p :: rest => do
    let path := directory / s!"anchor-{p.length}-{p.distance}.lrat"
    if let .proved actions unsat ← checkRangeCertificate
        (anchorVariantFormula ordered compact p maxCycle fuel faces) path then
      IO.println s!"Anchor {p.length},{p.distance}: {actions} checked actions"
      let some tail ← replayAnchorBatch ordered compact n maxCycle fuel faces directory rest | return none
      return some ⟨fun q member => by
        rcases List.mem_cons.mp member with eq | member
        · subst q
          exact unsat
        · exact tail.sound q member⟩
    return none

def rankedAnchorRangeStep (lower : FixedRange n) (ordered compact : Bool) (maxCycle fuel faces : Nat)
    (internalUnsat : (rankedInternalAnchorFormula (n+1) maxCycle fuel faces).Unsat)
    (batch : AnchorBatch ordered compact (n+1) maxCycle fuel faces (finiteAnchorParameters (n+1))) : FixedRange (n+1) :=
  lower.extend (anchored_variant_formula_sound ordered compact (n+1) maxCycle fuel faces
    (fun p => batch.sound p (finite_anchor_parameters_complete p))
    (fun m less => lower.sound m (by omega))
    (ranked_internal_anchor_formula_sound (n+1) maxCycle fuel faces internalUnsat
      (fun m less => lower.sound m (by omega))))

def rootParameters (n : Nat) : List Nat :=
  (List.range n).filter (fun roots => 2 ≤ roots)

def strictRootParameters (n : Nat) : List Nat :=
  (List.range (n-1)).filter (fun roots => 2 ≤ roots)

inductive RootVariant where
  | basic
  | strong
  | ordered
  | degree

def rootVariantFormula (variant : RootVariant) (n roots maxCycle fuel faces : Nat) : Std.Sat.CNF Nat :=
  match variant with
  | .basic => rootFormula n roots maxCycle fuel faces
  | .strong => strongRootFormula n roots maxCycle fuel faces
  | .ordered => orderedRootFormula n roots maxCycle fuel faces
  | .degree => degreeRootFormula n roots maxCycle fuel faces

structure RootBatch (variant : RootVariant) (n maxCycle fuel faces : Nat) (cases : List Nat) : Type where
  sound : ∀ roots ∈ cases, (rootVariantFormula variant n roots maxCycle fuel faces).Unsat

def replayRootBatch (variant : RootVariant) (n maxCycle fuel faces : Nat) (directory : System.FilePath) :
    (cases : List Nat) → IO (Option (RootBatch variant n maxCycle fuel faces cases))
  | [] => pure (some ⟨fun roots member => False.elim (List.not_mem_nil member)⟩)
  | roots :: rest => do
    let path := directory / s!"root-{roots}.lrat"
    if let .proved actions unsat ← checkRangeCertificate
        (rootVariantFormula variant n roots maxCycle fuel faces) path then
      IO.println s!"Positive roots {roots}: {actions} checked actions"
      let some tail ← replayRootBatch variant n maxCycle fuel faces directory rest | return none
      return some ⟨fun q member => by
        rcases List.mem_cons.mp member with eq | member
        · subst q
          exact unsat
        · exact tail.sound q member⟩
    return none

def rootRangeStep (lower : FixedRange n) (variant : RootVariant) (maxCycle fuel faces : Nat)
    (batch : RootBatch variant (n+1) maxCycle fuel faces (rootParameters (n+1))) : FixedRange (n+1) :=
  lower.extend (fun G noCycle => by
    have allCases : ∀ roots, 2 ≤ roots → roots < n+1 →
        (rootVariantFormula variant (n+1) roots maxCycle fuel faces).Unsat := by
      intro roots low high
      apply batch.sound
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true low⟩
    cases variant
    · exact root_partition_formula_sound_nonempty (n+1) maxCycle fuel faces (by omega)
        allCases (fun m less => lower.sound m (by omega)) G noCycle
    · exact strong_root_partition_formula_sound (n+1) maxCycle fuel faces (by omega)
        allCases (fun m less => lower.sound m (by omega)) G noCycle
    · exact ordered_root_partition_formula_sound (n+1) maxCycle fuel faces (by omega)
        allCases (fun m less => lower.sound m (by omega)) G noCycle
    · exact degree_root_partition_formula_sound (n+1) maxCycle fuel faces (by omega)
        allCases (fun m less => lower.sound m (by omega)) G noCycle)

structure MixedRootBatch (n : Nat) (cases : List Nat) : Type where
  sound : ∀ roots ∈ cases, RootCaseCertificate n roots

def replayRootCase (n roots : Nat) (parts : List String) : IO (Option (RootCaseCertificate n roots)) := do
  if let ["split-two-target-root-one-mask",maxCycle,fuel,faces,path] := parts then
    if count : roots+2 = n then
      let k ← parseNat maxCycle
      let depth ← parseNat fuel
      let faceDepth ← parseNat faces
      let config : RootCaseConfig n := ⟨.source,k,depth,faceDepth⟩
      let .proved actions unsat ← checkRangeCertificate (splitRootCaseFormula n roots config 1) path | return none
      IO.println s!"Positive roots {roots} (split-two-target-root-one-mask): {actions} checked actions in the only necessary case"
      return some (RootCaseCertificate.ofTwoTargetOneMask count k depth faceDepth unsat)
    else return none
  if let ["split-two-target-source-root",maxCycle,fuel,faces,p0,p1] := parts then
    if count : roots+2 = n then
      let k ← parseNat maxCycle
      let depth ← parseNat fuel
      let faceDepth ← parseNat faces
      let config : RootCaseConfig n := ⟨.source,k,depth,faceDepth⟩
      let .proved a0 h0 ← checkRangeCertificate (splitRootCaseFormula n roots config 0) p0 | return none
      let .proved a1 h1 ← checkRangeCertificate (splitRootCaseFormula n roots config 1) p1 | return none
      IO.println s!"Positive roots {roots} (split-two-target-source-root): {a0}, {a1} checked actions across two necessary cases"
      return some (RootCaseCertificate.ofTwoTargetSplit count k depth faceDepth (fun mask bound => by
        by_cases zero : mask = 0
        · subst mask
          exact h0
        · have one : mask = 1 := by omega
          subst mask
          exact h1))
    else return none
  if let [mode,maxCycle,fuel,faces,p0,p1,p2,p3] := parts then
    let variant : Option (RootCaseVariant n) :=
      if mode == "split-source-root" then some .source
      else if mode == "split-state-root" then some .stateRanks
      else if mode == "split-source-three-root" then some .sourceThree
      else if mode == "split-missing-root" then some .missing else none
    let some variant := variant | return none
    let config : RootCaseConfig n := ⟨variant, ← parseNat maxCycle, ← parseNat fuel, ← parseNat faces⟩
    let .proved a0 h0 ← checkRangeCertificate (splitRootCaseFormula n roots config 0) p0 | return none
    let .proved a1 h1 ← checkRangeCertificate (splitRootCaseFormula n roots config 1) p1 | return none
    let .proved a2 h2 ← checkRangeCertificate (splitRootCaseFormula n roots config 2) p2 | return none
    let .proved a3 h3 ← checkRangeCertificate (splitRootCaseFormula n roots config 3) p3 | return none
    IO.println s!"Positive roots {roots} ({mode}): {a0}, {a1}, {a2}, {a3} checked actions across four cases"
    return some (RootCaseCertificate.ofSplit config (fun mask bound => by
      by_cases zero : mask = 0
      · subst mask
        exact h0
      · by_cases one : mask = 1
        · subst mask
          exact h1
        · by_cases two : mask = 2
          · subst mask
            exact h2
          · have three : mask = 3 := by omega
            subst mask
            exact h3))
  let (mode,maxCycle,fuel,faces,path,variant) ←
    match parts with
    | [mode,maxCycle,fuel,faces,path] =>
      let variant : Option (RootCaseVariant n) :=
        match mode with
        | "root" => some .basic
        | "strong-root" => some .strong
        | "ordered-root" => some .ordered
        | "degree-root" => some .degree
        | "pair-root" => some .pair
        | "lex-root" => some .lex
        | "compact-root" => some .compact
        | "counter-root" => some .counter
        | "exact-root" => some .exactReach
        | "face-root" => some .rootFaces
        | "singleton-root" => some .singletonFaces
        | "source-root" => some .source
        | "state-root" => some .stateRanks
        | "activation-root" => some .activationRanks
        | "union-root" => some .unionRanks
        | "sink-root" => some .sink
        | "sink-union-root" => some .sinkUnion
        | "source-three-root" => some .sourceThree
        | "source-three-union-root" => some .sourceThreeUnion
        | "parity-root" => some .parityClosure
        | "missing-root" => some .missing
        | "missing-parity-root" => some .missingParity
        | "cooccurring-root" => some .cooccurring
        | "blocker-root" => some .blockers
        | "flat-missing-root" => some .flatMissing
        | "flat-blocker-root" => some .flatBlockers
        | "nary-missing-root" => some .naryMissing
        | "nary-blocker-root" => some .naryBlockers
        | "nary-reachable-blocker-root" => some .naryReachableBlockers
        | _ => none
      pure (mode,maxCycle,fuel,faces,path,variant)
    | [mode,maxCycle,fuel,faces,refinementPath,path] => do
      let variant : Option (RootCaseVariant n) ←
        if mode == "refined-strong-root" then
          pure (some (.refinedStrong (← readCycleRefinement n refinementPath)))
        else if mode == "refined-ordered-root" then
          pure (some (.refinedOrdered (← readCycleRefinement n refinementPath)))
        else if mode == "refined-compact-root" then
          pure (some (.refinedCompact (← readCycleRefinement n refinementPath)))
        else if mode == "refined-sink-root" then
          pure (some (.refinedSink (← readCycleRefinement n refinementPath)))
        else if mode == "refined-source-three-root" then
          pure (some (.refinedSourceThree (← readCycleRefinement n refinementPath)))
        else if mode == "refined-sink-union-root" then
          pure (some (.refinedSinkUnion (← readCycleRefinement n refinementPath)))
        else if mode == "refined-parity-closure-root" then
          pure (some (.refinedParity (← readCycleRefinement n refinementPath)))
        else if mode == "refined-missing-sources-root" then
          pure (some (.refinedMissing (← readCycleRefinement n refinementPath)))
        else if mode == "refined-missing-parity-root" then
          pure (some (.refinedMissingParity (← readCycleRefinement n refinementPath)))
        else if mode == "refined-cooccurring-sources-root" then
          pure (some (.refinedCooccurring (← readCycleRefinement n refinementPath)))
        else if mode == "refined-nary-missing-sources-root" then
          pure (some (.refinedNaryMissing (← readCycleRefinement n refinementPath)))
        else if mode == "refined-nary-omitted-blockers-root" then
          pure (some (.refinedNaryBlockers (← readCycleRefinement n refinementPath)))
        else pure none
      pure (mode,maxCycle,fuel,faces,path,variant)
    | _ => pure ("","","","","",none)
  let some variant := variant | return none
  let config : RootCaseConfig n := ⟨variant, ← parseNat maxCycle, ← parseNat fuel, ← parseNat faces⟩
  if let .proved actions unsat ← checkRangeCertificate (rootCaseFormula n roots config) path then
    IO.println s!"Positive roots {roots} ({mode}): {actions} checked actions"
    return some (RootCaseCertificate.ofUnsat config unsat)
  return none

def replayMixedRootBatch (n : Nat) (directory : System.FilePath) :
    (cases : List Nat) → IO (Option (MixedRootBatch n cases))
  | [] => pure (some ⟨fun roots member => False.elim (List.not_mem_nil member)⟩)
  | roots :: rest => do
    let description ← IO.FS.readFile (directory / s!"root-{roots}.txt")
    let parts := description.trimAscii.toString.splitOn "|"
    let some certificate ← replayRootCase n roots parts | return none
    let some tail ← replayMixedRootBatch n directory rest | return none
    return some ⟨fun q member =>
      if eq : q = roots then eq.symm ▸ certificate
      else tail.sound q ((List.mem_cons.mp member).resolve_left eq)⟩

def mixedRootRangeStep (lower : FixedRange n)
    (batch : MixedRootBatch (n+1) (rootParameters (n+1))) : FixedRange (n+1) :=
  lower.extend (mixed_root_partition_sound (n+1) (by omega)
    (fun roots low high => batch.sound roots
      (List.mem_filter.mpr ⟨List.mem_range.mpr high, decide_eq_true low⟩))
    (fun m less => lower.sound m (by omega)))

def mixedRootStrictRangeStep (lower : FixedRange n)
    (batch : MixedRootBatch (n+1) (strictRootParameters (n+1))) : FixedRange (n+1) :=
  lower.extend (mixed_root_partition_strict_sound (n+1) (by omega)
    (fun roots low high => batch.sound roots
      (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true low⟩))
    (fun m less => lower.sound m (by omega)))

structure TargetTemplateBatch (n : Nat) (cases : List TargetTemplate) : Type where
  sound : ∀ template ∈ cases, TargetTemplateCase n template

def replayTargetTemplateBatch (n : Nat) (directory : System.FilePath) :
    (cases : List TargetTemplate) → IO (Option (TargetTemplateBatch n cases))
  | [] => pure (some ⟨fun template member => False.elim (List.not_mem_nil member)⟩)
  | template :: rest => do
    let description ← IO.FS.readFile (directory / s!"template-{template.first}-{template.second}-{template.third}.txt")
    let parts := description.trimAscii.toString.splitOn "|"
    let ["target-template",maxCycle,fuel,faces,path] := parts | return none
    let k ← parseNat maxCycle
    let depth ← parseNat fuel
    let faceDepth ← parseNat faces
    let .proved actions unsat ← checkRangeCertificate (targetTemplateFormula n k depth faceDepth template) path
      | return none
    IO.println s!"Two-target template {template.first},{template.second},{template.third}: {actions} checked actions"
    let some tail ← replayTargetTemplateBatch n directory rest | return none
    let certificate : TargetTemplateCase n template := ⟨k,depth,faceDepth,unsat⟩
    return some ⟨fun t member =>
      if eq : t = template then eq.symm ▸ certificate
      else tail.sound t ((List.mem_cons.mp member).resolve_left eq)⟩

def templateOrdinaryRootParameters (n : Nat) : List Nat :=
  (List.range (n-2)).filter fun roots => decide (2 ≤ roots)

def mixedRootTemplateRangeStep (lower : FixedRange n)
    (ordinary : MixedRootBatch (n+1) (templateOrdinaryRootParameters (n+1)))
    (templates : TargetTemplateBatch (n+1) (targetTemplates (n+1))) : FixedRange (n+1) :=
  lower.extend (mixed_root_partition_template_sound (n+1) (by omega)
    (fun roots low high => ordinary.sound roots
      (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true low⟩))
    (fun template valid => templates.sound template ((target_template_mem _ _).mpr valid))
    (fun m less => lower.sound m (by omega)))

structure HybridRootBatch (n : Nat) (cases : List Nat) : Type where
  sound : ∀ roots ∈ cases, HybridRootEvidence n roots

structure GroupedDegreeBatch (n roots maxCycle fuel faces : Nat) (degrees : List Nat) : Type where
  sound : ∀ degree ∈ degrees, GroupedDegreeCase n roots maxCycle fuel faces degree

def replayGroupedDegreeMaskCase (n roots maxCycle fuel faces degree mask : Nat) (description : String) :
    IO (Option (GroupedDegreeMaskCase n roots maxCycle fuel faces degree mask)) := do
  if description.startsWith "root:" then
    let .proved actions unsat ← checkRangeCertificate (groupedRootSplitFormula n roots maxCycle fuel faces mask) (description.drop 5).toString | return none
    IO.println s!"Positive roots {roots}, degree {degree}, reused root mask {mask}: {actions} checked actions"
    return some (GroupedDegreeMaskCase.ofRootMaskUnsat unsat)
  let .proved actions unsat ← checkRangeCertificate (groupedRootDegreeMaskFormula n roots maxCycle fuel faces degree mask) description | return none
  IO.println s!"Positive roots {roots}, degree {degree}, mask {mask}: {actions} checked actions"
  return some (GroupedDegreeMaskCase.ofUnsat unsat)

def replayGroupedDegreeCase (n roots maxCycle fuel faces degree : Nat) (description : String) :
    IO (Option (GroupedDegreeCase n roots maxCycle fuel faces degree)) := do
  match description.splitOn "," with
  | [path] =>
    let .proved actions unsat ← checkRangeCertificate (groupedRootDegreeSplitFormula n roots maxCycle fuel faces degree) path
      | return none
    IO.println s!"Positive roots {roots}, first target degree {degree}: {actions} checked actions"
    return some (GroupedDegreeCase.ofUnsat unsat)
  | [p0,p1,p2,p3] =>
    let some h0 ← replayGroupedDegreeMaskCase n roots maxCycle fuel faces degree 0 p0 | return none
    let some h1 ← replayGroupedDegreeMaskCase n roots maxCycle fuel faces degree 1 p1 | return none
    let some h2 ← replayGroupedDegreeMaskCase n roots maxCycle fuel faces degree 2 p2 | return none
    let some h3 ← replayGroupedDegreeMaskCase n roots maxCycle fuel faces degree 3 p3 | return none
    return some (GroupedDegreeCase.ofMaskCases (fun mask bound =>
      if eq : mask = 0 then eq.symm ▸ h0
      else if eq : mask = 1 then eq.symm ▸ h1
      else if eq : mask = 2 then eq.symm ▸ h2
      else (show mask = 3 from by omega).symm ▸ h3))
  | _ => return none

def replayGroupedDegreeBatch (n roots maxCycle fuel faces : Nat) :
    (degrees : List Nat) → List String → IO (Option (GroupedDegreeBatch n roots maxCycle fuel faces degrees))
  | [], [] => pure (some ⟨fun degree member => False.elim (List.not_mem_nil member)⟩)
  | degree :: rest, path :: paths => do
    let some certificate ← replayGroupedDegreeCase n roots maxCycle fuel faces degree path | return none
    let some tail ← replayGroupedDegreeBatch n roots maxCycle fuel faces rest paths | return none
    return some ⟨fun d member =>
      if eq : d = degree then eq.symm ▸ certificate
      else tail.sound d ((List.mem_cons.mp member).resolve_left eq)⟩
  | _, _ => pure none

structure GroupedCutBatch (n roots maxCycle fuel faces : Nat) (cuts : List Nat) : Type where
  sound : ∀ cut ∈ cuts, GroupedCutCase n roots maxCycle fuel faces cut

structure SecondSourceBatch (n roots maxCycle fuel faces cut mask : Nat) (sources : List Nat) : Type where
  sound : ∀ source ∈ sources, GroupedSecondSourceCase n roots maxCycle fuel faces cut mask source

def replaySecondSourceCase (n roots maxCycle fuel faces cut mask source : Nat) (description : String) :
    IO (Option (GroupedSecondSourceCase n roots maxCycle fuel faces cut mask source)) := do
  if description.startsWith "pair:" then
    if proper : roots+1 < n then
      if nonempty : 0 < roots then
        let .proved actions unsat ← checkRangeCertificate (groupedRootSecondPairFormula n roots maxCycle fuel faces cut mask 0 (decide (roots-1 = source))) (description.drop 5).toString | return none
        IO.println s!"Positive roots {roots}, cut {cut}, mask {mask}, second target source {source}: {actions} checked reused parent-pair actions"
        return some (GroupedSecondSourceCase.ofPairUnsat proper nonempty unsat)
      else return none
    else return none
  let .proved actions unsat ← checkRangeCertificate (groupedRootSecondSourceFormula n roots maxCycle fuel faces cut mask source) description | return none
  IO.println s!"Positive roots {roots}, cut {cut}, mask {mask}, second target source {source}: {actions} checked actions"
  return some (GroupedSecondSourceCase.ofUnsat unsat)

def replaySecondSourceBatch (n roots maxCycle fuel faces cut mask : Nat) :
    (sources : List Nat) → List String → IO (Option (SecondSourceBatch n roots maxCycle fuel faces cut mask sources))
  | [], [] => pure (some ⟨fun source member => False.elim (List.not_mem_nil member)⟩)
  | source :: rest, description :: paths => do
    let some certificate ← replaySecondSourceCase n roots maxCycle fuel faces cut mask source description | return none
    let some tail ← replaySecondSourceBatch n roots maxCycle fuel faces cut mask rest paths | return none
    return some ⟨fun s member =>
      if eq : s = source then eq.symm ▸ certificate
      else tail.sound s ((List.mem_cons.mp member).resolve_left eq)⟩
  | _, _ => pure none

def replayGroupedSecondMaskCase (n roots maxCycle fuel faces cut mask second : Nat) (description : String) :
    IO (Option (GroupedSecondMaskCase n roots maxCycle fuel faces cut mask second)) := do
  if description.startsWith "parents:" then
    if h : second = 0 then
      if proper : roots+1 < n then
        let paths := (description.drop 8).toString.splitOn "+"
        let some batch ← replaySecondSourceBatch n roots maxCycle fuel faces cut mask (List.range (roots+2)) paths | return none
        return some (h.symm ▸ GroupedSecondMaskCase.ofSourceCases proper (fun source bound => batch.sound source (List.mem_range.mpr (by omega))))
      else return none
    else return none
  if description.startsWith "pair:" then
    let [p0,p1] := (description.drop 5).toString.splitOn "+" | return none
    let .proved a0 h0 ← checkRangeCertificate (groupedRootSecondPairFormula n roots maxCycle fuel faces cut mask second false) p0 | return none
    let .proved a1 h1 ← checkRangeCertificate (groupedRootSecondPairFormula n roots maxCycle fuel faces cut mask second true) p1 | return none
    IO.println s!"Positive roots {roots}, cut {cut}, mask {mask}, second {second}: {a0}, {a1} checked parent-pair actions"
    return some (GroupedSecondMaskCase.ofPair (fun shared => by
      cases shared
      · exact h0
      · exact h1))
  let .proved actions unsat ← checkRangeCertificate (groupedRootSecondMaskFormula n roots maxCycle fuel faces cut mask second) description | return none
  IO.println s!"Positive roots {roots}, cut {cut}, mask {mask}, second {second}: {actions} checked actions"
  return some (GroupedSecondMaskCase.ofUnsat unsat)

def replayGroupedCutMaskCase (n roots maxCycle fuel faces cut mask : Nat) (description : String) :
    IO (Option (GroupedCutMaskCase n roots maxCycle fuel faces cut mask)) := do
  if description.startsWith "second:" then
    let [p0,p1,p2,p3] := (description.drop 7).toString.splitOn ";" | return none
    let some h0 ← replayGroupedSecondMaskCase n roots maxCycle fuel faces cut mask 0 p0 | return none
    let some h1 ← replayGroupedSecondMaskCase n roots maxCycle fuel faces cut mask 1 p1 | return none
    let some h2 ← replayGroupedSecondMaskCase n roots maxCycle fuel faces cut mask 2 p2 | return none
    let some h3 ← replayGroupedSecondMaskCase n roots maxCycle fuel faces cut mask 3 p3 | return none
    return some (GroupedCutMaskCase.ofSecondCases (fun second bound =>
      if eq : second = 0 then eq.symm ▸ h0
      else if eq : second = 1 then eq.symm ▸ h1
      else if eq : second = 2 then eq.symm ▸ h2
      else (show second = 3 from by omega).symm ▸ h3))
  if description.startsWith "structural:" then
    let .proved actions unsat ← checkRangeCertificate (groupedRootStructuralCutMaskFormula n roots maxCycle fuel faces cut mask) (description.drop 11).toString | return none
    IO.println s!"Positive roots {roots}, structural first-target cut {cut}, mask {mask}: {actions} checked actions"
    return some (GroupedCutMaskCase.ofStructuralUnsat unsat)
  if proper : roots < n then
    let some certificate ← replayGroupedDegreeMaskCase n roots maxCycle fuel faces (roots-cut) mask description | return none
    return some (GroupedCutMaskCase.ofDegreeMask proper certificate)
  else return none

def replayGroupedCutCase (n roots maxCycle fuel faces cut : Nat) (description : String) :
    IO (Option (GroupedCutCase n roots maxCycle fuel faces cut)) := do
  if description.startsWith "masks:" then
    let [p0,p1,p2,p3] := (description.drop 6).toString.splitOn "," | return none
    let some h0 ← replayGroupedCutMaskCase n roots maxCycle fuel faces cut 0 p0 | return none
    let some h1 ← replayGroupedCutMaskCase n roots maxCycle fuel faces cut 1 p1 | return none
    let some h2 ← replayGroupedCutMaskCase n roots maxCycle fuel faces cut 2 p2 | return none
    let some h3 ← replayGroupedCutMaskCase n roots maxCycle fuel faces cut 3 p3 | return none
    return some (GroupedCutCase.ofMaskCases (fun mask bound =>
      if eq : mask = 0 then eq.symm ▸ h0
      else if eq : mask = 1 then eq.symm ▸ h1
      else if eq : mask = 2 then eq.symm ▸ h2
      else (show mask = 3 from by omega).symm ▸ h3))
  if description.startsWith "degree:" then
    if proper : roots < n then
      let some certificate ← replayGroupedDegreeCase n roots maxCycle fuel faces (roots-cut) (description.drop 7).toString | return none
      return some (GroupedCutCase.ofDegree proper certificate)
    else return none
  if description.startsWith "structural:" then
    let .proved actions unsat ← checkRangeCertificate (groupedRootStructuralCutFormula n roots maxCycle fuel faces cut) (description.drop 11).toString | return none
    IO.println s!"Positive roots {roots}, structural first-target cut {cut}: {actions} checked actions"
    return some (GroupedCutCase.ofStructuralUnsat unsat)
  let .proved actions unsat ← checkRangeCertificate (groupedRootCutFormula n roots maxCycle fuel faces cut) description | return none
  IO.println s!"Positive roots {roots}, first-target cut {cut}: {actions} checked actions"
  return some (GroupedCutCase.ofUnsat unsat)

def replayGroupedCutBatch (n roots maxCycle fuel faces : Nat) :
    (cuts : List Nat) → List String → IO (Option (GroupedCutBatch n roots maxCycle fuel faces cuts))
  | [], [] => pure (some ⟨fun cut member => False.elim (List.not_mem_nil member)⟩)
  | cut :: rest, description :: paths => do
    let some certificate ← replayGroupedCutCase n roots maxCycle fuel faces cut description | return none
    let some tail ← replayGroupedCutBatch n roots maxCycle fuel faces rest paths | return none
    return some ⟨fun c member =>
      if eq : c = cut then eq.symm ▸ certificate
      else tail.sound c ((List.mem_cons.mp member).resolve_left eq)⟩
  | _, _ => pure none

def replayHybridRootCase (n roots : Nat) (parts : List String) : IO (Option (HybridRootEvidence n roots)) := do
  if let ["grouped-activation-root",maxCycle,fuel,faces,path] := parts then
    let k ← parseNat maxCycle
    let depth ← parseNat fuel
    let faceDepth ← parseNat faces
    let .proved actions unsat ← checkRangeCertificate (groupedRootActivationFormula n roots k depth faceDepth) path
      | return none
    IO.println s!"Positive roots {roots} (grouped activation): {actions} checked actions"
    return some (.activation k depth faceDepth unsat)
  if let ["grouped-root",maxCycle,fuel,faces,path] := parts then
    let k ← parseNat maxCycle
    let depth ← parseNat fuel
    let faceDepth ← parseNat faces
    let .proved actions unsat ← checkRangeCertificate (groupedRootFormula n roots k depth faceDepth) path
      | return none
    IO.println s!"Positive roots {roots} (grouped-root): {actions} checked actions"
    return some (.grouped (GroupedRootCase.ofUnsat k depth faceDepth unsat))
  if let ["split-grouped-root",maxCycle,fuel,faces,p0,p1,p2,p3] := parts then
    let k ← parseNat maxCycle
    let depth ← parseNat fuel
    let faceDepth ← parseNat faces
    let .proved a0 h0 ← checkRangeCertificate (groupedRootSplitFormula n roots k depth faceDepth 0) p0 | return none
    let .proved a1 h1 ← checkRangeCertificate (groupedRootSplitFormula n roots k depth faceDepth 1) p1 | return none
    let .proved a2 h2 ← checkRangeCertificate (groupedRootSplitFormula n roots k depth faceDepth 2) p2 | return none
    let .proved a3 h3 ← checkRangeCertificate (groupedRootSplitFormula n roots k depth faceDepth 3) p3 | return none
    IO.println s!"Positive roots {roots} (split-grouped-root): {a0}, {a1}, {a2}, {a3} checked actions"
    return some (.grouped (GroupedRootCase.ofSplit k depth faceDepth (fun mask bound => by
      have masks : mask = 0 ∨ mask = 1 ∨ mask = 2 ∨ mask = 3 := by omega
      rcases masks with rfl | rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
      · exact h3)))
  if let "split-cut-grouped-root" :: maxCycle :: fuel :: faces :: paths := parts then
    let k ← parseNat maxCycle
    let depth ← parseNat fuel
    let faceDepth ← parseNat faces
    let some batch ← replayGroupedCutBatch n roots k depth faceDepth (List.range (roots+1)) paths | return none
    return some (.cut k depth faceDepth (fun cut bound => batch.sound cut (List.mem_range.mpr (by omega))))
  if let "split-degree-grouped-root" :: maxCycle :: fuel :: faces :: paths := parts then
    let k ← parseNat maxCycle
    let depth ← parseNat fuel
    let faceDepth ← parseNat faces
    let some batch ← replayGroupedDegreeBatch n roots k depth faceDepth (List.range (roots+1)) paths | return none
    return some (.grouped (GroupedRootCase.ofDegreeCases k depth faceDepth (fun degree bound =>
      batch.sound degree (List.mem_range.mpr (by omega)))))
  let some certificate ← replayRootCase n roots parts | return none
  return some (.ordinary certificate)

def replayHybridRootBatch (n : Nat) (directory : System.FilePath) :
    (cases : List Nat) → IO (Option (HybridRootBatch n cases))
  | [] => pure (some ⟨fun roots member => False.elim (List.not_mem_nil member)⟩)
  | roots :: rest => do
    let description ← IO.FS.readFile (directory / s!"root-{roots}.txt")
    let some certificate ← replayHybridRootCase n roots (description.trimAscii.toString.splitOn "|") | return none
    let some tail ← replayHybridRootBatch n directory rest | return none
    return some ⟨fun q member =>
      if eq : q = roots then eq.symm ▸ certificate
      else tail.sound q ((List.mem_cons.mp member).resolve_left eq)⟩

def hybridRootRangeStep (lower : FixedRange n)
    (batch : HybridRootBatch (n+1) (strictRootParameters (n+1))) : FixedRange (n+1) :=
  lower.extend (hybrid_root_partition_sound (n+1) (by omega)
    (fun roots low high => batch.sound roots
      (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true low⟩))
    (fun m less => lower.sound m (by omega)))

def hybridRootTemplateRangeStep (lower : FixedRange n)
    (ordinary : HybridRootBatch (n+1) (templateOrdinaryRootParameters (n+1)))
    (templates : TargetTemplateBatch (n+1) (targetTemplates (n+1))) : FixedRange (n+1) :=
  lower.extend (hybrid_root_partition_sound (n+1) (by omega)
    (fun roots low high =>
      if highest : roots+2 = n+1 then .templates highest (fun template valid =>
        templates.sound template ((target_template_mem _ _).mpr valid))
      else ordinary.sound roots (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true low⟩))
    (fun m less => lower.sound m (by omega)))

/-- Replay and compose the actual certificate proofs in dimensional order.
The successful result contains a proof of the full mathematical statement. -/
def replayRange (cases : Array (List String)) : (n : Nat) → IO (Option (FixedRange n))
  | 0 => do
    if let ["direct", path] := cases[0]! then
      if let .proved actions unsat ← checkRangeCertificate (finiteFormula 0) path then
        IO.println s!"Dimension 0: {actions} checked actions"
        return some ⟨fun m bound G noCycle => by
          have equal : m = 0 := by omega
          subst m
          exact finite_fixed_of_disjoint 0 (fun m less => False.elim (Nat.not_lt_zero m less))
            (fun H disjoint hNoCycle => finite_formula_sound 0 unsat H disjoint hNoCycle) G noCycle⟩
    return none
  | n+1 => do
    let some lower ← replayRange cases n | return none
    match cases[n+1]! with
    | ["mixed-root-hybrid", path] =>
      let some batch ← replayHybridRootBatch (n+1) path (strictRootParameters (n+1)) | return none
      return some (hybridRootRangeStep lower batch)
    | ["mixed-root-hybrid-templates", path] =>
      let some ordinary ← replayHybridRootBatch (n+1) path (templateOrdinaryRootParameters (n+1)) | return none
      let some templates ← replayTargetTemplateBatch (n+1) path (targetTemplates (n+1)) | return none
      return some (hybridRootTemplateRangeStep lower ordinary templates)
    | ["mixed-root-templates", path] =>
      let some ordinary ← replayMixedRootBatch (n+1) path (templateOrdinaryRootParameters (n+1)) | return none
      let some templates ← replayTargetTemplateBatch (n+1) path (targetTemplates (n+1)) | return none
      return some (mixedRootTemplateRangeStep lower ordinary templates)
    | ["mixed-root-strict", path] =>
      let some batch ← replayMixedRootBatch (n+1) path (strictRootParameters (n+1)) | return none
      return some (mixedRootStrictRangeStep lower batch)
    | ["mixed-root", path] =>
      let some batch ← replayMixedRootBatch (n+1) path (rootParameters (n+1)) | return none
      return some (mixedRootRangeStep lower batch)
    | ["direct", path] =>
      if let .proved actions unsat ← checkRangeCertificate (finiteFormula (n+1)) path then
        IO.println s!"Dimension {n+1}: {actions} checked actions"
        return some (directRangeStep lower unsat)
      return none
    | [mode, maxCycle, fuel, faces, path] =>
      let k ← parseNat maxCycle
      let depth ← parseNat fuel
      let faceDepth ← parseNat faces
      if mode == "minimum" then
        if let .proved actions unsat ← checkRangeCertificate
            (sharedMinimumFormula (n+1) k depth faceDepth) path then
          IO.println s!"Dimension {n+1}: {actions} checked actions"
          return some (minimumRangeStep lower k depth faceDepth unsat)
      else if mode == "strong" then
        if let .proved actions unsat ← checkRangeCertificate
            (strongFormula (n+1) k depth faceDepth) path then
          IO.println s!"Dimension {n+1}: {actions} checked actions"
          return some (strongRangeStep lower k depth faceDepth unsat)
      else if mode == "expanded" then
        if let .proved actions unsat ← checkRangeCertificate
            (expandedFormula (n+1) k depth faceDepth) path then
          IO.println s!"Dimension {n+1}: {actions} checked actions"
          return some (expandedRangeStep lower k depth faceDepth unsat)
      else if mode == "ranked" then
        if let .proved actions unsat ← checkRangeCertificate
            (rankedFormula (n+1) k depth faceDepth) path then
          IO.println s!"Dimension {n+1}: {actions} checked actions"
          return some (rankedRangeStep lower k depth faceDepth unsat)
      else if mode == "root" || mode == "strong-root" || mode == "ordered-root" || mode == "degree-root" then
        let variant : RootVariant := if mode == "root" then .basic else if mode == "strong-root" then .strong else if mode == "ordered-root" then .ordered else .degree
        let some batch ← replayRootBatch variant (n+1) k depth faceDepth path (rootParameters (n+1)) | return none
        return some (rootRangeStep lower variant k depth faceDepth batch)
      else if mode == "ranked-anchor" || mode == "ordered-anchor" || mode == "compact-anchor" then
        let ordered := mode != "ranked-anchor"
        let compact := mode == "compact-anchor"
        let directory : System.FilePath := path
        if let .proved actions anchorProof ← checkRangeCertificate
            (rankedInternalAnchorFormula (n+1) k depth faceDepth) (directory / "internal.lrat") then
          IO.println s!"Dimension {n+1} internal anchor principle: {actions} checked actions"
          let some batch ← replayAnchorBatch ordered compact (n+1) k depth faceDepth directory
            (finiteAnchorParameters (n+1)) | return none
          return some (rankedAnchorRangeStep lower ordered compact k depth faceDepth anchorProof batch)
      return none
    | _ => return none

def rangeMain (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "Usage: certified_range 'direct|FILE' ... 'minimum|MAX_CYCLE|REACH_DEPTH|FACES|FILE'"
    return 2
  let cases := (args.map fun arg => arg.splitOn "|").toArray
  let n := cases.size - 1
  if let some lower ← replayRange cases n then
    IO.println s!"Full fixed-point property verified in every dimension through {n}"
    if h : n = 11 then
      let _minimum : IsMinimumCounterexampleDimension 12 := ruet_is_minimum_of_range (h ▸ lower)
      IO.println "Exact minimum counterexample dimension verified: 12"
    return 0
  IO.eprintln "Certificate range verification failed"
  return 1

#print axioms exact_minimum_from_range
#print axioms ruet_is_minimum_of_range
#print axioms directRangeStep
#print axioms minimumRangeStep
#print axioms expandedRangeStep
#print axioms rankedAnchorRangeStep
#print axioms rootRangeStep
#print axioms mixedRootRangeStep
#print axioms mixedRootStrictRangeStep

end AndNet

def main (args : List String) : IO UInt32 := AndNet.rangeMain args
