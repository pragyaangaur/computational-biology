module

public import RootDecision

@[expose] public section

namespace AndNet

inductive RootCaseVariant (n : Nat) where
  | basic
  | strong
  | ordered
  | degree
  | pair
  | lex
  | compact
  | counter
  | exactReach
  | rootFaces
  | singletonFaces
  | source
  | stateRanks
  | activationRanks
  | unionRanks
  | sink
  | sinkUnion
  | sourceThree
  | sourceThreeUnion
  | parityClosure
  | missing
  | missingParity
  | cooccurring
  | blockers
  | flatMissing
  | flatBlockers
  | naryMissing
  | naryBlockers
  | naryReachableBlockers
  | twoTargetSource
  | twoTargetOneMask
  | refinedStrong (refinement : CycleRefinement n)
  | refinedOrdered (refinement : CycleRefinement n)
  | refinedCompact (refinement : CycleRefinement n)
  | refinedSink (refinement : CycleRefinement n)
  | refinedSourceThree (refinement : CycleRefinement n)
  | refinedSinkUnion (refinement : CycleRefinement n)
  | refinedParity (refinement : CycleRefinement n)
  | refinedMissing (refinement : CycleRefinement n)
  | refinedMissingParity (refinement : CycleRefinement n)
  | refinedCooccurring (refinement : CycleRefinement n)
  | refinedNaryMissing (refinement : CycleRefinement n)
  | refinedNaryBlockers (refinement : CycleRefinement n)

structure RootCaseConfig (n : Nat) where
  variant : RootCaseVariant n
  maxCycle : Nat
  fuel : Nat
  faces : Nat

def rootCaseAssertions (n roots : Nat) (config : RootCaseConfig n) : List (Expr (InputAtom (Fin n))) :=
  match config.variant with
  | .basic => rootAssertions n roots config.maxCycle config.fuel config.faces
  | .strong => strongRootAssertions n roots config.maxCycle config.fuel config.faces
  | .ordered => orderedRootAssertions n roots config.maxCycle config.fuel config.faces
  | .degree => degreeRootAssertions n roots config.maxCycle config.fuel config.faces
  | .pair => pairRootAssertions n roots config.maxCycle config.fuel config.faces
  | .lex => lexRootAssertions n roots config.maxCycle config.fuel config.faces
  | .compact => compactRootAssertions n roots config.maxCycle config.fuel config.faces
  | .counter => counterRootAssertions n roots config.maxCycle config.fuel config.faces
  | .exactReach => exactRootAssertions n roots config.maxCycle config.fuel config.faces
  | .rootFaces => faceRootAssertions n roots config.maxCycle config.fuel config.faces
  | .singletonFaces => singletonFaceRootAssertions n roots config.maxCycle config.fuel config.faces
  | .source => sourceRootAssertions n roots config.maxCycle config.fuel config.faces
  | .stateRanks => stateRootAssertions n roots config.maxCycle config.fuel config.faces
  | .activationRanks => activationRootAssertions n roots config.maxCycle config.fuel config.faces
  | .unionRanks => unionRootAssertions n roots config.maxCycle config.fuel config.faces
  | .sink => sinkRootAssertions n roots config.maxCycle config.fuel config.faces
  | .sinkUnion => sinkUnionRootAssertions n roots config.maxCycle config.fuel config.faces
  | .sourceThree => sourceThreeRootAssertions n roots config.maxCycle config.fuel config.faces
  | .sourceThreeUnion => sourceThreeUnionRootAssertions n roots config.maxCycle config.fuel config.faces
  | .parityClosure => parityRootAssertions n roots config.maxCycle config.fuel config.faces
  | .missing => missingRootAssertions n roots config.maxCycle config.fuel config.faces
  | .missingParity => missingParityRootAssertions n roots config.maxCycle config.fuel config.faces
  | .cooccurring => cooccurringRootAssertions n roots config.maxCycle config.fuel config.faces
  | .blockers => blockerRootAssertions n roots config.maxCycle config.fuel config.faces
  | .flatMissing => missingRootAssertions n roots config.maxCycle config.fuel config.faces
  | .flatBlockers => blockerRootAssertions n roots config.maxCycle config.fuel config.faces
  | .naryMissing => missingRootAssertions n roots config.maxCycle config.fuel config.faces
  | .naryBlockers => blockerRootAssertions n roots config.maxCycle config.fuel config.faces
  | .naryReachableBlockers => reachableBlockerRootAssertions n roots config.maxCycle config.fuel config.faces
  | .twoTargetSource => sourceRootAssertions n roots config.maxCycle config.fuel config.faces ++
      (if roots+2 = n then [.not (lastNonrootPositiveInput n roots)] else [])
  | .twoTargetOneMask => sourceRootAssertions n roots config.maxCycle config.fuel config.faces ++
      (if roots+2 = n then rootSplitAssertions n roots 1 else [])
  | .refinedStrong refinement => refinedRootAssertions false n roots config.maxCycle config.fuel config.faces refinement
  | .refinedOrdered refinement => refinedRootAssertions true n roots config.maxCycle config.fuel config.faces refinement
  | .refinedCompact refinement => refinedCompactRootAssertions n roots config.maxCycle config.fuel config.faces refinement
  | .refinedSink refinement => sinkRootAssertions n roots config.maxCycle config.fuel config.faces ++ refinementAssertions refinement
  | .refinedSourceThree refinement => sourceThreeRootAssertions n roots config.maxCycle config.fuel config.faces ++ refinementAssertions refinement
  | .refinedSinkUnion refinement => sinkUnionRootAssertions n roots config.maxCycle config.fuel config.faces ++ refinementAssertions refinement
  | .refinedParity refinement => parityRootAssertions n roots config.maxCycle config.fuel config.faces ++ refinementAssertions refinement
  | .refinedMissing refinement => missingRootAssertions n roots config.maxCycle config.fuel config.faces ++ refinementAssertions refinement
  | .refinedMissingParity refinement => missingParityRootAssertions n roots config.maxCycle config.fuel config.faces ++ refinementAssertions refinement
  | .refinedCooccurring refinement => cooccurringRootAssertions n roots config.maxCycle config.fuel config.faces ++ refinementAssertions refinement
  | .refinedNaryMissing refinement => missingRootAssertions n roots config.maxCycle config.fuel config.faces ++ refinementAssertions refinement
  | .refinedNaryBlockers refinement => blockerRootAssertions n roots config.maxCycle config.fuel config.faces ++ refinementAssertions refinement

def RootCaseVariant.usesFlatCompiler : RootCaseVariant n → Bool
  | .flatMissing | .flatBlockers => true
  | _ => false

def RootCaseVariant.usesNaryCompiler : RootCaseVariant n → Bool
  | .naryMissing | .naryBlockers | .naryReachableBlockers | .refinedNaryMissing _ | .refinedNaryBlockers _ => true
  | _ => false

def rootCaseFormula (n roots : Nat) (config : RootCaseConfig n) : Std.Sat.CNF Nat :=
  if config.variant.usesNaryCompiler then numberFormula (compileNaryAssertions (rootCaseAssertions n roots config))
  else if config.variant.usesFlatCompiler then numberFormula (compileFlatAssertions (rootCaseAssertions n roots config))
  else numberFormula (compileSharedAssertions (rootCaseAssertions n roots config))

structure RootCaseCertificate (n roots : Nat) : Type where
  config : RootCaseConfig n
  sound : ¬ ∃ assignment : InputAtom (Fin n) → Bool,
    ∀ e ∈ rootCaseAssertions n roots config, e.evaluate assignment = true

def RootCaseCertificate.ofUnsat (config : RootCaseConfig n)
    (unsat : (rootCaseFormula n roots config).Unsat) : RootCaseCertificate n roots := by
  refine ⟨config,?_⟩
  unfold rootCaseFormula at unsat
  split at unsat
  · exact nary_unsat_refutes _ ((numberFormula_unsat_iff _).mp unsat)
  · split at unsat
    · exact flat_unsat_refutes _ ((numberFormula_unsat_iff _).mp unsat)
    · exact unsat_compilation_refutes _ (shared_unsat_refutes _ ((numberFormula_unsat_iff _).mp unsat))

def splitRootCaseFormula (n roots : Nat) (config : RootCaseConfig n) (mask : Nat) : Std.Sat.CNF Nat :=
  numberFormula (compileSharedAssertions (rootCaseAssertions n roots config ++ rootSplitAssertions n roots mask))

def RootCaseCertificate.ofSplit (config : RootCaseConfig n)
    (unsat : ∀ mask, mask < 4 → (splitRootCaseFormula n roots config mask).Unsat) :
    RootCaseCertificate n roots := by
  refine ⟨config,?_⟩
  rintro ⟨assignment,satisfied⟩
  obtain ⟨mask,bound,split⟩ := root_split_covers n roots assignment
  apply unsat_compilation_refutes _ (shared_unsat_refutes _ ((numberFormula_unsat_iff _).mp (unsat mask bound)))
  refine ⟨assignment,fun e member => ?_⟩
  rcases List.mem_append.mp member with base | extra
  · exact satisfied e base
  · exact split e extra

/-- The second split predicate is forced false by the positive-sink theorem
when only two vertices receive positive inputs. Only masks zero and one
then need SAT refutations. -/
def RootCaseCertificate.ofTwoTargetSplit (count : roots+2 = n) (maxCycle fuel faces : Nat)
    (unsat : ∀ mask, mask < 2 →
      (splitRootCaseFormula n roots ⟨.source,maxCycle,fuel,faces⟩ mask).Unsat) :
    RootCaseCertificate n roots := by
  refine ⟨⟨.twoTargetSource,maxCycle,fuel,faces⟩,?_⟩
  rintro ⟨assignment,satisfied⟩
  have satisfied' : ∀ e ∈ sourceRootAssertions n roots maxCycle fuel faces ++
      [.not (lastNonrootPositiveInput n roots)], e.evaluate assignment = true := by
    simpa [rootCaseAssertions,count] using satisfied
  have absent : (lastNonrootPositiveInput n roots).evaluate assignment = false := by
    have h := satisfied' (.not (lastNonrootPositiveInput n roots)) (List.mem_append_right _ (by simp))
    simpa [Expr.evaluate] using h
  obtain ⟨mask,bound,split⟩ := root_split_covers n roots assignment
  have maskBound : mask < 2 := by
    by_cases small : mask < 2
    · exact small
    · have one : mask / 2 = 1 := by omega
      have h := split (splitLiteral (lastNonrootPositiveInput n roots) (mask / 2 == 1))
        (by simp [rootSplitAssertions])
      simp [splitLiteral,one,absent] at h
  apply unsat_compilation_refutes _ (shared_unsat_refutes _ ((numberFormula_unsat_iff _).mp (unsat mask maskBound)))
  refine ⟨assignment,fun e member => ?_⟩
  rcases List.mem_append.mp member with base | extra
  · exact satisfied' e (List.mem_append_left _ base)
  · exact split e extra

/-- The sink and unary-positive-target reductions together force exactly
mask one when there are only two positive-input targets. -/
def RootCaseCertificate.ofTwoTargetOneMask (count : roots+2 = n) (maxCycle fuel faces : Nat)
    (unsat : (splitRootCaseFormula n roots ⟨.source,maxCycle,fuel,faces⟩ 1).Unsat) :
    RootCaseCertificate n roots := by
  refine ⟨⟨.twoTargetOneMask,maxCycle,fuel,faces⟩,?_⟩
  rintro ⟨assignment,satisfied⟩
  apply unsat_compilation_refutes _ (shared_unsat_refutes _ ((numberFormula_unsat_iff _).mp unsat))
  refine ⟨assignment,?_⟩
  simpa [rootCaseAssertions,count] using satisfied

theorem root_case_assertions_valid (G : Network (Fin n)) (roots : Nat) (config : RootCaseConfig n)
    (conditions : FiniteMinimalConditions G)
    (normalized : ∀ i j s, UnaryRow G i j s → s = false)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x)
    (order : ∀ i j, G.positive i j → i.val < j.val)
    (root : ∀ i, (∀ u, ¬ G.positive u i) ↔ i.val < roots)
    (sorted : ∀ i j : Fin n, i.val < j.val →
      (positiveAncestors G i).length ≤ (positiveAncestors G j).length ∧
      ((positiveAncestors G i).length = (positiveAncestors G j).length →
        negativeIndegree G i ≤ negativeIndegree G j))
    (lex : RootLexLeader G) :
    ∀ e ∈ rootCaseAssertions n roots config, e.evaluate (assignmentOfNetwork G) = true := by
  have basicValid : ∀ e ∈ rootAssertions n roots config.maxCycle config.fuel config.faces,
      e.evaluate (assignmentOfNetwork G) = true := by
    intro e member
    simp only [rootAssertions,List.mem_append] at member
    rcases member with (base | face) | topo
    · exact minimal_assertions_valid G (finiteStates n) (boundedCycles n config.maxCycle) config.fuel
        (boundedCycles_valid n config.maxCycle) conditions normalized disjoint noCycle noFixed smaller e base
    · exact finite_face_assertions_valid G config.faces noCycle smaller e face
    · exact positive_order_assertions_valid G roots order root e topo
  have strongValid : ∀ e ∈ strongRootAssertions n roots config.maxCycle config.fuel config.faces,
      e.evaluate (assignmentOfNetwork G) = true := by
    intro e member
    rcases List.mem_append.mp member with strong | topo
    · exact strong_assertions_valid G config.maxCycle config.fuel config.faces conditions normalized disjoint noCycle noFixed smaller e strong
    · exact positive_order_assertions_valid G roots order root e topo
  have orderedValid : ∀ e ∈ orderedRootAssertions n roots config.maxCycle config.fuel config.faces,
      e.evaluate (assignmentOfNetwork G) = true := by
    intro e member
    simp only [orderedRootAssertions,List.mem_append] at member
    rcases member with (ranked | topo) | ancestor
    · exact ranked_assertions_valid G config.maxCycle config.fuel config.faces conditions normalized disjoint noCycle noFixed smaller e ranked
    · exact positive_order_assertions_valid G roots order root e topo
    · exact ancestor_count_order_assertions_valid G (fun i j before => (sorted i j before).1) e ancestor
  have degreeValid : ∀ e ∈ degreeRootAssertions n roots config.maxCycle config.fuel config.faces,
      e.evaluate (assignmentOfNetwork G) = true := by
    intro e member
    rcases List.mem_append.mp member with ordered | degree
    · exact orderedValid e ordered
    · exact ancestor_degree_order_assertions_valid G sorted e degree
  have lexValid : ∀ e ∈ lexRootAssertions n roots config.maxCycle config.fuel config.faces,
      e.evaluate (assignmentOfNetwork G) = true := by
    intro e member
    rcases List.mem_append.mp member with degree | lexMember
    · exact degreeValid e degree
    · exact root_lex_assertions_valid G lex e lexMember
  have compactValid (base : List (Expr (InputAtom (Fin n))))
      (valid : ∀ e ∈ base, e.evaluate (assignmentOfNetwork G) = true) :
      ∀ e ∈ compactAssertions n roots base, e.evaluate (assignmentOfNetwork G) = true := by
    intro e member
    simp only [compactAssertions,List.mem_append] at member
    rcases member with (simplified | topo) | loop
    · obtain ⟨original,belongs,rfl⟩ := List.mem_map.mp (List.mem_filter.mp simplified).1
      rw [Expr.simplify_with_eval _ _ (root_known_value_valid G roots conditions order root)]
      exact valid original belongs
    · exact positive_order_assertions_valid G roots order root e topo
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp loop
      simp only [Expr.evaluate]
      have absent : (negativeAtom i i).evaluate (assignmentOfNetwork G) = false :=
        Bool.eq_false_iff.mpr (fun present => conditions.noNegativeLoop i ((negative_atom_iff G i i).mp present))
      rw [absent]
      rfl
  have counterValid : ∀ expression ∈ counterRootBase n roots config.maxCycle config.fuel config.faces,
      expression.evaluate (assignmentOfNetwork G) = true := by
    intro expression belongs
    simp only [counterRootBase,List.mem_append] at belongs
    rcases belongs with ((ranked | topo) | definitions) | ordering
    · exact ranked_assertions_valid G config.maxCycle config.fuel config.faces conditions normalized
        disjoint noCycle noFixed smaller expression ranked
    · exact positive_order_assertions_valid G roots order root expression topo
    · exact threshold_definitions_valid G expression definitions
    · exact counter_root_ordering_valid G sorted lex expression ordering
  have exactValid : ∀ expression ∈ exactRootAssertions n roots config.maxCycle config.fuel config.faces,
      expression.evaluate (assignmentOfNetwork G) = true := by
    intro expression belongs
    apply compactValid (counterRootBase n roots config.maxCycle config.fuel config.faces ++ exactAncestryAssertions n) _ expression
      (by simpa [exactRootAssertions] using belongs)
    intro assertion found
    rcases List.mem_append.mp found with base | ancestry
    · exact counterValid assertion base
    · exact exact_ancestry_assertions_valid G order assertion ancestry
  have singletonValid : ∀ expression ∈ singletonFaceRootAssertions n roots config.maxCycle config.fuel config.faces,
      expression.evaluate (assignmentOfNetwork G) = true := by
    intro expression belongs
    rcases List.mem_append.mp belongs with base | extra
    · exact exactValid expression base
    · exact singleton_root_assertions_valid G roots order root noCycle noFixed smaller expression extra
  have sourceValid : ∀ expression ∈ sourceRootAssertions n roots config.maxCycle config.fuel config.faces,
      expression.evaluate (assignmentOfNetwork G) = true := by
    intro expression belongs
    rcases List.mem_append.mp belongs with base | extra
    · exact singletonValid expression base
    · exact two_positive_source_assertions_valid G conditions disjoint noCycle noFixed smaller expression extra
  have unionValid : ∀ expression ∈ unionRootAssertions n roots config.maxCycle config.fuel config.faces,
      expression.evaluate (assignmentOfNetwork G) = true := by
    intro expression belongs
    rcases List.mem_append.mp belongs with base | extra
    · exact sourceValid expression base
    · apply compactValid _ _ expression extra
      intro assertion found
      rcases List.mem_append.mp found with single | pair
      · exact root_activation_assertions_valid G roots disjoint noCycle assertion single
      · exact root_union_assertions_valid G roots disjoint noCycle assertion pair
  have sinkValid : ∀ expression ∈ sinkRootAssertions n roots config.maxCycle config.fuel config.faces,
      expression.evaluate (assignmentOfNetwork G) = true := by
    intro expression belongs
    rcases List.mem_append.mp belongs with base | extra
    · exact sourceValid expression base
    · exact two_positive_sink_assertions_valid G roots root conditions disjoint noCycle noFixed smaller expression extra
  have sinkUnionValid : ∀ expression ∈ sinkUnionRootAssertions n roots config.maxCycle config.fuel config.faces,
      expression.evaluate (assignmentOfNetwork G) = true := by
    intro expression belongs
    rcases List.mem_append.mp belongs with base | extra
    · exact unionValid expression base
    · exact two_positive_sink_assertions_valid G roots root conditions disjoint noCycle noFixed smaller expression extra
  have threeValid : ∀ expression ∈ sourceThreeRootAssertions n roots config.maxCycle config.fuel config.faces,
      expression.evaluate (assignmentOfNetwork G) = true := by
    intro expression belongs
    simp only [sourceThreeRootAssertions,List.mem_append] at belongs
    rcases belongs with (base | three) | universal
    · exact sinkValid expression base
    · exact three_positive_source_assertions_valid G conditions disjoint noCycle noFixed smaller expression three
    · exact no_universal_positive_row_assertions_valid G disjoint noCycle noFixed smaller expression universal
  have parityValid : ∀ expression ∈ parityRootAssertions n roots config.maxCycle config.fuel config.faces,
      expression.evaluate (assignmentOfNetwork G) = true := by
    intro expression belongs
    rcases List.mem_append.mp belongs with base | extra
    · exact threeValid expression base
    · exact compactValid _ (root_parity_assertions_valid G roots disjoint noCycle) expression extra
  have missingValid : ∀ expression ∈ missingRootAssertions n roots config.maxCycle config.fuel config.faces,
      expression.evaluate (assignmentOfNetwork G) = true := by
    intro expression belongs
    rcases List.mem_append.mp belongs with base | extra
    · exact threeValid expression base
    · exact two_missing_positive_row_assertions_valid G disjoint noCycle noFixed smaller expression extra
  have missingParityValid : ∀ expression ∈ missingParityRootAssertions n roots config.maxCycle config.fuel config.faces,
      expression.evaluate (assignmentOfNetwork G) = true := by
    intro expression belongs
    rcases List.mem_append.mp belongs with base | extra
    · exact parityValid expression base
    · exact two_missing_positive_row_assertions_valid G disjoint noCycle noFixed smaller expression extra
  have cooccurringValid : ∀ expression ∈ cooccurringRootAssertions n roots config.maxCycle config.fuel config.faces,
      expression.evaluate (assignmentOfNetwork G) = true := by
    intro expression belongs
    rcases List.mem_append.mp belongs with base | extra
    · exact missingValid expression base
    · exact cooccurring_omitted_source_assertions_valid G disjoint noCycle noFixed smaller expression extra
  have blockerValid : ∀ expression ∈ blockerRootAssertions n roots config.maxCycle config.fuel config.faces,
      expression.evaluate (assignmentOfNetwork G) = true := by
    intro expression belongs
    rcases List.mem_append.mp belongs with base | extra
    · rcases List.mem_append.mp base with original | face
      · exact cooccurringValid expression original
      · obtain ⟨v,_,member⟩ := List.mem_flatMap.mp face
        exact symbolic_face_valid G [v] (fun _ => false) (by simp) noCycle noFixed smaller expression member
    · exact omitted_blocker_assertions_valid G disjoint noCycle noFixed smaller expression extra
  have reachableBlockerValid : ∀ expression ∈ reachableBlockerRootAssertions n roots config.maxCycle config.fuel config.faces,
      expression.evaluate (assignmentOfNetwork G) = true := by
    intro expression belongs
    rcases List.mem_append.mp belongs with base | extra
    · exact blockerValid expression base
    · obtain ⟨v,_,member⟩ := List.mem_flatMap.mp extra
      rcases List.mem_append.mp member with closure | pair
      · exact zero_alternate_closure_assertions_valid G v disjoint noCycle noFixed smaller expression closure
      · have same := List.mem_singleton.mp pair
        subst expression
        exact reachable_blocker_pair_assertion_valid G v disjoint noCycle noFixed smaller
  intro e member
  unfold rootCaseAssertions at member
  cases h : config.variant with
  | basic => exact basicValid e (by simpa [h] using member)
  | strong => exact strongValid e (by simpa [h] using member)
  | ordered => exact orderedValid e (by simpa [h] using member)
  | degree =>
    exact degreeValid e (by simpa [h] using member)
  | pair =>
    simp only [h, pairRootAssertions] at member
    rcases List.mem_append.mp member with degree | pair
    · exact degreeValid e degree
    · exact root_pair_ranking_assertions_valid G roots disjoint noCycle e pair
  | lex => exact lexValid e (by simpa [h] using member)
  | compact =>
    exact compactValid _ lexValid e (by simpa [h,compactRootAssertions] using member)
  | counter =>
    exact compactValid _ counterValid e (by simpa [h,counterRootAssertions] using member)
  | exactReach => exact exactValid e (by simpa [h] using member)
  | rootFaces =>
    simp only [h, faceRootAssertions] at member
    rcases List.mem_append.mp member with base | extra
    · exact exactValid e base
    · exact root_face_assertions_valid G roots disjoint noCycle noFixed smaller e extra
  | singletonFaces => exact singletonValid e (by simpa [h] using member)
  | source => exact sourceValid e (by simpa [h] using member)
  | stateRanks =>
    simp only [h,stateRootAssertions] at member
    rcases List.mem_append.mp member with base | extra
    · exact sourceValid e base
    · exact sparse_state_rank_assertions_valid G disjoint noCycle noFixed smaller e extra
  | activationRanks =>
    simp only [h,activationRootAssertions] at member
    rcases List.mem_append.mp member with base | extra
    · exact sourceValid e base
    · exact root_activation_assertions_valid G roots disjoint noCycle e extra
  | unionRanks => exact unionValid e (by simpa [h] using member)
  | sink => exact sinkValid e (by simpa [h] using member)
  | sinkUnion => exact sinkUnionValid e (by simpa [h] using member)
  | sourceThree => exact threeValid e (by simpa [h] using member)
  | parityClosure => exact parityValid e (by simpa [h] using member)
  | missing => exact missingValid e (by simpa [h] using member)
  | missingParity => exact missingParityValid e (by simpa [h] using member)
  | cooccurring => exact cooccurringValid e (by simpa [h] using member)
  | blockers => exact blockerValid e (by simpa [h] using member)
  | flatMissing => exact missingValid e (by simpa [h] using member)
  | flatBlockers => exact blockerValid e (by simpa [h] using member)
  | naryMissing => exact missingValid e (by simpa [h] using member)
  | naryBlockers => exact blockerValid e (by simpa [h] using member)
  | naryReachableBlockers => exact reachableBlockerValid e (by simpa [h] using member)
  | sourceThreeUnion =>
    simp only [h,sourceThreeUnionRootAssertions,List.mem_append] at member
    rcases member with (base | three) | universal
    · exact sinkUnionValid e base
    · exact three_positive_source_assertions_valid G conditions disjoint noCycle noFixed smaller e three
    · exact no_universal_positive_row_assertions_valid G disjoint noCycle noFixed smaller e universal
  | twoTargetSource =>
    simp only [h] at member
    rcases List.mem_append.mp member with base | extra
    · exact sourceValid e base
    · by_cases count : roots+2 = n
      · simp only [count,ite_true,List.mem_singleton] at extra
        subst e
        simp only [Expr.evaluate]
        rw [last_nonroot_positive_input_false G roots count order root conditions disjoint noCycle noFixed smaller]
        rfl
      · simp [count] at extra
  | twoTargetOneMask =>
    simp only [h] at member
    rcases List.mem_append.mp member with base | extra
    · exact sourceValid e base
    · by_cases count : roots+2 = n
      · simp [count,rootSplitAssertions,splitLiteral] at extra
        rcases extra with rfl | rfl
        · exact two_target_last_positive_degree_ge_two G roots count order root sorted conditions disjoint noCycle noFixed smaller
        · simp [Expr.evaluate,last_nonroot_positive_input_false G roots count order root conditions disjoint noCycle noFixed smaller]
      · simp [count] at extra
  | refinedStrong refinement =>
    simp only [h, refinedRootAssertions, Bool.false_eq_true, ite_false] at member
    rcases List.mem_append.mp member with strong | extra
    · exact strongValid e strong
    · exact refinement_assertions_valid G refinement disjoint noCycle e extra
  | refinedOrdered refinement =>
    simp only [h, refinedRootAssertions, ite_true] at member
    rcases List.mem_append.mp member with ordered | extra
    · exact orderedValid e ordered
    · exact refinement_assertions_valid G refinement disjoint noCycle e extra

  | refinedCompact refinement =>
    simp only [h, refinedCompactRootAssertions] at member
    rcases List.mem_append.mp member with compact | extra
    · exact compactValid _ lexValid e (by simpa [compactRootAssertions] using compact)
    · exact refinement_assertions_valid G refinement disjoint noCycle e extra

  | refinedSink refinement =>
    simp only [h] at member
    rcases List.mem_append.mp member with base | extra
    · exact sinkValid e base
    · exact refinement_assertions_valid G refinement disjoint noCycle e extra
  | refinedSourceThree refinement =>
    simp only [h] at member
    rcases List.mem_append.mp member with base | extra
    · exact threeValid e base
    · exact refinement_assertions_valid G refinement disjoint noCycle e extra
  | refinedSinkUnion refinement =>
    simp only [h] at member
    rcases List.mem_append.mp member with base | extra
    · exact sinkUnionValid e base
    · exact refinement_assertions_valid G refinement disjoint noCycle e extra
  | refinedParity refinement =>
    simp only [h] at member
    rcases List.mem_append.mp member with base | extra
    · exact parityValid e base
    · exact refinement_assertions_valid G refinement disjoint noCycle e extra

  | refinedMissing refinement =>
    simp only [h] at member
    rcases List.mem_append.mp member with base | extra
    · exact missingValid e base
    · exact refinement_assertions_valid G refinement disjoint noCycle e extra
  | refinedMissingParity refinement =>
    simp only [h] at member
    rcases List.mem_append.mp member with base | extra
    · exact missingParityValid e base
    · exact refinement_assertions_valid G refinement disjoint noCycle e extra
  | refinedCooccurring refinement =>
    simp only [h] at member
    rcases List.mem_append.mp member with base | extra
    · exact cooccurringValid e base
    · exact refinement_assertions_valid G refinement disjoint noCycle e extra
  | refinedNaryMissing refinement =>
    simp only [h] at member
    rcases List.mem_append.mp member with base | extra
    · exact missingValid e base
    · exact refinement_assertions_valid G refinement disjoint noCycle e extra
  | refinedNaryBlockers refinement =>
    simp only [h] at member
    rcases List.mem_append.mp member with base | extra
    · exact blockerValid e base
    · exact refinement_assertions_valid G refinement disjoint noCycle e extra

/-- Different root counts may be refuted by independently chosen native
formula variants and cycle limits. The common degree-sorted representative
satisfies every supported encoding. -/
theorem mixed_root_partition_strict_sound (n : Nat) (nonempty : 0 < n)
    (certificates : ∀ roots, 2 ≤ roots → roots + 1 < n → RootCaseCertificate n roots)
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
    let certificate := certificates roots rootLower rootUpper
    have satisfied := root_case_assertions_valid H roots certificate.config hConditions hNormalized hDisjoint
      hNoCycle hNoFixed smaller order root sorted lex
    exact False.elim (certificate.sound ⟨_,satisfied⟩)

theorem mixed_root_partition_sound (n : Nat) (nonempty : 0 < n)
    (certificates : ∀ roots, 2 ≤ roots → roots < n → RootCaseCertificate n roots)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x)
    (G : Network (Fin n)) (noCycle : NoDerivativeNegativeCycle G) : ∃ x, fixed G x :=
  mixed_root_partition_strict_sound n nonempty
    (fun roots low high => certificates roots low (by omega)) smaller G noCycle

#print axioms RootCaseCertificate.ofSplit
#print axioms RootCaseCertificate.ofTwoTargetSplit
#print axioms RootCaseCertificate.ofTwoTargetOneMask
#print axioms mixed_root_partition_strict_sound
#print axioms mixed_root_partition_sound

end AndNet
