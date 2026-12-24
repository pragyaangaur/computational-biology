import Lake
open Lake DSL

package «and-nets» where

lean_lib AndNetProofs where
  roots := #[`CertifiedRange, `StreamingLRAT, `PositiveClosure, `CycleEncoding, `CircuitEncoding, `CNFNumbering, `NetworkEncoding, `FiniteReduction, `FiniteDecision, `Switching, `UnaryNormalization, `ContextReduction, `MinimalEncoding, `CycleAnchor, `AnchoredEncoding, `FaceEncoding, `SharedCircuit, `FlatAssertions, `NaryCircuit, `Ordering, `PositiveOrdering, `AncestorEncoding, `SymbolicFaces, `StrongEncoding, `ExpandedEncoding, `SharedDecision, `LocalRanking, `FaceRanking, `RankedEncoding, `AnchorOrderingEncoding, `RankedAnchoredEncoding, `InternalAnchorDecision, `RootDecision, `CardinalityEncoding, `AncestorOrderEncoding, `CycleRefinement, `TriangleSelection, `NegativeOnly, `MixedRootEncoding, `RootLexOrdering, `ExprSimplification, `RootCounters, `SinglePositiveTarget, `SinglePositiveSource, `RuetLocalCycles, `RuetWitness, `ActivationRanking, `ActivationCoverage, `SinglePositiveSink, `TwoPositiveSources, `TwoTargetTemplates, `GroupedRootOrdering, `HybridRootEncoding, `ParityClosureEncoding]

lean_lib AndNetPalomarChallenge

lean_lib AndNetPalomarSolution

@[default_target]
lean_exe finite_decision where
  root := `FiniteDecisionMain

lean_exe minimum_decision where
  root := `MinimumDecision

lean_exe anchored_decision where
  root := `AnchoredDecision

lean_exe shared_decision where
  root := `SharedDecisionMain

lean_exe internal_anchor_decision where
  root := `InternalAnchorDecisionMain

lean_exe root_decision where
  root := `RootDecisionMain

lean_exe certified_range where
  root := `CertifiedRange

lean_exe external_lrat where
  root := `ExternalLRAT

lean_exe target_template_decision where
  root := `TargetTemplateDecision

lean_exe grouped_root_decision where
  root := `GroupedRootDecision
