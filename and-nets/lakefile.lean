import Lake
open Lake DSL

package «and-nets» where

lean_lib AndNetProofs where
  roots := #[`PositiveClosure, `CycleEncoding, `CircuitEncoding, `CNFNumbering, `NetworkEncoding, `FiniteReduction, `FiniteDecision, `Switching, `UnaryNormalization, `ContextReduction, `MinimalEncoding]

@[default_target]
lean_exe finite_decision where
  root := `FiniteDecisionMain

lean_exe minimum_decision where
  root := `MinimumDecision
