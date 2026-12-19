import Lake
open Lake DSL

package «and-nets» where

lean_lib AndNetProofs where
  roots := #[`PositiveClosure, `CycleEncoding, `CircuitEncoding, `CNFNumbering, `NetworkEncoding, `FiniteReduction]

@[default_target]
lean_exe finite_decision where
  root := `FiniteDecision
