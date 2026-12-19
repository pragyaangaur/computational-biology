module

public import FiniteDecision

@[expose] public section

namespace AndNet

/-- Every additional cycle used by a refined formula is checked for distinct
vertices and its designated first vertex before being admitted. -/
structure CycleRefinement (n : Nat) where
  cycles : List (Fin n × List (Fin n))
  valid : ∀ c ∈ cycles, c.2.Nodup ∧ c.2.headD c.1 = c.1

def CycleRefinement.empty (n : Nat) : CycleRefinement n :=
  ⟨[],fun _ member => False.elim (List.not_mem_nil member)⟩

def CycleRefinement.add (refinement : CycleRefinement n) (cycle : Fin n × List (Fin n))
    (valid : cycle.2.Nodup ∧ cycle.2.headD cycle.1 = cycle.1) : CycleRefinement n :=
  ⟨cycle :: refinement.cycles, fun c member => by
    rcases List.mem_cons.mp member with eq | rest
    · subst c
      exact valid
    · exact refinement.valid c rest⟩

def readCycleRefinement (n : Nat) (path : System.FilePath) : IO (CycleRefinement n) := do
  let text ← IO.FS.readFile path
  let mut result := CycleRefinement.empty n
  for line in text.splitOn "\n" do
    let words := (line.splitOn " ").filter (· != "")
    if words.isEmpty then continue
    let mut cycle : List (Fin n) := []
    for word in words do
      let some index := word.toNat? | throw (IO.userError "Invalid cycle vertex")
      if bound : index < n then
        cycle := ⟨index,bound⟩ :: cycle
      else throw (IO.userError "Cycle vertex outside dimension")
    cycle := cycle.reverse
    let start ← match cycle with
      | [] => throw (IO.userError "Empty refinement cycle")
      | first :: _ => pure first
    if h : cycle.Nodup ∧ cycle.headD start = start then
      result := result.add (start,cycle) h
    else throw (IO.userError "Refinement cycle is not simple")
  return result

def refinementAssertions (refinement : CycleRefinement n) : List (Expr (InputAtom (Fin n))) :=
  refinement.cycles.map fun c => cycleExpression (List.finRange n) c.2 c.1

theorem refinement_assertions_valid (G : Network (Fin n)) (refinement : CycleRefinement n)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b) (noCycle : NoDerivativeNegativeCycle G) :
    ∀ e ∈ refinementAssertions refinement, e.evaluate (assignmentOfNetwork G) = true := by
  intro e member
  obtain ⟨c,belongs,rfl⟩ := List.mem_map.mp member
  obtain ⟨distinct,closed⟩ := refinement.valid c belongs
  apply cycle_expression_valid (assignmentOfNetwork G) (List.finRange n) c.2 c.1
    List.mem_finRange distinct closed
  · rw [assignment_network_inverse]
    exact disjoint
  · rw [assignment_network_inverse]
    exact noCycle

#print axioms refinement_assertions_valid

end AndNet
