module

public import FiniteDecision
public import FaceRanking

@[expose] public section

namespace AndNet

/-- Every additional cycle used by a refined formula is checked for distinct
vertices and its designated first vertex before being admitted. -/
structure CycleRefinement (n : Nat) where
  cycles : List (Fin n × List (Fin n))
  valid : ∀ c ∈ cycles, c.2.Nodup ∧ c.2.headD c.1 = c.1
  states : List Nat

def CycleRefinement.empty (n : Nat) : CycleRefinement n :=
  ⟨[],fun _ member => False.elim (List.not_mem_nil member),[]⟩

def CycleRefinement.add (refinement : CycleRefinement n) (cycle : Fin n × List (Fin n))
    (valid : cycle.2.Nodup ∧ cycle.2.headD cycle.1 = cycle.1) : CycleRefinement n :=
  ⟨cycle :: refinement.cycles, fun c member => by
    rcases List.mem_cons.mp member with eq | rest
    · subst c
      exact valid
    · exact refinement.valid c rest,refinement.states⟩

def readCycleRefinement (n : Nat) (path : System.FilePath) : IO (CycleRefinement n) := do
  let text ← IO.FS.readFile path
  let mut result := CycleRefinement.empty n
  for line in text.splitOn "\n" do
    let words := (line.splitOn " ").filter (· != "")
    if words.isEmpty then continue
    if let ["state",value] := words then
      let some mask := value.toNat? | throw (IO.userError "Invalid state mask")
      if mask ≥ 2^n then throw (IO.userError "State outside dimension")
      result := { result with states := mask :: result.states }
      continue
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

def concreteFace (n mask : Nat) : List (Fin n × Bool) :=
  (List.finRange n).map fun i => (i,mask.testBit i.val)

theorem concrete_face_choice (G : Network (Fin n)) (mask : Nat) :
    FaceChoice G (concreteFace n mask) (selectedFace G (concreteFace n mask)) := by
  unfold selectedFace
  apply Classical.epsilon_spec
  refine ⟨fun i => mask.testBit i.val = true, ?_, ?_⟩
  · intro i b member
    obtain ⟨j,_,eq⟩ := List.mem_map.mp member
    cases eq
    rfl
  · intro i absent
    exact False.elim (absent ⟨_,List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩⟩)

def concreteRankingAssertions (n mask : Nat) : List (Expr (InputAtom (Fin n))) :=
  let data := concreteFace n mask
  ((List.finRange n).map fun i =>
    if mask.testBit i.val then faceAtom data i else .not (faceAtom data i)) ++
  faceRankingAssertions n data

theorem concrete_ranking_assertions_valid (G : Network (Fin n)) (mask : Nat)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b) (noCycle : NoDerivativeNegativeCycle G) :
    ∀ e ∈ concreteRankingAssertions n mask, e.evaluate (assignmentOfNetwork G) = true := by
  intro e member
  rcases List.mem_append.mp member with pin | ranking
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp pin
    have chosen := (concrete_face_choice G mask).1 i (mask.testBit i.val)
      (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
    cases h : mask.testBit i.val
    · simp only [Bool.false_eq_true,ite_false,Expr.evaluate]
      have absent : (faceAtom (concreteFace n mask) i).evaluate (assignmentOfNetwork G) = false := by
        apply Bool.eq_false_iff.mpr
        intro present
        have impossible := chosen.mp ((face_atom_iff G _ i).mp present)
        simp [h] at impossible
      rw [absent]
      rfl
    · simp only [ite_true]
      exact (face_atom_iff G _ i).mpr (chosen.mpr h)
  · exact face_ranking_assertions_valid G _ disjoint noCycle e ranking

def refinementAssertions (refinement : CycleRefinement n) : List (Expr (InputAtom (Fin n))) :=
  (refinement.cycles.map fun c => cycleExpression (List.finRange n) c.2 c.1) ++
    refinement.states.flatMap (concreteRankingAssertions n)

theorem refinement_assertions_valid (G : Network (Fin n)) (refinement : CycleRefinement n)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b) (noCycle : NoDerivativeNegativeCycle G) :
    ∀ e ∈ refinementAssertions refinement, e.evaluate (assignmentOfNetwork G) = true := by
  intro e member
  rcases List.mem_append.mp member with cycle | state
  · obtain ⟨c,belongs,rfl⟩ := List.mem_map.mp cycle
    obtain ⟨distinct,closed⟩ := refinement.valid c belongs
    apply cycle_expression_valid (assignmentOfNetwork G) (List.finRange n) c.2 c.1
      List.mem_finRange distinct closed
    · rw [assignment_network_inverse]
      exact disjoint
    · rw [assignment_network_inverse]
      exact noCycle
  · obtain ⟨mask,_,found⟩ := List.mem_flatMap.mp state
    exact concrete_ranking_assertions_valid G mask disjoint noCycle e found

#print axioms refinement_assertions_valid

end AndNet
