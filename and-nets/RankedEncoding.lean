module

public import ExpandedEncoding
public import FaceRanking

@[expose] public section

namespace AndNet

def rankedAssertions (n maxCycle fuel faces : Nat) : List (Expr (InputAtom (Fin n))) :=
  expandedAssertions n maxCycle fuel faces ++ singleFaceRankingAssertions n

theorem ranked_assertions_valid (G : Network (Fin n)) (maxCycle fuel faces : Nat)
    (conditions : FiniteMinimalConditions G)
    (normalized : ∀ i j s, UnaryRow G i j s → s = false)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    ∀ e ∈ rankedAssertions n maxCycle fuel faces, e.evaluate (assignmentOfNetwork G) = true := by
  intro e member
  rcases List.mem_append.mp member with expanded | rank
  · exact expanded_assertions_valid G maxCycle fuel faces conditions normalized disjoint noCycle noFixed smaller e expanded
  · exact single_face_ranking_valid G disjoint noCycle e rank

def rankedFormula (n maxCycle fuel faces : Nat) : Std.Sat.CNF Nat :=
  numberFormula (compileSharedAssertions (rankedAssertions n maxCycle fuel faces))

theorem ranked_formula_sound (n maxCycle fuel faces : Nat)
    (unsat : (rankedFormula n maxCycle fuel faces).Unsat)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x)
    (G : Network (Fin n)) (noCycle : NoDerivativeNegativeCycle G) : ∃ x, fixed G x :=
  minimum_assertions_sound n (rankedAssertions n maxCycle fuel faces) unsat smaller
    (fun H conditions normalized disjoint noCycleH noFixed =>
      ranked_assertions_valid H maxCycle fuel faces conditions normalized disjoint noCycleH noFixed smaller) G noCycle

#print axioms ranked_formula_sound

end AndNet
