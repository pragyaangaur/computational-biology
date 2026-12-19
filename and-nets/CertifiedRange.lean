module

public import SharedDecision

@[expose] public section

namespace AndNet

/-- Evidence that the fixed-point property holds in every dimension through n. -/
structure FixedRange (n : Nat) : Type where
  sound : ∀ m, m ≤ n → ∀ G : Network (Fin m), NoDerivativeNegativeCycle G → ∃ x, fixed G x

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

/-- Replay and compose the actual certificate proofs in dimensional order.
The successful result contains a proof of the full mathematical statement. -/
def replayRange (cases : Array (List String)) : (n : Nat) → IO (Option (FixedRange n))
  | 0 => do
    if let ["direct", path] := cases[0]! then
      if let .proved actions unsat ← StreamingLRAT.checkCertificate (finiteFormula 0) path then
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
    | ["direct", path] =>
      if let .proved actions unsat ← StreamingLRAT.checkCertificate (finiteFormula (n+1)) path then
        IO.println s!"Dimension {n+1}: {actions} checked actions"
        return some (directRangeStep lower unsat)
      return none
    | [mode, maxCycle, fuel, faces, path] =>
      let k ← parseNat maxCycle
      let depth ← parseNat fuel
      let faceDepth ← parseNat faces
      if mode == "minimum" then
        if let .proved actions unsat ← StreamingLRAT.checkCertificate
            (sharedMinimumFormula (n+1) k depth faceDepth) path then
          IO.println s!"Dimension {n+1}: {actions} checked actions"
          return some (minimumRangeStep lower k depth faceDepth unsat)
      else if mode == "strong" then
        if let .proved actions unsat ← StreamingLRAT.checkCertificate
            (strongFormula (n+1) k depth faceDepth) path then
          IO.println s!"Dimension {n+1}: {actions} checked actions"
          return some (strongRangeStep lower k depth faceDepth unsat)
      else if mode == "expanded" then
        if let .proved actions unsat ← StreamingLRAT.checkCertificate
            (expandedFormula (n+1) k depth faceDepth) path then
          IO.println s!"Dimension {n+1}: {actions} checked actions"
          return some (expandedRangeStep lower k depth faceDepth unsat)
      else if mode == "ranked" then
        if let .proved actions unsat ← StreamingLRAT.checkCertificate
            (rankedFormula (n+1) k depth faceDepth) path then
          IO.println s!"Dimension {n+1}: {actions} checked actions"
          return some (rankedRangeStep lower k depth faceDepth unsat)
      return none
    | _ => return none

def rangeMain (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "Usage: certified_range 'direct|FILE' ... 'minimum|MAX_CYCLE|REACH_DEPTH|FACES|FILE'"
    return 2
  let cases := (args.map fun arg => arg.splitOn "|").toArray
  let n := cases.size - 1
  if let some _ ← replayRange cases n then
    IO.println s!"Full fixed-point property verified in every dimension through {n}"
    return 0
  IO.eprintln "Certificate range verification failed"
  return 1

#print axioms directRangeStep
#print axioms minimumRangeStep
#print axioms expandedRangeStep

end AndNet

def main (args : List String) : IO UInt32 := AndNet.rangeMain args
