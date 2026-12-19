module

public import PositiveClosure

@[expose] public section

namespace AndNet

/-- A unary conjunction row consists of exactly one literal. The sign is
    true for a negative literal. -/
def UnaryRow (G : Network V) (i j : V) (negative : Bool) : Prop :=
  (∀ k, G.positive k i ↔ k = j ∧ negative = false) ∧
  (∀ k, G.negative k i ↔ k = j ∧ negative = true)

def unaryLiteral (x : V → Prop) (j : V) (negative : Bool) : Prop :=
  if negative then ¬ x j else x j

theorem unary_row_output (G : Network V) (x : V → Prop) (i j : V) (negative : Bool)
    (row : UnaryRow G i j negative) : output G x i ↔ unaryLiteral x j negative := by
  cases negative with
  | false =>
    simp only [unaryLiteral]
    constructor
    · intro out
      exact out.1 j ((row.1 j).mpr ⟨rfl, rfl⟩)
    · intro value
      constructor
      · intro k edge
        obtain ⟨eq, _⟩ := (row.1 k).mp edge
        subst k
        exact value
      · intro k edge
        exact False.elim (Bool.noConfusion ((row.2 k).mp edge).2)
  | true =>
    simp only [unaryLiteral]
    constructor
    · intro out
      exact out.2 j ((row.2 j).mpr ⟨rfl, rfl⟩)
    · intro value
      constructor
      · intro k edge
        exact False.elim (Bool.noConfusion ((row.1 k).mp edge).2)
      · intro k edge
        obtain ⟨eq, _⟩ := (row.2 k).mp edge
        subst k
        exact value

/-- Complement coordinates whose Boolean switching mask is true. -/
def switchState (mask : V → Bool) (x : V → Prop) (i : V) : Prop :=
  if mask i then ¬ x i else x i

def switchNetwork (G : Network V) (mask : V → Bool) : Network V where
  positive j i := if mask j ^^ mask i then G.negative j i else G.positive j i
  negative j i := if mask j ^^ mask i then G.positive j i else G.negative j i

theorem switch_state_involutive (mask : V → Bool) (x : V → Prop) :
    switchState mask (switchState mask x) = x := by
  classical
  funext i
  cases h : mask i <;> simp [switchState, h]

theorem switch_unary_row (G : Network V) (mask : V → Bool) (i j : V) (negative : Bool)
    (row : UnaryRow G i j negative) :
    UnaryRow (switchNetwork G mask) i j ((negative ^^ mask j) ^^ mask i) := by
  constructor <;> intro k <;> by_cases eq : k = j
  · subst k
    cases negative <;> cases h : mask j <;> cases h' : mask i <;> simp [switchNetwork, row.1, row.2, h, h']
  · simp [switchNetwork, row.1, row.2, eq]
  · subst k
    cases negative <;> cases h : mask j <;> cases h' : mask i <;> simp [switchNetwork, row.1, row.2, h, h']
  · simp [switchNetwork, row.1, row.2, eq]

/-- Coordinate complementation is a conjugacy whenever only unary rows have
    their output coordinates complemented. -/
theorem switch_output (G : Network V) (mask : V → Bool)
    (switchedUnary : ∀ i, mask i = true → ∃ j negative, UnaryRow G i j negative)
    (x : V → Prop) (i : V) :
    output (switchNetwork G mask) (switchState mask x) i ↔
      switchState mask (output G x) i := by
  classical
  cases maskI : mask i with
  | false =>
    simp only [switchState, maskI]
    constructor
    · intro out
      constructor
      · intro j edge
        cases maskJ : mask j
        · have switched : (switchNetwork G mask).positive j i := by simpa [switchNetwork, maskJ, maskI] using edge
          simpa [switchState, maskJ] using out.1 j switched
        · have switched : (switchNetwork G mask).negative j i := by simpa [switchNetwork, maskJ, maskI] using edge
          simpa [switchState, maskJ] using out.2 j switched
      · intro j edge
        cases maskJ : mask j
        · have switched : (switchNetwork G mask).negative j i := by simpa [switchNetwork, maskJ, maskI] using edge
          simpa [switchState, maskJ] using out.2 j switched
        · have switched : (switchNetwork G mask).positive j i := by simpa [switchNetwork, maskJ, maskI] using edge
          simpa [switchState, maskJ] using out.1 j switched
    · intro out
      constructor
      · intro j edge
        cases maskJ : mask j
        · simpa [switchState, maskJ] using out.1 j (by simpa [switchNetwork, maskJ, maskI] using edge)
        · simpa [switchState, maskJ] using out.2 j (by simpa [switchNetwork, maskJ, maskI] using edge)
      · intro j edge
        cases maskJ : mask j
        · simpa [switchState, maskJ] using out.2 j (by simpa [switchNetwork, maskJ, maskI] using edge)
        · simpa [switchState, maskJ] using out.1 j (by simpa [switchNetwork, maskJ, maskI] using edge)
  | true =>
    obtain ⟨j, negative, row⟩ := switchedUnary i maskI
    have switched := switch_unary_row G mask i j negative row
    rw [unary_row_output _ _ _ _ _ switched, switchState, maskI]
    rw [unary_row_output G x i j negative row]
    cases negative <;> cases maskJ : mask j <;> simp [unaryLiteral, switchState, maskJ]

/-- Complementation preserves the set of fixed points via its inverse. -/
theorem switch_fixed_iff (G : Network V) (mask : V → Bool)
    (switchedUnary : ∀ i, mask i = true → ∃ j negative, UnaryRow G i j negative) (x : V → Prop) :
    fixed (switchNetwork G mask) (switchState mask x) ↔ fixed G x := by
  classical
  constructor
  · intro fixedSwitched i
    have eq := (switch_output G mask switchedUnary x i).symm.trans (fixedSwitched i)
    cases h : mask i <;> simp [switchState, h] at eq ⊢
    · exact eq
    · exact not_congr eq |> fun h => by simpa using h
  · intro fixedOriginal i
    rw [switch_output G mask switchedUnary x i]
    cases h : mask i <;> simp [switchState, h, fixedOriginal i]

/-- Flipping a single source commutes with the switching mask. -/
theorem switch_flip (mask : V → Bool) (x : V → Prop) (j : V) :
    switchState mask (flip x j) = flip (switchState mask x) j := by
  classical
  funext k
  by_cases eq : k = j
  · subst k
    cases h : mask j <;> simp [switchState, flip, h]
  · cases h : mask k <;> simp [switchState, flip, eq, h]

def SignedDerivative (G : Network V) (x : V → Prop) (j i : V) (negative : Bool) : Prop :=
  if negative then DerivativeNegative G x j i else DerivativePositive G x j i

/-- Switching changes the sign of a derivative exactly when it complements
    one endpoint but not the other. -/
theorem switch_signed_derivative (G : Network V) (mask : V → Bool)
    (switchedUnary : ∀ i, mask i = true → ∃ j negative, UnaryRow G i j negative)
    (x : V → Prop) (j i : V) (negative : Bool) :
    SignedDerivative G x j i negative ↔
      SignedDerivative (switchNetwork G mask) (switchState mask x) j i
        ((negative ^^ mask j) ^^ mask i) := by
  classical
  have first := switch_output G mask switchedUnary x i
  have second := switch_output G mask switchedUnary (flip x j) i
  rw [switch_flip mask x j] at second
  cases negative <;> cases maskJ : mask j <;> cases maskI : mask i <;>
    simp [SignedDerivative, DerivativePositive, DerivativeNegative, maskJ, maskI, switchState, first, second]
  all_goals
    constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by simpa using not_congr a, by simpa using not_congr b⟩

/-- Complementing either endpoint switches the sign of a path, while the
    internal vertex contributions cancel in pairs. -/
theorem switch_signed_walk (G : Network V) (mask : V → Bool)
    (switchedUnary : ∀ i, mask i = true → ∃ j negative, UnaryRow G i j negative)
    (x : V → Prop) {u v : V} {parity : Bool}
    (walk : SignedWalk (DerivativePositive G x) (DerivativeNegative G x) u v parity) :
    SignedWalk (DerivativePositive (switchNetwork G mask) (switchState mask x))
      (DerivativeNegative (switchNetwork G mask) (switchState mask x)) u v
      ((parity ^^ mask u) ^^ mask v) := by
  induction walk with
  | nil u => cases h : mask u <;> simpa [h] using
      (SignedWalk.nil u : SignedWalk (DerivativePositive (switchNetwork G mask) (switchState mask x))
        (DerivativeNegative (switchNetwork G mask) (switchState mask x)) u u false)
  | @pos a b c parity edge tail ih =>
    have switched := (switch_signed_derivative G mask switchedUnary x a b false).mp edge
    cases ha : mask a <;> cases hb : mask b
    · have path := SignedWalk.pos (show DerivativePositive _ _ a b from by simpa [SignedDerivative, ha, hb] using switched) ih
      cases parity <;> cases hc : mask c <;> simpa [ha, hb, hc] using path
    · have path := SignedWalk.neg (show DerivativeNegative _ _ a b from by simpa [SignedDerivative, ha, hb] using switched) ih
      cases parity <;> cases hc : mask c <;> simpa [ha, hb, hc] using path
    · have path := SignedWalk.neg (show DerivativeNegative _ _ a b from by simpa [SignedDerivative, ha, hb] using switched) ih
      cases parity <;> cases hc : mask c <;> simpa [ha, hb, hc] using path
    · have path := SignedWalk.pos (show DerivativePositive _ _ a b from by simpa [SignedDerivative, ha, hb] using switched) ih
      cases parity <;> cases hc : mask c <;> simpa [ha, hb, hc] using path
  | @neg a b c parity edge tail ih =>
    have switched := (switch_signed_derivative G mask switchedUnary x a b true).mp edge
    cases ha : mask a <;> cases hb : mask b
    · have path := SignedWalk.neg (show DerivativeNegative _ _ a b from by simpa [SignedDerivative, ha, hb] using switched) ih
      cases parity <;> cases hc : mask c <;> simpa [ha, hb, hc] using path
    · have path := SignedWalk.pos (show DerivativePositive _ _ a b from by simpa [SignedDerivative, ha, hb] using switched) ih
      cases parity <;> cases hc : mask c <;> simpa [ha, hb, hc] using path
    · have path := SignedWalk.pos (show DerivativePositive _ _ a b from by simpa [SignedDerivative, ha, hb] using switched) ih
      cases parity <;> cases hc : mask c <;> simpa [ha, hb, hc] using path
    · have path := SignedWalk.neg (show DerivativeNegative _ _ a b from by simpa [SignedDerivative, ha, hb] using switched) ih
      cases parity <;> cases hc : mask c <;> simpa [ha, hb, hc] using path

theorem switch_network_involutive (G : Network V) (mask : V → Bool) :
    switchNetwork (switchNetwork G mask) mask = G := by
  cases G with
  | mk positive negative =>
    unfold switchNetwork
    congr <;> funext j i <;> cases h : mask j ^^ mask i <;> simp [h]

/-- Switching unary coordinates preserves absence of negative local cycles. -/
theorem switch_no_negative_cycle (G : Network V) (mask : V → Bool)
    (switchedUnary : ∀ i, mask i = true → ∃ j negative, UnaryRow G i j negative)
    (noCycle : NoDerivativeNegativeCycle G) : NoDerivativeNegativeCycle (switchNetwork G mask) := by
  intro x start vertices distinct cycle
  have switchedUnary' : ∀ i, mask i = true → ∃ j negative, UnaryRow (switchNetwork G mask) i j negative := by
    intro i switched
    obtain ⟨j, negative, row⟩ := switchedUnary i switched
    exact ⟨j, _, switch_unary_row G mask i j negative row⟩
  have lifted := switch_signed_walk (switchNetwork G mask) mask switchedUnary' x cycle.unmarked
  rw [switch_network_involutive G mask] at lifted
  have odd : ((true ^^ mask start) ^^ mask start) = true := by cases mask start <;> rfl
  rw [odd] at lifted
  obtain ⟨u, sources, unique, negative⟩ := negative_walk_has_simple_cycle lifted
  exact noCycle (switchState mask x) u sources unique negative

#print axioms switch_output
#print axioms switch_fixed_iff
#print axioms switch_no_negative_cycle

end AndNet
