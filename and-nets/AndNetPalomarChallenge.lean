module

public import Std

@[expose] public section

namespace AndNet

structure Network (V : Type) where
  positive : V → V → Prop
  negative : V → V → Prop

def output (G : Network V) (x : V → Prop) (i : V) : Prop :=
  (∀ j, G.positive j i → x j) ∧ (∀ j, G.negative j i → ¬ x j)

def fixed (G : Network V) (x : V → Prop) : Prop :=
  ∀ i, output G x i ↔ x i

def positiveLocal (G : Network V) (x : V → Prop) (j i : V) : Prop :=
  G.positive j i ∧ (∀ k, k ≠ j → G.positive k i → x k) ∧
    (∀ k, k ≠ j → G.negative k i → ¬ x k)

def negativeLocal (G : Network V) (x : V → Prop) (j i : V) : Prop :=
  G.negative j i ∧ (∀ k, k ≠ j → G.positive k i → x k) ∧
    (∀ k, k ≠ j → G.negative k i → ¬ x k)

/-- Literal requirements imposed by activating a family of directed edges. -/
def requiredPositive (G : Network V) (arcs : V → V → Prop) (k : V) : Prop :=
  ∃ j i, arcs j i ∧ k ≠ j ∧ G.positive k i

def requiredNegative (G : Network V) (arcs : V → V → Prop) (k : V) : Prop :=
  ∃ j i, arcs j i ∧ k ≠ j ∧ G.negative k i

noncomputable def flip (x : V → Prop) (j : V) : V → Prop := by
  classical
  exact fun k => if k = j then ¬ x k else x k

def DerivativePositive (G : Network V) (x : V → Prop) (j i : V) : Prop :=
  (output G x i ↔ x j) ∧ (output G (flip x j) i ↔ ¬ x j)

def DerivativeNegative (G : Network V) (x : V → Prop) (j i : V) : Prop :=
  (output G x i ↔ ¬ x j) ∧ (output G (flip x j) i ↔ x j)

inductive MarkedWalk (positive negative : V → V → Prop) : V → V → List V → Bool → Prop where
  | nil (u : V) : MarkedWalk positive negative u u [] false
  | pos {u v w : V} {vertices : List V} {parity : Bool} : positive u v →
      MarkedWalk positive negative v w vertices parity → MarkedWalk positive negative u w (u :: vertices) parity
  | neg {u v w : V} {vertices : List V} {parity : Bool} : negative u v →
      MarkedWalk positive negative v w vertices parity → MarkedWalk positive negative u w (u :: vertices) (!parity)

def NoNegativeCycle (G : Network V) : Prop :=
  ∀ (x : V → Prop) (start : V) (vertices : List V), vertices.Nodup →
    ¬ MarkedWalk (positiveLocal G x) (negativeLocal G x) start start vertices true

def NoDerivativeNegativeCycle (G : Network V) : Prop :=
  ∀ (x : V → Prop) (start : V) (vertices : List V), vertices.Nodup →
    ¬ MarkedWalk (DerivativePositive G x) (DerivativeNegative G x) start start vertices true

inductive Reach (edge : V → V → Prop) : V → V → Prop where
  | refl (v : V) : Reach edge v v
  | cons {u v w : V} : edge u v → Reach edge v w → Reach edge u w

def acyclic (edge : V → V → Prop) : Prop :=
  ∀ u v, edge u v → ¬ Reach edge v u

def ZeroFacesFixed (G : Network V) : Prop :=
  ∀ S : V → Prop, (∃ i, S i) → ∃ x : V → Prop,
    (∀ i, S i → ¬ x i) ∧ (∀ i, ¬ S i → (output G x i ↔ x i))

structure FixedRange (n : Nat) : Type where
  sound : ∀ m, m ≤ n → ∀ G : Network (Fin m), NoDerivativeNegativeCycle G → ∃ x, fixed G x

def FixedPointCounterexample (n : Nat) : Prop :=
  ∃ G : Network (Fin n), NoDerivativeNegativeCycle G ∧ ∀ x, ¬ fixed G x

def IsMinimumCounterexampleDimension (n : Nat) : Prop :=
  FixedPointCounterexample n ∧ ∀ m, FixedPointCounterexample m → n ≤ m

theorem simultaneous_localization_iff (G : Network V) (arcs : V → V → Prop)
    (present : ∀ j i, arcs j i → G.positive j i ∨ G.negative j i) :
    (∃ x : V → Prop, ∀ j i, arcs j i → positiveLocal G x j i ∨ negativeLocal G x j i) ↔
    ¬ ∃ k, requiredPositive G arcs k ∧ requiredNegative G arcs k := by
  sorry

theorem zero_faces_of_smaller_fixed (G : Network V) (noCycle : NoDerivativeNegativeCycle G)
    (smaller : ∀ S : V → Prop, (∃ i, S i) → ∀ H : Network {j : V // ¬ S j},
      NoDerivativeNegativeCycle H → ∃ x, fixed H x) : ZeroFacesFixed G := by
  sorry

theorem positive_acyclic (G : Network V) (faceFixed : ZeroFacesFixed G)
    (noFixed : ∀ x, ¬ fixed G x) : acyclic G.positive := by
  sorry

theorem positive_closure_of_no_negative_cycle (G : Network V) (v j i : V)
    (faceFixed : ZeroFacesFixed G) (noFixed : ∀ x, ¬ fixed G x)
    (noCycle : NoNegativeCycle G)
    (source : Reach G.positive j v) (target : Reach G.positive i v) :
    ¬ G.negative j i := by
  sorry

theorem ruet_counterexample : FixedPointCounterexample 12 := by
  sorry

/-- The full certificate replay supplies the lower-range evidence separately. -/
theorem ruet_is_minimum_of_range (lower : FixedRange 11) : IsMinimumCounterexampleDimension 12 := by
  sorry

end AndNet
