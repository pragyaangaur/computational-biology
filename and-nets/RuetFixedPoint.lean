module

public import Std

public section

namespace AndNet

/-- Ruet's twelve-coordinate network consists of four negative-feedback
    coordinates and two positive auxiliary coordinates for each of them. -/
theorem ruet_no_fixed_point
    (x0 x1 x2 x3 a0 b0 a1 b1 a2 b2 a3 b3 : Bool)
    (h0 : x0 = (!x2 && !b2 && !a3))
    (h1 : x1 = (!a0 && !x3 && !b3))
    (h2 : x2 = (!x0 && !b0 && !a1))
    (h3 : x3 = (!x1 && !b1 && !a2))
    (ha0 : a0 = (x0 && b0)) (hb0 : b0 = x0)
    (ha1 : a1 = (x1 && b1)) (hb1 : b1 = x1)
    (ha2 : a2 = (x2 && b2)) (hb2 : b2 = x2)
    (ha3 : a3 = (x3 && b3)) (hb3 : b3 = x3) : False := by
  subst b0; subst b1; subst b2; subst b3
  subst a0; subst a1; subst a2; subst a3
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;>
    simp only [Bool.and_true, Bool.and_false,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false] at *

#print axioms ruet_no_fixed_point

end AndNet
