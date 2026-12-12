import Mathlib.Tactic.Linarith

namespace Erdos68Certificate

/-- A fraction strictly between two Farey neighbours has denominator at least
the sum of the neighbours' denominators. Reducedness is not required. -/
theorem denominator_ge_sum
    (a b c d p q : ℕ)
    (hdet : b * c = a * d + 1)
    (hleft : a * q < p * b)
    (hright : p * d < c * q) :
    b + d ≤ q := by
  have hl : a * q + 1 ≤ p * b := hleft
  have hr : p * d + 1 ≤ c * q := hright
  have hl' := Nat.mul_le_mul_right d hl
  have hr' := Nat.mul_le_mul_right b hr
  have hd := congrArg (fun x : ℕ => x * q) hdet
  nlinarith

/-- Integer inequalities at enclosing endpoints suffice. This is the finite
arithmetic theorem used by the generated certificate. -/
theorem denominator_ge_sum_of_enclosure
    (a b c d p q lower upper scale : ℕ)
    (hscale : 0 < scale) (hb : 0 < b) (hd : 0 < d)
    (hdet : b * c = a * d + 1)
    (hleft : a * scale ≤ lower * b)
    (hright : upper * d ≤ c * scale)
    (hp : lower * q < p * scale)
    (hq : p * scale < upper * q) :
    b + d ≤ q := by
  apply denominator_ge_sum a b c d p q hdet
  · have h1 := Nat.mul_le_mul_right q hleft
    have h2 := Nat.mul_lt_mul_of_pos_right hp hb
    nlinarith
  · have h1 := Nat.mul_le_mul_right q hright
    have h2 := Nat.mul_lt_mul_of_pos_right hq hd
    nlinarith

end Erdos68Certificate
