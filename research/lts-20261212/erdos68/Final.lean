import AccumulatorSpec
import ComputeExtra
import WitnessExtra

namespace Erdos68Certificate

lemma accumulator_agrees (D n : ℕ) :
    Erdos68AccumulatorSpec.accumulate D n = Erdos68Compute.accumulate D n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Erdos68AccumulatorSpec.accumulate, Erdos68Compute.accumulate, ih]

theorem certified_lower :
    lowerBound Erdos68Witness.scale 17397 = Erdos68Witness.lower := by
  rw [← Erdos68AccumulatorSpec.lower_spec, accumulator_agrees]
  exact Erdos68Compute.computed_lower

set_option maxRecDepth 100000 in
theorem certified_upper :
    upperBound Erdos68Witness.scale 17397 = Erdos68Witness.upper := by
  rw [← Erdos68AccumulatorSpec.upper_spec]
  unfold Erdos68AccumulatorSpec.accumulateUpper
  rw [accumulator_agrees, Erdos68Compute.computed_lower]
  rw [Erdos68Compute.tail_quotient_zero, Nat.add_zero]
  simpa only [Nat.add_assoc] using Erdos68Witness.upper_width.symm

/-- A complete kernel-checked finite restriction on every rational representation
of the original Erdos 68 infinite series. This does not prove irrationality. -/
theorem denominator_at_least_two_pow (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hS : (∑' n : ℕ, 1 / ((n + 2).factorial - 1 : ℝ)) = (p : ℝ) / q) :
    2 ^ 109993 ≤ q := by
  have hleft : Erdos68Witness.a * Erdos68Witness.scale ≤
      lowerBound Erdos68Witness.scale 17397 * Erdos68Witness.b := by
    rw [certified_lower]
    exact Erdos68Witness.lower_endpoint
  have hright : upperBound Erdos68Witness.scale 17397 * Erdos68Witness.d ≤
      Erdos68Witness.c * Erdos68Witness.scale := by
    rw [certified_upper]
    exact Erdos68Witness.upper_endpoint
  have hbound := integer_denominator_from_certificate
    Erdos68Witness.scale 17397 Erdos68Witness.a Erdos68Witness.b
    Erdos68Witness.c Erdos68Witness.d q p Erdos68Witness.scale_pos
    Erdos68Witness.left_den_pos Erdos68Witness.right_den_pos hq
    Erdos68Witness.determinant hleft hright
    (by simpa only [total, term] using hS)
  rw [← Erdos68Witness.binary_value]
  exact Erdos68Witness.denominator_bound.trans hbound

end Erdos68Certificate

#print axioms Erdos68Certificate.denominator_at_least_two_pow
