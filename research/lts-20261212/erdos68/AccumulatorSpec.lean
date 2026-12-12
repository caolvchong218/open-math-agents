import Enclosure

namespace Erdos68AccumulatorSpec

def accumulate (D : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n + 1 =>
    let previous := accumulate D n
    let factorial := (n + 2) * previous.1
    (factorial, previous.2 + D / (factorial - 1))

theorem accumulate_spec (D n : ℕ) :
    accumulate D n = ((n + 1).factorial, Erdos68Certificate.lowerBound D n) := by
  induction n with
  | zero => simp [accumulate, Erdos68Certificate.lowerBound]
  | succ n ih =>
      simp [accumulate, ih, Erdos68Certificate.lowerBound,
        Finset.sum_range_succ, Nat.factorial_succ, Nat.add_assoc]

theorem factorial_spec (D n : ℕ) :
    (accumulate D n).1 = (n + 1).factorial := by
  rw [accumulate_spec]

theorem lower_spec (D n : ℕ) :
    (accumulate D n).2 = Erdos68Certificate.lowerBound D n := by
  rw [accumulate_spec]

def accumulateUpper (D n : ℕ) : ℕ :=
  (accumulate D n).2 + n +
    (2 * D) / ((n + 2) * (accumulate D n).1 - 1) + 1

theorem upper_spec (D n : ℕ) :
    accumulateUpper D n = Erdos68Certificate.upperBound D n := by
  rw [accumulateUpper, factorial_spec, lower_spec]
  simp only [Erdos68Certificate.upperBound, Nat.factorial_succ]

end Erdos68AccumulatorSpec
#print axioms Erdos68AccumulatorSpec.accumulate_spec
#print axioms Erdos68AccumulatorSpec.upper_spec
