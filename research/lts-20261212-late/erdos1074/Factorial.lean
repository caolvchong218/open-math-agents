import Product
import Mathlib.Data.Nat.Factorial.Basic

namespace Erdos1074Partial

/-- Specialization of the product congruence to an explicit factorization of m!+1.
For a non-EHS m, its prime factors all have this form; the density question remains. -/
theorem factorial_cofactor_sum_divisible
    (m : ℕ) (ks : List ℤ) (hm : 0 < m)
    (hF : m ^ 2 ∣ m.factorial)
    (hp : (ks.map (fun k => 1 + (m : ℤ) * k)).prod = (m.factorial : ℤ) + 1) :
    (m : ℤ) ∣ ks.sum := by
  apply cofactor_sum_divisible (m : ℤ) ks (by exact_mod_cast Nat.ne_of_gt hm)
  rw [hp, add_sub_cancel_right]
  exact_mod_cast hF

theorem factorial_factor_list_sum_bound
    (m : ℕ) (ks : List ℤ) (hm : 0 < m) (hs : 0 < ks.sum)
    (hF : m ^ 2 ∣ m.factorial)
    (hp : (ks.map (fun k => 1 + (m : ℤ) * k)).prod = (m.factorial : ℤ) + 1) :
    (m : ℤ) ^ 2 + ks.length ≤ (ks.map (fun k => 1 + (m : ℤ) * k)).sum := by
  apply factor_list_sum_bound (m : ℤ) ks (by exact_mod_cast hm) hs
  rw [hp, add_sub_cancel_right]
  exact_mod_cast hF

end Erdos1074Partial

#print axioms Erdos1074Partial.factorial_cofactor_sum_divisible
#print axioms Erdos1074Partial.factorial_factor_list_sum_bound
