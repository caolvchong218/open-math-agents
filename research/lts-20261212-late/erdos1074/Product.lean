import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos1074Partial

/-- The product expansion modulo m^2, with an explicit integral remainder. -/
theorem product_expansion (m : ℤ) (ks : List ℤ) :
    ∃ t : ℤ, (ks.map (fun k => 1 + m * k)).prod =
      1 + m * ks.sum + m ^ 2 * t := by
  induction ks with
  | nil => exact ⟨0, by simp⟩
  | cons k ks ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + k * ks.sum + m * k * t, ?_⟩
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [ht]
    ring

/-- A necessary cofactor congruence when every factor is 1 modulo m. -/
theorem cofactor_sum_divisible (m : ℤ) (ks : List ℤ) (hm : m ≠ 0)
    (hprod : m ^ 2 ∣ (ks.map (fun k => 1 + m * k)).prod - 1) :
    m ∣ ks.sum := by
  obtain ⟨t, ht⟩ := product_expansion m ks
  obtain ⟨u, hu⟩ := hprod
  refine ⟨u - t, ?_⟩
  apply mul_left_cancel₀ hm
  nlinarith [hu, ht]

theorem affine_sum (m : ℤ) (ks : List ℤ) :
    (ks.map (fun k => 1 + m * k)).sum = ks.length + m * ks.sum := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one, ih]
    ring

/-- For a positive total cofactor, the same congruence gives a lower bound on
the sum of all factors, counted with multiplicity. -/
theorem factor_list_sum_bound (m : ℤ) (ks : List ℤ) (hm : 0 < m)
    (hs : 0 < ks.sum)
    (hprod : m ^ 2 ∣ (ks.map (fun k => 1 + m * k)).prod - 1) :
    m ^ 2 + ks.length ≤ (ks.map (fun k => 1 + m * k)).sum := by
  have hd := cofactor_sum_divisible m ks (ne_of_gt hm) hprod
  have hle : m ≤ ks.sum := Int.le_of_dvd hs hd
  have hmul := mul_le_mul_of_nonneg_left hle hm.le
  rw [affine_sum]
  nlinarith

end Erdos1074Partial

#print axioms Erdos1074Partial.cofactor_sum_divisible
#print axioms Erdos1074Partial.factor_list_sum_bound
