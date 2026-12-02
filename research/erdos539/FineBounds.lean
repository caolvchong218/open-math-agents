import FineBridge
import FineUpper

/-! The order of the logarithmic correction in Erdős problem 539. -/
namespace Erdos539
open Filter Asymptotics

theorem fine_bounds : ∀ᶠ n : ℕ in atTop,
    Real.sqrt (n:ℝ) * Real.exp (Real.sqrt (Real.log n)/9) ≤
      (cofactorThreshold n : ℝ) ∧
    (cofactorThreshold n : ℝ) ≤ Real.sqrt (n:ℝ) *
      Real.exp ((9/4:ℝ) * Real.sqrt (Real.log n)) := by
  filter_upwards [FineBridge.lower, sharp_log_upper, eventually_ge_atTop (1:ℕ)] with n lo up hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hq : 0 < (cofactorThreshold n : ℝ) := lt_of_lt_of_le (by positivity) lo
  refine ⟨lo, ?_⟩
  rw [← Real.log_sqrt hn'.le] at up
  simpa only [Real.exp_log hq, Real.exp_add, Real.exp_log (Real.sqrt_pos.2 hn')] using
    (Real.exp_le_exp.mpr up)

theorem fine_log_correction :
    (fun n : ℕ => Real.log ((cofactorThreshold n : ℝ) / Real.sqrt n))
    =Θ[atTop] (fun n : ℕ => Real.sqrt (Real.log n)) := by
  have h : ∀ᶠ n : ℕ in atTop,
      Real.sqrt (Real.log n) / 9 ≤ Real.log ((cofactorThreshold n : ℝ) / Real.sqrt n) ∧
      Real.log ((cofactorThreshold n : ℝ) / Real.sqrt n) ≤ (9/4:ℝ) * Real.sqrt (Real.log n) := by
    filter_upwards [FineGrowth.eventual_lower FineBridge.bridge, sharp_log_upper, FineBridge.lower,
      eventually_ge_atTop (1:ℕ)] with n lo up pos hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hq : 0 < (cofactorThreshold n : ℝ) := lt_of_lt_of_le (by positivity) pos
    rw [Real.log_div hq.ne' (Real.sqrt_pos.2 hn').ne', Real.log_sqrt hn'.le]
    constructor <;> linarith
  constructor
  · refine IsBigO.of_bound (9/4:ℝ) ?_
    filter_upwards [h] with n hn
    have := Real.sqrt_nonneg (Real.log (n:ℝ))
    simp only [Real.norm_eq_abs, abs_of_nonneg this,
      abs_of_nonneg (show 0 ≤ Real.log ((cofactorThreshold n : ℝ)/Real.sqrt n) by linarith [hn.1])]
    exact hn.2
  · refine IsBigO.of_bound 9 ?_
    filter_upwards [h] with n hn
    have := Real.sqrt_nonneg (Real.log (n:ℝ))
    simp only [Real.norm_eq_abs, abs_of_nonneg this,
      abs_of_nonneg (show 0 ≤ Real.log ((cofactorThreshold n : ℝ)/Real.sqrt n) by linarith [hn.1])]
    linarith [hn.1]
end Erdos539
#print axioms Erdos539.fine_bounds
#print axioms Erdos539.fine_log_correction

