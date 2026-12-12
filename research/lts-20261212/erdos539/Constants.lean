import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace Dyadic539Audit

noncomputable def g (z : ℝ) : ℝ := z / (1 + z)

theorem interpolation_gap (a b s : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    g ((1-s)*a+s*b) - ((1-s)*g a+s*g b) =
      s*(1-s)*(a-b)^2 / ((1+a)*(1+b)*(1+((1-s)*a+s*b))) := by
  have hsa : 0 ≤ 1-s := sub_nonneg.mpr hs1
  have hz : 0 ≤ (1-s)*a+s*b := by positivity
  have hA : 1+a ≠ 0 := by linarith
  have hB : 1+b ≠ 0 := by linarith
  have hZ : 1+((1-s)*a+s*b) ≠ 0 := by linarith
  unfold g
  field_simp
  <;> ring

theorem orbit_quadratic_left (x : ℝ) :
    2*(x*(1-x))+(2*x)*(1-2*x) ≤ (2:ℝ)/3 := by
  nlinarith [sq_nonneg (x-(1:ℝ)/3)]

theorem orbit_quadratic_right (x : ℝ) :
    2*(x*(1-x))+(2*x-1)*(2-2*x) ≤ (2:ℝ)/3 := by
  nlinarith [sq_nonneg (x-(2:ℝ)/3)]

theorem error_budget_exact (h : ℕ) :
    (∑ j ∈ Finset.range h, ((j:ℝ)+3)/(24*2^(j+1))) =
      (1:ℝ)/6 - ((h:ℝ)+4)/(24*2^h) := by
  induction h with
  | zero => norm_num
  | succ h ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rw [pow_succ]
    field_simp
    <;> ring

theorem error_budget_bound (h : ℕ) :
    (∑ j ∈ Finset.range h, ((j:ℝ)+3)/(24*2^(j+1))) ≤ (1:ℝ)/6 := by
  rw [error_budget_exact]
  have : 0 ≤ ((h:ℝ)+4)/(24*2^h) := by positivity
  linarith

theorem local_error_bound (A H l c y j : ℝ)
    (hA0 : 0 ≤ A) (hA : A ≤ (j-1)/32)
    (hH0 : 0 ≤ H) (hH : H ≤ 1/4) (hy : 0 ≤ y)
    (hl0 : 0 ≤ 1-l) (hl : 1-l ≤ 4*y/3)
    (hc0 : 0 ≤ c-1/32) (hc : c-1/32 ≤ y/2) :
    |l*A+c*H-A-H/32| ≤ y*(j+2)/24 := by
  have hLoss0 : 0 ≤ (1-l)*A := mul_nonneg hl0 hA0
  have hGain0 : 0 ≤ (c-1/32)*H := mul_nonneg hc0 hH0
  have hLoss := mul_le_mul hl hA hA0 (show 0 ≤ 4*y/3 by positivity)
  have hGain := mul_le_mul hc hH hH0 (show 0 ≤ y/2 by positivity)
  rw [abs_le]
  constructor <;> nlinarith

theorem accumulated_error (A q : ℕ → ℝ) (h : ℕ) (hA0 : A 0 = 0)
    (hstep : ∀ j < h, |A (j+1)-A j-q j| ≤ ((j:ℝ)+3)/(24*2^(j+1))) :
    |A h - ∑ j ∈ Finset.range h, q j| ≤
      (1:ℝ)/6 - ((h:ℝ)+4)/(24*2^h) := by
  have aux : ∀ n ≤ h, |A n - ∑ j ∈ Finset.range n, q j| ≤
      ∑ j ∈ Finset.range n, ((j:ℝ)+3)/(24*2^(j+1)) := by
    intro n
    induction n with
    | zero => simp [hA0]
    | succ n ih =>
      intro hn
      have hn' : n ≤ h := Nat.le_trans (Nat.le_succ n) hn
      have hnh : n < h := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      calc
        |A (n+1) - ((∑ j ∈ Finset.range n, q j) + q n)| =
            |(A n - ∑ j ∈ Finset.range n, q j) + (A (n+1)-A n-q n)| := by
              congr 1
              ring
        _ ≤ |A n - ∑ j ∈ Finset.range n, q j| + |A (n+1)-A n-q n| := abs_add_le _ _
        _ ≤ (∑ j ∈ Finset.range n, ((j:ℝ)+3)/(24*2^(j+1))) +
              ((n:ℝ)+3)/(24*2^(n+1)) := add_le_add (ih hn') (hstep n hnh)
  simpa only [error_budget_exact] using aux h le_rfl

end Dyadic539Audit
