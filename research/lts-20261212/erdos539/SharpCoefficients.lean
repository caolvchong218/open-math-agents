import Coefficients

namespace Dyadic539Audit

theorem sixth_coefficient_bound (y s : ℝ)
    (hy0 : 0 ≤ y) (hy : y ≤ 1/2) (hs0 : 0 ≤ s) (hs : s ≤ 1) :
    1/denominator y s-(1:ℝ)/32 ≤ y/6 := by
  obtain ⟨hlo,_,_⟩ := denominator_bounds y s hy0 hy hs0 hs
  have hp : 0 < denominator y s := by linarith
  have hhalf : 0 ≤ 1-2*y := by linarith
  have h2 : 0 ≤ 2-y := by linarith
  have h4 : 0 ≤ 4-y := by linarith
  have hremain : 0 ≤ 1-s := by linarith
  have hPositive : 0 ≤ (1-s)*y*(2-y)*(4-y) := by positivity
  have hIdentity : denominator y s-(1-y)*(2-y)*(4-y)^2 =
      (1-s)*y*(2-y)*(4-y) := by unfold denominator; ring
  have hCompare : (1-y)*(2-y)*(4-y)^2 ≤ denominator y s := by linarith
  have hQ : 0 ≤ 320*(1-2*y)^4+1662*y*(1-2*y)^3+
      2931*y^2*(1-2*y)^2+1847*y^3*(1-2*y)+162*y^4 := by positivity
  have hPolynomial : 0 ≤ (3+16*y)*((1-y)*(2-y)*(4-y)^2)-96 := by
    have heq : (3+16*y)*((1-y)*(2-y)*(4-y)^2)-96 =
        y*(320*(1-2*y)^4+1662*y*(1-2*y)^3+
          2931*y^2*(1-2*y)^2+1847*y^3*(1-2*y)+162*y^4) := by ring
    rw [heq]
    exact mul_nonneg hy0 hQ
  have hMultiply := mul_le_mul_of_nonneg_left hCompare (show 0 ≤ 3+16*y by linarith)
  have hResult : 1/denominator y s ≤ y/6+(1:ℝ)/32 := by
    apply (div_le_iff₀ hp).mpr
    nlinarith
  linarith

theorem twelfth_error_budget_exact (h : ℕ) :
    (∑ j ∈ Finset.range h, ((j:ℝ)+1)/(24*2^(j+1))) =
      (1:ℝ)/12 - ((h:ℝ)+2)/(24*2^h) := by
  induction h with
  | zero => norm_num
  | succ h ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rw [pow_succ]
    field_simp
    <;> ring

theorem twelfth_local_error_bound (A H l c y j : ℝ)
    (hA0 : 0 ≤ A) (hA : A ≤ (j-1)/32)
    (hH0 : 0 ≤ H) (hH : H ≤ 1/4) (hy : 0 ≤ y)
    (hl0 : 0 ≤ 1-l) (hl : 1-l ≤ 4*y/3)
    (hc0 : 0 ≤ c-1/32) (hc : c-1/32 ≤ y/6) :
    |l*A+c*H-A-H/32| ≤ y*j/24 := by
  have hLoss0 : 0 ≤ (1-l)*A := mul_nonneg hl0 hA0
  have hGain0 : 0 ≤ (c-1/32)*H := mul_nonneg hc0 hH0
  have hLoss := mul_le_mul hl hA hA0 (show 0 ≤ 4*y/3 by positivity)
  have hGain := mul_le_mul hc hH hH0 (show 0 ≤ y/6 by positivity)
  rw [abs_le]
  constructor <;> nlinarith

theorem twelfth_accumulated_error (A q : ℕ → ℝ) (h : ℕ) (hA0 : A 0 = 0)
    (hstep : ∀ j < h, |A (j+1)-A j-q j| ≤ ((j:ℝ)+1)/(24*2^(j+1))) :
    |A h - ∑ j ∈ Finset.range h, q j| ≤
      (1:ℝ)/12 - ((h:ℝ)+2)/(24*2^h) := by
  have aux : ∀ n ≤ h, |A n - ∑ j ∈ Finset.range n, q j| ≤
      ∑ j ∈ Finset.range n, ((j:ℝ)+1)/(24*2^(j+1)) := by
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
        _ ≤ (∑ j ∈ Finset.range n, ((j:ℝ)+1)/(24*2^(j+1))) +
              ((n:ℝ)+1)/(24*2^(n+1)) := add_le_add (ih hn') (hstep n hnh)
  simpa only [twelfth_error_budget_exact] using aux h le_rfl

end Dyadic539Audit
