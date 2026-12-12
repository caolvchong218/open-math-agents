import Constants

namespace Dyadic539Audit

def denominator (y s : ℝ) : ℝ := (2-y)*(4-y)*((2-y)^2-s*y)

theorem denominator_bounds (y s : ℝ)
    (hy0 : 0 ≤ y) (hy : y ≤ 1/2) (hs0 : 0 ≤ s) (hs : s ≤ 1) :
    8 ≤ denominator y s ∧ denominator y s ≤ 32 ∧
      32-denominator y s ≤ 64*y := by
  have hsy0 : 0 ≤ s*y := mul_nonneg hs0 hy0
  have hsy : s*y ≤ 1/2 := (mul_le_mul_of_nonneg_right hs hy0).trans (by simpa using hy)
  have hP0 : 0 ≤ 2-y := by linarith
  have hQ0 : 0 ≤ 4-y := by linarith
  have hRlo : (7:ℝ)/4 ≤ (2-y)^2-s*y := by
    nlinarith [sq_nonneg (y-(1:ℝ)/2)]
  have hRhi : (2-y)^2-s*y ≤ (4:ℝ) := by
    nlinarith [mul_nonneg hy0 (show 0 ≤ 1/2-y by linarith)]
  have hR0 : 0 ≤ (2-y)^2-s*y := by linarith
  have hPQlo : (21:ℝ)/4 ≤ (2-y)*(4-y) := by
    nlinarith [sq_nonneg (y-(1:ℝ)/2)]
  have hPQhi : (2-y)*(4-y) ≤ (8:ℝ) := by
    nlinarith [mul_nonneg hy0 (show 0 ≤ 1/2-y by linarith)]
  have hPQ0 : 0 ≤ (2-y)*(4-y) := mul_nonneg hP0 hQ0
  have hLower := mul_le_mul hPQlo hRlo (by norm_num : (0:ℝ) ≤ 7/4) hPQ0
  have hUpper := mul_le_mul hPQhi hRhi hR0 (by norm_num : (0:ℝ) ≤ 8)
  have hDlo : 8 ≤ denominator y s := by
    unfold denominator
    nlinarith
  have hDhi : denominator y s ≤ 32 := by
    unfold denominator
    nlinarith
  have hProduct : (10+s)*y ≤ (11:ℝ)/2 := by nlinarith
  have hBracket : 0 ≤ 36+6*s-(10+s)*y+y^2 := by
    nlinarith [sq_nonneg y]
  have hFirst : 0 ≤ y*(8-8*s) := mul_nonneg hy0 (by linarith)
  have hSecond : 0 ≤ y^2*(36+6*s-(10+s)*y+y^2) :=
    mul_nonneg (sq_nonneg y) hBracket
  have hDefect : 32-denominator y s ≤ 64*y := by
    unfold denominator
    nlinarith
  exact ⟨hDlo,hDhi,hDefect⟩

theorem coefficient_bounds (y s : ℝ)
    (hy0 : 0 ≤ y) (hy : y ≤ 1/2) (hs0 : 0 ≤ s) (hs : s ≤ 1) :
    (1:ℝ)/32 ≤ 1/denominator y s ∧
      1/denominator y s ≤ (1:ℝ)/8 ∧
      1/denominator y s-(1:ℝ)/32 ≤ y/4 := by
  obtain ⟨hlo,hhi,hdef⟩ := denominator_bounds y s hy0 hy hs0 hs
  have hp : 0 < denominator y s := by linarith
  have hmul : 0 ≤ y*(denominator y s-8) := mul_nonneg hy0 (by linarith)
  constructor
  · apply (le_div_iff₀ hp).mpr
    nlinarith
  constructor
  · apply (div_le_iff₀ hp).mpr
    nlinarith
  · have h : 1/denominator y s ≤ y/4+(1:ℝ)/32 := by
      apply (div_le_iff₀ hp).mpr
      nlinarith
    linarith

theorem coefficient_identity (y s : ℝ) (hy0 : 0 ≤ y) (hy : y ≤ 1/2) :
    1 / ((1-y)*(2-y)^2*(4-y)*(1+(1-s)/(1-y)+s*2/(2-y))) =
      1 / denominator y s := by
  have h1 : 1-y ≠ 0 := by linarith
  have h2 : 2-y ≠ 0 := by linarith
  congr 1
  unfold denominator
  field_simp
  <;> ring

theorem stronger_error_budget_exact (h : ℕ) :
    (∑ j ∈ Finset.range h, (2*(j:ℝ)+3)/(48*2^(j+1))) =
      (5:ℝ)/48 - (2*(h:ℝ)+5)/(48*2^h) := by
  induction h with
  | zero => norm_num
  | succ h ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rw [pow_succ]
    field_simp
    <;> ring

theorem stronger_local_error_bound (A H l c y j : ℝ)
    (hA0 : 0 ≤ A) (hA : A ≤ (j-1)/32)
    (hH0 : 0 ≤ H) (hH : H ≤ 1/4) (hy : 0 ≤ y)
    (hl0 : 0 ≤ 1-l) (hl : 1-l ≤ 4*y/3)
    (hc0 : 0 ≤ c-1/32) (hc : c-1/32 ≤ y/4) :
    |l*A+c*H-A-H/32| ≤ y*(2*j+1)/48 := by
  have hLoss0 : 0 ≤ (1-l)*A := mul_nonneg hl0 hA0
  have hGain0 : 0 ≤ (c-1/32)*H := mul_nonneg hc0 hH0
  have hLoss := mul_le_mul hl hA hA0 (show 0 ≤ 4*y/3 by positivity)
  have hGain := mul_le_mul hc hH hH0 (show 0 ≤ y/4 by positivity)
  rw [abs_le]
  constructor <;> nlinarith

end Dyadic539Audit
