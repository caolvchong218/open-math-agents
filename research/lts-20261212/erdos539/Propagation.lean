import Constants

namespace Dyadic539Audit

theorem propagation_defect (y z S : ℝ) (hy0 : 0 ≤ y) (hy : y ≤ 1/2)
    (hz : 1 ≤ z) (hzS : z ≤ S) (hS : S ≤ 1/(1-y)) :
    0 ≤ 1-4/((1+z)*(1+S)) ∧
      1-4/((1+z)*(1+S)) ≤ 4*y/3 := by
  have h1 : 0 < 1-y := by linarith
  have hS1 : 1 ≤ S := le_trans hz hzS
  have hpos : 0 < (1+z)*(1+S) := by positivity
  have hprod : 0 ≤ (z-1)*(S-1) := mul_nonneg (by linarith) (by linarith)
  have hmin : 4 ≤ (1+z)*(1+S) := by nlinarith
  have hUpper : 4/((1+z)*(1+S)) ≤ 1 := by
    apply (div_le_iff₀ hpos).mpr
    nlinarith
  have hP : 0 ≤ 1+1/(1-y) := by positivity
  have hmax : (1+z)*(1+S) ≤ (1+1/(1-y))^2 := by
    have := mul_le_mul (show 1+z ≤ 1+1/(1-y) by linarith)
      (show 1+S ≤ 1+1/(1-y) by linarith) (show 0 ≤ 1+S by linarith) hP
    simpa only [pow_two] using this
  have hR : 0 ≤ 1-4*y/3 := by linarith
  have hshape : (1-4*y/3)*(1+1/(1-y))^2 ≤ 4 := by
    have heq : 1+1/(1-y) = (2-y)/(1-y) := by
      field_simp
      <;> ring
    rw [heq,div_pow,← mul_div_assoc]
    apply (div_le_iff₀ (sq_pos_of_pos h1)).mpr
    have hpoly : 0 ≤ 4-7*y+4*y^2 := by nlinarith [sq_nonneg y]
    have := mul_nonneg hy0 hpoly
    nlinarith
  have hmaxR := mul_le_mul_of_nonneg_left hmax hR
  have hLower : 1-4*y/3 ≤ 4/((1+z)*(1+S)) := by
    apply (le_div_iff₀ hpos).mpr
    nlinarith
  constructor <;> linarith

end Dyadic539Audit
