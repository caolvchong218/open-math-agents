import Mathlib

namespace Fixed539
noncomputable section

lemma scale_ceil (x : ℝ) (hx : 0 ≤ x) :
    ∃ j : ℕ, 0 < j ∧ Real.exp x ≤ (j:ℝ) ∧ (j:ℝ) ≤ 2*Real.exp x := by
  refine ⟨⌈Real.exp x⌉₊, Nat.ceil_pos.mpr (Real.exp_pos _), Nat.le_ceil _, ?_⟩
  have h := Nat.ceil_lt_add_one (Real.exp_pos x).le
  have h' := Real.one_le_exp_iff.mpr hx
  linarith

theorem fixed_scale {x a b : ℝ} (hx : 0 ≤ x) (hs : 1 ≤ a+b) :
    ∃ (y : ℝ) (j : ℕ), 0 ≤ y ∧ 0 < j ∧
    Real.exp x ≤ (j:ℝ) * Real.exp y * Real.exp y ∧
    (j:ℝ) * Real.exp y * Real.exp y ≤ 2 * Real.exp x ∧
    (j:ℝ) * Real.exp y ≤ 2 * Real.exp ((a+b)/(1+a+b)*x) ∧
    Real.exp (a*y) * Real.exp (b*y) = Real.exp ((a+b)/(1+a+b)*x) := by
  let y := x / (1+a+b)
  have hb : 0 < 1+a+b := by linarith
  have hy : 0 ≤ y := div_nonneg hx hb.le
  have hxy : (1+a+b)*y=x := by
    dsimp [y]
    exact mul_div_cancel₀ _ hb.ne'
  have hxy' : (a+b)*y=(a+b)/(1+a+b)*x := by dsimp [y]; ring
  obtain ⟨j,hj,lo,up⟩ := scale_ceil ((a+b-1)*y) (mul_nonneg (by linarith) hy)
  have id1 : Real.exp ((a+b-1)*y)*Real.exp y*Real.exp y = Real.exp x := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    nlinarith only [hxy]
  have id2 : Real.exp ((a+b-1)*y)*Real.exp y = Real.exp ((a+b)/(1+a+b)*x) := by
    rw [← Real.exp_add, ← hxy']
    congr 1
    ring
  refine ⟨y, j, hy, hj, ?_, ?_, ?_, ?_⟩
  · rw [← id1]; gcongr
  · rw [← id1, ← mul_assoc, ← mul_assoc]; gcongr
  · rw [← id2, ← mul_assoc]; gcongr
  · rw [← Real.exp_add, ← hxy', add_mul]

theorem counts {a b j c e g h x y r s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hj : 0 ≤ j)
    (hc : 0 ≤ c) (he : 0 ≤ e) (hg : 0 ≤ g) (hh : 0 ≤ h)
    (hc' : c ≤ a*Real.exp (r*y)) (he' : e ≤ b*Real.exp (s*y))
    (hg' : g ≤ a*Real.exp y) (hh' : h ≤ b*Real.exp y)
    (hu : j*Real.exp y*Real.exp y ≤ 2*Real.exp x)
    (hu' : j*Real.exp y ≤ 2*Real.exp ((r+s)/(1+r+s)*x))
    (hv : Real.exp (r*y)*Real.exp (s*y)=Real.exp ((r+s)/(1+r+s)*x)) :
    c*e+j*(g+h) ≤ (4*a*b+2*(a+b))*Real.exp ((r+s)/(1+r+s)*x) ∧
    2*j*g*h ≤ (4*a*b+2*(a+b))*Real.exp x := by
  have hab : 0 ≤ a*b := mul_nonneg ha hb
  have hab' : 0 ≤ a+b := add_nonneg ha hb
  constructor
  · calc
      _ ≤ (a*Real.exp (r*y))*(b*Real.exp (s*y)) + j*(a*Real.exp y+b*Real.exp y) := by gcongr
      _ = a*b*(Real.exp (r*y)*Real.exp (s*y)) + (a+b)*(j*Real.exp y) := by ring
      _ ≤ a*b*Real.exp ((r+s)/(1+r+s)*x) + (a+b)*(2*Real.exp ((r+s)/(1+r+s)*x)) := by
        rw [hv]; gcongr
      _ ≤ _ := by nlinarith only [mul_nonneg hab (Real.exp_pos ((r+s)/(1+r+s)*x)).le]
  · calc
      _ ≤ 2*j*(a*Real.exp y)*(b*Real.exp y) := by gcongr
      _ = (2*a*b)*(j*Real.exp y*Real.exp y) := by ring
      _ ≤ (2*a*b)*(2*Real.exp x) := by gcongr
      _ ≤ _ := by nlinarith only [mul_nonneg hab' (Real.exp_pos x).le]
end
end Fixed539
