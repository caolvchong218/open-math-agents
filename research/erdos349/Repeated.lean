import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

namespace Erdos349

noncomputable def a (n : ℕ) : ℤ := ⌊(3/2:ℝ)^n⌋

/-- The rounding defect belongs to four consecutive integers. -/
theorem defect_bound (n : ℕ) : -1 ≤ 2*a (n+1) - 3*a n ∧ 2*a (n+1) - 3*a n ≤ 2 := by
  have lo (j : ℕ) : (a j:ℝ) ≤ (3/2:ℝ)^j := Int.floor_le _
  have hi (j : ℕ) : (3/2:ℝ)^j < (a j:ℝ) + 1 := Int.lt_floor_add_one _
  have he := pow_succ (3/2:ℝ) n
  have h₁ : (-2:ℝ) < 2*(a (n+1):ℝ) - 3*(a n:ℝ) := by linarith [lo n, hi (n+1)]
  have h₂ : 2*(a (n+1):ℝ) - 3*(a n:ℝ) < 3 := by linarith [hi n, lo (n+1)]
  have h₁' : -2 < 2*a (n+1) - 3*a n := by exact_mod_cast h₁
  have h₂' : 2*a (n+1) - 3*a n < 3 := by exact_mod_cast h₂
  omega

/-- Matching residues at two successive positions force equal rounding defects. -/
theorem equal_defects (n m : ℕ) (h₀ : a n % 4 = a m % 4)
    (h₁ : a (n+1) % 4 = a (m+1) % 4) :
    2*a (n+1) - 3*a n = 2*a (m+1) - 3*a m := by
  have hn := defect_bound n
  have hm := defect_bound m
  omega

/-- A repeated block of length r+1 forces two fractional parts to be close. -/
theorem repeated_lt (n m r : ℕ) (h : ∀ j ≤ r, a (n+j) % 4 = a (m+j) % 4) :
    |(3/2:ℝ)^m - (3/2:ℝ)^n - ((a m:ℝ) - a n)| < (2/3:ℝ)^r := by
  induction r generalizing n m with
  | zero =>
    have lo (j : ℕ) : (a j:ℝ) ≤ (3/2:ℝ)^j := Int.floor_le _
    have hi (j : ℕ) : (3/2:ℝ)^j < (a j:ℝ) + 1 := Int.lt_floor_add_one _
    rw [pow_zero, abs_lt]
    constructor <;> linarith [lo n,lo m,hi n,hi m]
  | succ r ih =>
    have he := equal_defects n m (h 0 (by omega)) (h 1 (by omega))
    have he' : 2*(a (n+1):ℝ) - 3*a n = 2*(a (m+1):ℝ) - 3*a m := by exact_mod_cast he
    have hb := ih (n+1) (m+1) (by
      intro j hj
      simpa only [Nat.add_assoc] using h (1+j) (by omega))
    rw [abs_lt, pow_succ, pow_succ] at hb
    rw [abs_lt, pow_succ]
    constructor <;> linarith [hb.1,hb.2]

theorem repeated (n m r : ℕ) (h : ∀ j ≤ r, a (n+j) % 4 = a (m+j) % 4) :
    |(3/2:ℝ)^m - (3/2:ℝ)^n - ((a m:ℝ) - a n)| ≤ (2/3:ℝ)^r :=
  (repeated_lt n m r h).le

/-- Every additional shared residue forces another factor of two in the
difference between the initial integer parts. -/
theorem repeated_dvd (n m r : ℕ) (h : ∀ j ≤ r, a (n+j) % 4 = a (m+j) % 4) :
    (2:ℤ)^(r+2) ∣ a m - a n := by
  induction r generalizing n m with
  | zero =>
    have hh : a n % 4 = a m % 4 := h 0 le_rfl
    change (4:ℤ) ∣ a m - a n
    omega
  | succ r ih =>
    have he := equal_defects n m (h 0 (by omega)) (h 1 (by omega))
    have he' : 3*(a m - a n) = 2*(a (m+1) - a (n+1)) := by omega
    have hb := ih (n+1) (m+1) (by
      intro j hj
      simpa only [Nat.add_assoc] using h (1+j) (by omega))
    have hc : IsCoprime (2:ℤ) 3 := ⟨-1,1,by norm_num⟩
    apply hc.pow_left.dvd_of_dvd_mul_left
    rw [he', show r+1+2 = (r+2)+1 by omega, pow_succ']
    exact mul_dvd_mul_left 2 hb

#print axioms repeated
#print axioms repeated_dvd
end Erdos349
