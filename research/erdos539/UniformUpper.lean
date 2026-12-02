/-
SPDX-License-Identifier: Apache-2.0
The image equality below is from Erdos539/FC.lean, copyright 2026 Kenta Kitamura.
The new argument optimizes the number of construction iterations as a function of n.
-/
import Erdos539.Main
import FormalConjectures.ErdosProblems.«539»
import Mathlib

open Filter
open scoped Finset Topology
namespace Erdos539

private theorem cofactorImage_eq_quotientSet (A : Finset ℕ) :
    (A ×ˢ A).image (fun (a, b) ↦ a / a.gcd b) = quotientSet A := by
  classical
  ext q
  rw [quotientSet]
  constructor
  · intro hq
    rw [Finset.mem_image] at hq
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hq
    rw [Finset.mem_product] at hab
    exact Finset.mem_image2.2 ⟨a, hab.1, b, hab.2, rfl⟩
  · intro hq
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_image2.1 hq
    rw [Finset.mem_image]
    exact ⟨(a, b), by simp [ha, hb], rfl⟩


private theorem threshold_le (n : ℕ) : cofactorThreshold n ≤ erdosH n := by
  classical
  obtain ⟨A, _, hc, hq⟩ := erdosH_spec n
  unfold cofactorThreshold
  refine csSup_le ⟨0, fun _ _ => Nat.zero_le _⟩ ?_
  intro m hm
  have h := hm A hc
  rw [cofactorImage_eq_quotientSet] at h
  exact h.trans hq

private lemma scale (x : ℝ) (hx : 1 ≤ x) :
    ∃ k, x ≤ (iterA k : ℝ) ∧ (iterA k : ℝ) ≤ 3*x := by
  obtain ⟨N,hN⟩ := exists_nat_gt x
  have hN' : x ≤ (iterA N : ℝ) := hN.le.trans (by
    exact_mod_cast (Nat.le_succ N).trans (iterA_ge_succ N))
  suffices ∀ n, x ≤ (iterA n : ℝ) → ∃ k, x ≤ (iterA k : ℝ) ∧ (iterA k : ℝ) ≤ 3*x from
    this N hN'
  intro n
  induction n with
  | zero => intro h; exact ⟨0, h, by simp [iterA]; linarith⟩
  | succ n ih =>
    intro h
    by_cases hx' : x ≤ (iterA n : ℝ)
    · exact ih hx'
    · refine ⟨n+1, h, ?_⟩
      simp only [iterA, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      linarith

theorem upper_at (n : ℕ) (hn : 1 ≤ n) (hl : 1 ≤ Real.log (n:ℝ)) :
    Real.log (cofactorThreshold n : ℝ) ≤ Real.log (n : ℝ) / 2 +
      100 * Real.sqrt (Real.log (n:ℝ)) := by
  let x := Real.sqrt (Real.log (n:ℝ))
  have hx0 := Real.sqrt_nonneg (Real.log (n:ℝ))
  have hx2 : x^2 = Real.log (n:ℝ) := Real.sq_sqrt (by linarith)
  have hx : 1 ≤ x := by change 0 ≤ x at hx0; nlinarith
  by_cases hh : cofactorThreshold n = 0
  · simp only [hh, Nat.cast_zero, Real.log_zero]
    positivity
  have hh' : 0 < (cofactorThreshold n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hh
  have ht : Real.log (cofactorThreshold n : ℝ) ≤ Real.log (erdosH n : ℝ) :=
    Real.log_le_log hh' (by exact_mod_cast threshold_le n)
  obtain ⟨k,ha,hb⟩ := scale x hx
  have hab : iterB k ≤ iterA k := by
    have := iterA_add_one_eq_two_iterB k
    have := iterA_pos k
    omega
  have hb' : (iterB k : ℝ) ≤ 3*x := (show (iterB k : ℝ) ≤ iterA k by exact_mod_cast hab).trans hb
  have hdiv : Real.log (n:ℝ) / (2 * (iterA k : ℝ)) ≤ x := by
    apply (div_le_iff₀ (by linarith)).2
    nlinarith
  have hl27 : Real.log (27:ℝ) ≤ 26 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 27 by norm_num)]
  have hl2 : Real.log (2:ℝ) ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hC : Real.log (iterConstBound k : ℝ) ≤ 78*x := by
    rw [log_iterConstBound, ← iterB_eq_pow]
    have hb1 : ((iterB k - 1 : ℕ) : ℝ) ≤ iterB k := by exact_mod_cast Nat.sub_le (iterB k) 1
    have := mul_le_mul_of_nonneg_left hl27 (show (0:ℝ) ≤ (iterB k-1:ℕ) by positivity)
    linarith
  have := mul_le_mul_of_nonneg_left hl2 (show (0:ℝ) ≤ iterB k by positivity)
  have hup := erdosH_log_upper_half_error k n hn
  change _ ≤ _ + 100*x
  linarith

theorem stretched_log_upper : ∀ᶠ n : ℕ in atTop,
    Real.log (cofactorThreshold n : ℝ) ≤ Real.log (n : ℝ) / 2 +
      100 * Real.sqrt (Real.log (n:ℝ)) := by
  have h : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ), h.eventually (eventually_ge_atTop (1:ℝ))] with n hn hl
  exact upper_at n hn hl

end Erdos539
#print axioms Erdos539.stretched_log_upper
