import Uniform
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Prime.Basic

open Finset
namespace MacMahonCoverage

/-- Indices of selected values in the finite value window (B, 16(B+1)^2]. -/
def boundedTailIndices (A : ℕ → ℕ) (B : ℕ) : Finset ℕ :=
  (range (16*(B+1)^2)).filter fun i => B < A i ∧ A i ≤ 16*(B+1)^2

/-- The modulus-uniform witness theorem forces the gcd of this finite window to be one. -/
theorem finite_window_gcd_one (A : ℕ → ℕ)
    (hA : ∀ i, i+1 ≤ A i) (hcovers : Covers A) (B : ℕ) :
    (boundedTailIndices A B).gcd A = 1 := by
  by_contra hn
  obtain ⟨p,hp,hpdvd⟩ := Nat.exists_prime_and_dvd hn
  obtain ⟨i,hBi,hiN,hndi⟩ := uniform_nondivisor_after_bound A hA hcovers p B hp.two_le
  have hiRange : i < 16*(B+1)^2 := by have := hA i; omega
  have hi : i ∈ boundedTailIndices A B :=
    mem_filter.mpr ⟨mem_range.mpr hiRange,hBi,hiN⟩
  exact hndi (dvd_trans hpdvd (Finset.gcd_dvd hi))

theorem greedy_finite_window_gcd_one (A : ℕ → ℕ) (hA : Greedy A) (B : ℕ) :
    (boundedTailIndices A B).gcd A = 1 :=
  finite_window_gcd_one A (greedy_value_lower A hA) (greedy_covers A hA) B

end MacMahonCoverage

#print axioms MacMahonCoverage.finite_window_gcd_one
#print axioms MacMahonCoverage.greedy_finite_window_gcd_one
