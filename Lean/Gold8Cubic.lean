import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- A third-degree lower sieve for the tail of OEIS A005843.
This proves a sufficient condition, not a uniform estimate. -/
namespace Gold8
open Finset

def count (q : ℕ) := ((range (q+1)).filter fun r =>
  Nat.Prime r ∧ r^2 ≤ q ∧ r ∣ q).card

theorem count_pos {q : ℕ} (h : 2 ≤ q) (bad : ¬ Nat.Prime q) : 1 ≤ count q := by
  have hle := Nat.le_of_dvd (show 0 < q by omega) (Nat.minFac_dvd q)
  apply card_pos.mpr
  exact ⟨q.minFac,mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.minFac_prime (by omega),
    Nat.minFac_sq_le_self (by omega) bad, Nat.minFac_dvd q⟩⟩

def weight (a k : ℤ) := (1-k)*((k-a)*(k-a-1))

theorem nonpos (a k : ℤ) (hk : 1 ≤ k) : weight a k ≤ 0 := by
  unfold weight
  apply mul_nonpos_of_nonpos_of_nonneg (by omega)
  rcases le_or_gt k a with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

/-- The sieve weight is determined by three factorial moments plus the count. -/
theorem cubic (a k : ℤ) :
    weight a k = a*(a+1)*(1-k) + (2*a-1)*k*(k-1) - k*(k-1)*(k-2) := by
  unfold weight
  ring

def score (n : ℕ) (a : ℤ) :=
  ∑ p ∈ (range (n+1)).filter Nat.Prime, weight a (count (2*n-p))

theorem pair {n : ℕ} {a : ℤ} (hn : 51 < n) (good : 0 < score n a) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = 2*n := by
  by_contra missing
  apply (not_lt.mpr (show score n a ≤ 0 from ?_)) good
  apply sum_nonpos
  intro p hp
  obtain ⟨h,hp'⟩ := mem_filter.mp hp
  have le := mem_range.mp h
  apply nonpos
  have bad : ¬ Nat.Prime (2*n-p) := fun prime => missing ⟨p,2*n-p,hp',prime,by omega⟩
  have := count_pos (by omega) bad
  omega

/-- Cubic weights cannot separate these two histograms. The first vector
comes from an external sieve at n=7000003. Only the algebraic identity
and obstruction below, not the large empirical counts, are kernel checked. -/
def P (a b c d x : ℝ) := a + b*x + c*x^2 + d*x^3

theorem obstruction (a b c d : ℝ) (h : ∀ i : ℕ, 1 ≤ i → P a b c d i ≤ 0) :
    39058*P a b c d 0 + 136361*P a b c d 1 + 138188*P a b c d 2 +
    76568*P a b c d 3 + 63434*P a b c d 4 + 21480*P a b c d 5 +
    1553*P a b c d 6 + 7*P a b c d 7 ≤ 0 := by
  have eq : 39058*P a b c d 0 + 136361*P a b c d 1 + 138188*P a b c d 2 +
      76568*P a b c d 3 + 63434*P a b c d 4 + 21480*P a b c d 5 +
      1553*P a b c d 6 + 7*P a b c d 7 =
      264831*P a b c d 1 + 13307*P a b c d 2 +
      72545*P a b c d 3 + 125966*P a b c d 4 := by unfold P; ring
  rw [eq]
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at h1 h2 h3 h4
  linarith only [h1,h2,h3,h4]

end Gold8
#print axioms Gold8.obstruction
#print axioms Gold8.cubic
#print axioms Gold8.pair
