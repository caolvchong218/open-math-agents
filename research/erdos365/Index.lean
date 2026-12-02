import Mathlib.NumberTheory.Pell
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-! Passage from the Pell radicand 4D to 4D³. -/
namespace PowerPairIndex
open Pell
variable {D : ℕ}

private theorem sq (a : Solution₁ (4*(D:ℤ))) :
    (a.x : ZMod D)^2 = 1 := by
  rw [← Int.cast_pow, a.prop_x]
  simp

theorem xy_pow (a : Solution₁ (4*(D:ℤ))) (j : ℕ) :
    ((a^j).x : ZMod D) * ((a^j).y : ZMod D) = (j : ZMod D) * a.x * a.y := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Solution₁.x_mul, Solution₁.y_mul]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      Nat.cast_succ, mul_zero, zero_mul, add_zero]
    linear_combination ih + (a.x : ZMod D)*(a.y : ZMod D) * sq (a^j) +
      ((a^j).x : ZMod D)*((a^j).y : ZMod D) * sq a

private theorem cancel (a : Solution₁ (4*(D:ℤ))) (w : ZMod D) :
    (a.x : ZMod D)*w = 0 ↔ w = 0 := by
  constructor
  · intro h
    linear_combination (a.x : ZMod D) * h - w * sq a
  · intro h
    rw [h, mul_zero]

theorem index_dvd (a : Solution₁ (4*(D:ℤ))) (j : ℕ) :
    (D:ℤ) ∣ (a^j).y ↔ (D:ℤ) ∣ (j:ℤ)*a.y := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.cast_mul, Int.cast_natCast, ← cancel (a^j), xy_pow,
    mul_comm (j : ZMod D), mul_assoc, cancel]

end PowerPairIndex
#print axioms PowerPairIndex.index_dvd
