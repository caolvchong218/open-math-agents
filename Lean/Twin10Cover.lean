import Twin10Lucas

namespace Twin10

def Success (n : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ Nat.Prime ((5 ^ n - k) * 5 ^ n - 1) ∧
    Nat.Prime ((5 ^ n - k) * 5 ^ n + 1)

/-- One pair covers a whole interval of exponents. -/
theorem cover {lo N c : ℕ}
    (small : c*5^N < 5^(lo+lo))
    (left : Nat.Prime (c*5^N - 1)) (right : Nat.Prime (c*5^N + 1))
    {n : ℕ} (hl : lo ≤ n) (hr : n ≤ N) : Success n := by
  let a := c*5^(N-n)
  have e : a*5^n = c*5^N := by
    unfold a
    rw [mul_assoc, ←pow_add,Nat.sub_add_cancel hr]
  have low : a < 5^n := by
    have le : 5^(lo+lo) ≤ (5:ℕ)^(n+n) :=
      Nat.pow_le_pow_right (by decide) (Nat.add_le_add hl hl)
    have bound := small.trans_le le
    rw [pow_add, ←e] at bound
    exact lt_of_mul_lt_mul_right bound (Nat.zero_le _)
  refine ⟨5^n-a, Nat.sub_pos_of_lt low, ?_⟩
  rw [Nat.sub_sub_self low.le, e]
  exact ⟨left,right⟩

theorem from_checks (lo k c x y : ℕ)
    (small : c*5^(k+1) < 5^(lo+lo))
    (large : 5 ≤ c*5^(k+1) - 1) (size : c*5^(k+1) + 1 < (5^(k+1)-1)^2)
    (left : check (c*5^(k+1)-1) x k = true)
    (right : check (c*5^(k+1)+1) y k = true)
    {n : ℕ} (hl : lo ≤ n) (hr : n ≤ k+1) : Success n := by
  have m : 5 ∣ c*5^(k+1) := by
    rw [pow_succ,←mul_assoc]
    exact dvd_mul_left _ _
  exact cover small (prime large (by omega) (by omega) left)
    (prime (by omega) (by omega) size right) hl hr

end Twin10
#print axioms Twin10.from_checks
