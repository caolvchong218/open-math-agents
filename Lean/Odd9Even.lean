import Odd9Lite

namespace Odd9
/-- No even index past the initial range can work, since the upper endpoint is even. -/
theorem exclude_even {n : ℕ} (hn : 2 ≤ n) (he : n % 2 = 0) :
    ¬ OMA.S_oeis_a124247.InSeq n := by
  have ev : 2 ∣ Nat.doubleFactorial n := by
    obtain ⟨m,rfl⟩ : ∃ m, n = m + 2 := ⟨n-2, by omega⟩
    rw [Nat.doubleFactorial_add_two]
    exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero he) _
  intro h
  have v := h.2.1.eq_one_or_self_of_dvd 2 (dvd_add ev (by decide : 2 ∣ 8))
  omega
end Odd9
#print axioms Odd9.exclude_even
