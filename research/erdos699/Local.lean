import Mathlib.Data.Nat.Choose.Factorization

/-! Local prime-power restrictions for Erdős 699, from Kummer's theorem. -/

namespace Erdos699

theorem mod_add_of_not_dvd_choose {n k p : ℕ} (hp : p.Prime)
    (hk : k ≤ n) (h : ¬p ∣ n.choose k) (a : ℕ) :
    k % p^a + (n-k) % p^a = n % p^a := by
  by_cases ha : a = 0
  · simp [ha, Nat.mod_one]
  let b := Nat.log p n + a + 1
  have hz := Nat.factorization_choose (b := b) hp hk (by dsimp [b]; omega)
  rw [Nat.factorization_eq_zero_of_not_dvd h] at hz
  have hc : k % p^a + (n-k) % p^a < p^a := by
    by_contra! hbad
    have ha' : a ∈ (Finset.Ico 1 b).filter
        (fun i => p^i ≤ k % p^i + (n-k) % p^i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by dsimp [b]; omega), hbad⟩
    have hpos := Finset.card_pos.mpr ⟨a,ha'⟩
    omega
  have he := Nat.add_mod k (n-k) (p^a)
  rw [Nat.add_sub_of_le hk, Nat.mod_eq_of_lt hc] at he
  omega

theorem mod_le_of_not_dvd_choose {n k p : ℕ} (hp : p.Prime)
    (hk : k ≤ n) (h : ¬p ∣ n.choose k) (a : ℕ) :
    k % p^a ≤ n % p^a := by
  rw [← mod_add_of_not_dvd_choose hp hk h a]
  exact Nat.le_add_right _ _

/-- The local implication requires only that the prime power exceed i. -/
theorem local_of_pow_large {n i j p r a : ℕ} (hp : p.Prime) (hi : i < p^a)
    (hr : r < i) (hin : i ≤ n) (hjn : j ≤ n) (hd : p^a ∣ n-r)
    (hex : ¬p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    j % p^a ≤ r := by
  have he := Nat.add_mod (n-r) r (p^a)
  rw [Nat.sub_add_cancel (hr.le.trans hin), Nat.mod_eq_zero_of_dvd hd,
      zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (hr.trans hi)] at he
  have hpi : p ∣ n.choose i := by
    by_contra hh
    have h := mod_le_of_not_dvd_choose hp hin hh a
    rw [Nat.mod_eq_of_lt hi, he] at h
    omega
  have hpj : ¬p ∣ n.choose j := fun hh => hex (Nat.dvd_gcd hpi hh)
  exact (mod_le_of_not_dvd_choose hp hjn hpj a).trans_eq he

/-- In a strict exception every prime power dividing n-r with prime > i
forces j to lie in one of just r+1 residue classes. -/
theorem strict_exception_local {n i j p r a : ℕ} (hp : p.Prime) (hi : i < p)
    (hr : r < i) (hij : i ≤ j) (hjn : j ≤ n) (hd : p^a ∣ n-r)
    (hex : ¬p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    j % p^a ≤ r := by
  cases a with
  | zero => simp [Nat.mod_one]
  | succ a =>
    have hp' : p ≤ p^(a+1) := by
      rw [pow_succ]
      exact Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)
    exact local_of_pow_large hp (hi.trans_le hp') hr (hij.trans hjn) hjn hd hex

/-- For central exceptions, n-r has no prime factor above i when r<i is odd. -/
theorem central_odd_smooth {n i j p r : ℕ} (hij : i ≤ j) (hcen : j+j = n)
    (hr : r < i) (ho : r % 2 = 1) (hp : p.Prime) (hd : p ∣ n-r)
    (hex : ∀ t : ℕ, t.Prime → i < t → ¬t ∣ Nat.gcd (n.choose i) (n.choose j)) :
    p ≤ i := by
  by_contra! hi
  have he := Nat.add_mod (n-r) r p
  rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_zero_of_dvd hd,
      zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (hr.trans hi)] at he
  have hpi : p ∣ n.choose i := by
    by_contra hh
    have h := mod_le_of_not_dvd_choose hp (by omega : i ≤ n) hh 1
    rw [pow_one, Nat.mod_eq_of_lt hi, he] at h
    omega
  have hpj : ¬p ∣ n.choose j := fun hh => hex p hp hi (Nat.dvd_gcd hpi hh)
  have h := mod_add_of_not_dvd_choose hp (by omega : j ≤ n) hpj 1
  rw [pow_one, he, show n-j = j by omega] at h
  omega

theorem central_at_three {n j : ℕ} (hij : 3 ≤ j) (hcen : j+j = n)
    (hex : ∀ t : ℕ, t.Prime → 3 < t → ¬t ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    ∃ k : ℕ, n = 3^k + 1 := by
  have h := Nat.eq_prime_pow_of_unique_prime_dvd (n := n-1) (p := 3) (by omega) (by
    intro p hp hd
    have hle := central_odd_smooth (r := 1) hij hcen (by decide) (by decide) hp hd hex
    have hge := hp.two_le
    by_contra hh
    have : p = 2 := by omega
    subst p
    omega)
  exact ⟨(n-1).primeFactorsList.length, by omega⟩

end Erdos699

