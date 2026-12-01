import OMAStatements.S_oeis_a336344
import Mathlib

namespace A336344Least

open OMA.S_oeis_a336344

/-- Exactly the witness predicate in the registered statement. -/
def Witness (n k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n^2) (k^2) = 2 * cfLen n k

private lemma step (a b : ℕ) (hb : 0 < b) : cfLen a b = cfLen b (a % b) + 1 := by
  cases b with
  | zero => omega
  | succ b => rw [cfLen]

private lemma one (a : ℕ) : cfLen a 1 = 1 := by
  rw [step _ _ (by decide), Nat.mod_one, cfLen]

/-- The congruence gives lengths 2 and 4 for every odd denominator at least 3. -/
theorem odd_witness (k u n : ℕ) (hk : k = 2*u+1) (hu : 1 ≤ u) (hn : k ≤ n)
    (h : n ≡ 1+k*u [MOD k^2]) : Witness n k := by
  have hk1 : 1 < k := by omega
  have hmod : n % k = 1 := by
    have e := h.of_dvd (show k ∣ k^2 by simp [pow_two])
    have e' : 1+k*u ≡ 1 [MOD k] := by simp [Nat.ModEq]
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hk1] using e.trans e'
  let R := 1+k*(2*u)
  have hR : R < k^2 := by dsimp [R]; nlinarith [hk]
  have hsq : n^2 % k^2 = R := by
    have eq : (1+k*u)^2 = R+k^2*u^2 := by dsimp [R]; ring
    have hh := h.pow 2
    change n^2 % k^2 = (1+k*u)^2 % k^2 at hh
    rw [hh, eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hR]
  have hdiff : k^2 = (2*u)+R := by dsimp [R]; nlinarith [hk]
  have hrem : k^2 % R = 2*u := by
    rw [hdiff, Nat.add_mod_right, Nat.mod_eq_of_lt]; dsimp [R]; nlinarith [hk]
  have hr2 : R % (2*u) = 1 := by
    dsimp [R]; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]; omega
  refine ⟨by omega, hn, ?_, ?_⟩
  · rw [Nat.gcd_comm n k, Nat.gcd_rec, hmod]; simp
  · rw [step (n^2) (k^2) (by positivity), hsq, step (k^2) R (by dsimp [R]; omega),
        hrem, step R (2*u) (by omega), hr2, one,
        step n k (by omega), hmod, one]

/-- Every odd prime occurs as the least witness arbitrarily far out in each prescribed even
residue class modulo a positive power of two. -/
theorem prime_least_witness (p d a B : ℕ) (hp : p.Prime) (hodd : p ≠ 2)
    (ha : Even a) :
    ∃ n, B ≤ n ∧ n ≡ a [MOD 2^(d+1)] ∧ Witness n p ∧
      ∀ k, k < p → ¬ Witness n k := by
  classical
  obtain ⟨u, hu⟩ := hp.odd_of_ne_two hodd
  have hu1 : 1 ≤ u := by have := hp.two_le; omega
  have hp3 : 2 < p := by omega
  let S := (Finset.range (p+1)).filter Nat.Prime
  let e (q : ℕ) := if q=2 then d+1 else if q=p then 2 else 1
  let m (q : ℕ) := q^(e q)
  let r (q : ℕ) := if q=2 then a else if q=p then 1+p*u else 0
  have mem {q : ℕ} : q ∈ S ↔ q ≤ p ∧ q.Prime := by simp [S]
  have hmpos (q : ℕ) (hq : q ∈ S) : 0 < m q := pow_pos (mem.mp hq).2.pos _
  have hcop : Set.Pairwise (S : Set ℕ) (Function.onFun Nat.Coprime m) := by
    intro q hq t ht hqt
    exact Nat.coprime_pow_primes _ _ (mem.mp hq).2 (mem.mp ht).2 hqt
  obtain ⟨x, hx⟩ := Nat.chineseRemainderOfFinset r m S
    (fun q hq => (hmpos q hq).ne') hcop
  let M := ∏ q ∈ S, m q
  have hM : 0 < M := Finset.prod_pos hmpos
  let n := M*(B+p)+x
  have hlarge : B+p ≤ n := by
    have := Nat.mul_le_mul_right (B+p) (show 1 ≤ M by omega)
    dsimp [n]; omega
  have hn (q : ℕ) (hq : q ∈ S) : n ≡ r q [MOD m q] := by
    have hdiv : m q ∣ M := Finset.dvd_prod_of_mem m hq
    exact (Nat.ModEq.of_dvd hdiv (Nat.ModEq.modulus_mul_add : n ≡ x [MOD M])).trans (hx q hq)
  have h2 : n ≡ a [MOD 2^(d+1)] := by
    simpa [m, r, e] using hn 2 (mem.mpr ⟨by omega, Nat.prime_two⟩)
  have hres : n ≡ 1+p*u [MOD p^2] := by
    simpa [m, r, e, hodd] using hn p (mem.mpr ⟨le_rfl,hp⟩)
  refine ⟨n, by omega, h2, odd_witness p u n (by omega) hu1 (by omega) hres, ?_⟩
  intro k hkp hw
  obtain ⟨hk1, _, hg, hlen⟩ := hw
  by_cases hk : k=1
  · subst k; simp [one] at hlen
  · let q := k.minFac
    have hq : q.Prime := Nat.minFac_prime hk
    have hqk : q ∣ k := Nat.minFac_dvd k
    have hqp : q < p := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hqk) hkp
    have hqn : q ∣ n := by
      by_cases htwo : q=2
      · rw [htwo]
        have hmod := h2.of_dvd (show 2 ∣ 2^(d+1) by simp [pow_succ])
        exact Nat.modEq_zero_iff_dvd.mp (hmod.trans (even_iff_two_dvd.mp ha).modEq_zero_nat)
      · have hz := hn q (mem.mpr ⟨by omega, hq⟩)
        have hne : q ≠ p := by omega
        exact Nat.modEq_zero_iff_dvd.mp (by simpa [m,r,e,htwo,hne] using hz)
    have absurd_dvd := Nat.dvd_gcd hqn hqk
    rw [hg] at absurd_dvd
    exact hq.not_dvd_one absurd_dvd

end A336344Least

#print axioms A336344Least.prime_least_witness
