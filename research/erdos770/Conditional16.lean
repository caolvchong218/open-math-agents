/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
SPDX-License-Identifier: Apache-2.0

Parts of this file are derived from the following Lean reduction by @senamakel.
Left to Solve (https://lefttosolve.com), Erdős 770 (iii) R1.
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos770.erdos_770.parts.iii.R1.lean
Upstream Git blob cb271126cf2dfde53c07567f1d6c68aa0d82d86b.
The formal statement is imported from google-deepmind/formal-conjectures,
copyright The Formal Conjectures Authors, under the Apache License 2.0.

Changes in this version include a new elementary prime-size bound, a different
subgroup hypothesis, new small-parameter estimates and a revised binomial
estimate. Together they reduce the explicit constant in R1 from 420 to 16.
Distributed under the Apache License 2.0. See the accompanying LICENSE.
-/
import FormalConjectures.ErdosProblems.«770»
import Mathlib.FieldTheory.Finite.Basic

/-! # Erdős 770 (iii) with an explicit constant under a subgroup bound

The analytic input is Lamzouri, Li and Soundararajan, Theorem 1.1(2)
(https://arxiv.org/abs/1309.3595). It is an explicit premise in this file.
For a separate formalization of that result see https://github.com/senamakel/lls-grh.

The proof uses the prime-product count of @senamakel. A hypothetical exception
forces a large prime modulus already in the small-parameter regime. Thus the
argument needs no finite enumeration of prime moduli.
-/

namespace Erdos770Bridge
open Filter Finset Erdos770 Real

/-- No prime factor lies below the square of the logarithm. -/
def RoughModulus (m : ℕ) : Prop :=
  ∀ r : ℕ, Nat.Prime r → r ∣ m → (Real.log m) ^ 2 ≤ (r : ℝ)

/-- A prime with invertible residue outside a given subgroup. -/
def SmallWitness (m : ℕ) (G : Subgroup (ZMod m)ˣ) (r : ℕ) : Prop :=
  Nat.Prime r ∧ ∃ c : Nat.Coprime r m,
    ZMod.unitOfCoprime r c ∉ G ∧ (r : ℝ) ≤ (Real.log m) ^ 2

/-- The mathematical hypothesis from Theorem 1.1(2). -/
def LeastPrimeOutsideSubgroupRough : Prop :=
  ∀ m : ℕ, 3000 ≤ m → RoughModulus m →
    ∀ G : Subgroup (ZMod m)ˣ, G ≠ ⊤ → ∃ r, SmallWitness m G r

/- ## Elementary facts about `h` and the largest prime `p` with `p - 1 ∣ n` -/

lemma two_mem_P_set (n : ℕ) : 2 ∈ {m : ℕ | m.Prime ∧ m - 1 ∣ n} :=
  ⟨Nat.prime_two, by simp⟩

lemma P_set_bddAbove {n : ℕ} (hn : 1 ≤ n) : BddAbove {m : ℕ | m.Prime ∧ m - 1 ∣ n} :=
  ⟨n + 1, fun m hm => by have := Nat.le_of_dvd hn hm.2; omega⟩

lemma P_mem {n : ℕ} (hn : 1 ≤ n) :
    (sSup {m : ℕ | m.Prime ∧ m - 1 ∣ n}).Prime ∧ sSup {m : ℕ | m.Prime ∧ m - 1 ∣ n} - 1 ∣ n :=
  Nat.sSup_mem ⟨2, two_mem_P_set n⟩ (P_set_bddAbove hn)

lemma le_P {n m : ℕ} (hn : 1 ≤ n) (hm : m.Prime) (hd : m - 1 ∣ n) :
    m ≤ sSup {m : ℕ | m.Prime ∧ m - 1 ∣ n} :=
  le_csSup (P_set_bddAbove hn) ⟨hm, hd⟩

/-- `r ∣ aⁿ - 1` (natural subtraction) is `aⁿ = 1` in `ZMod r`, for `a ≥ 1`. -/
lemma dvd_pow_sub_one_iff {r a n : ℕ} (ha : 1 ≤ a) :
    r ∣ a ^ n - 1 ↔ (a : ZMod r) ^ n = 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ ha)]
  push_cast
  exact sub_eq_zero

lemma dvd_gcdUpTo_iff {d n M : ℕ} :
    d ∣ ((Finset.Icc 2 M).image fun i => (i ^ n - 1)).gcd id ↔
      ∀ i, 2 ≤ i → i ≤ M → d ∣ i ^ n - 1 := by
  constructor
  · intro hd i hi hiM
    exact hd.trans (Finset.gcd_dvd (Finset.mem_image_of_mem _ (Finset.mem_Icc.2 ⟨hi, hiM⟩)))
  · intro hd
    apply Finset.dvd_gcd
    intro b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb
    rw [Finset.mem_Icc] at hi
    exact hd i hi.1 hi.2

/-- `P n ≤ h n`: every `i` with `2 ≤ i < P n` has `P n ∣ iⁿ - 1`. -/
theorem P_le_h {n : ℕ} (hn : 1 ≤ n) :
    ((sSup {m : ℕ | m.Prime ∧ m - 1 ∣ n} : ℕ) : ℕ∞) ≤ h n := by
  unfold h
  refine le_sInf ?_
  rintro m ⟨-, hg⟩
  induction m using ENat.recTopCoe with
  | top => exact le_top
  | coe m =>
    simp only [ENat.toNat_natCast] at hg
    rw [Nat.cast_le]
    by_contra hlt
    push Not at hlt
    obtain ⟨hp, hd⟩ := P_mem hn
    generalize sSup {m : ℕ | m.Prime ∧ m - 1 ∣ n} = p at hp hd hlt ⊢
    have := Fact.mk hp
    have hdiv : p ∣ ((Finset.Icc 2 m).image fun i => (i ^ n - 1)).gcd id := by
      rw [dvd_gcdUpTo_iff]
      intro i hi him
      rw [dvd_pow_sub_one_iff (by omega)]
      have hi0 : (i : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro h
        have := Nat.le_of_dvd (by omega) h
        omega
      obtain ⟨t, ht⟩ := hd
      rw [ht, pow_mul, ZMod.pow_card_sub_one_eq_one hi0, one_pow]
    rw [hg] at hdiv
    exact hp.one_lt.ne' (Nat.dvd_one.1 hdiv)

/-- If `gcd(2ⁿ - 1, …, Mⁿ - 1) = 1` with `M > 2`, then `h n ≤ M`. -/
theorem h_le_of_gcd {n M : ℕ} (hM : 2 < M)
    (hg : ((Finset.Icc 2 M).image fun i => (i ^ n - 1)).gcd id = 1) : h n ≤ M :=
  sInf_le ⟨by exact_mod_cast hM, by simpa using hg⟩

/- ## The bad prime and the two bounds on it -/

theorem exists_bad_prime {n M : ℕ} (hn : 1 ≤ n) (hM : 2 ≤ M)
    (hg : ((Finset.Icc 2 M).image fun i => (i ^ n - 1)).gcd id ≠ 1) :
    ∃ r, r.Prime ∧ M < r ∧ r ≤ 2 ^ n - 1 ∧ ∀ i, 2 ≤ i → i ≤ M → r ∣ i ^ n - 1 := by
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hg
  have hdvd := dvd_gcdUpTo_iff.1 hrd
  refine ⟨r, hr, ?_, ?_, hdvd⟩
  · by_contra hle
    push Not at hle
    have h1 := hdvd r hr.two_le hle
    have h2 : r ∣ r ^ n := dvd_pow_self r (by omega)
    have h3 := Nat.dvd_sub h2 h1
    rw [Nat.sub_sub_self (Nat.one_le_pow _ _ hr.pos)] at h3
    exact hr.one_lt.ne' (Nat.dvd_one.1 h3)
  · have h1 := hdvd 2 le_rfl hM
    have : 0 < 2 ^ n - 1 := by
      have : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      omega
    exact Nat.le_of_dvd this h1

/-- The counting bound: `(π K).choose j ≤ n` when `K ≤ M` and `K ^ j < r`. -/
theorem choose_le_of_bad {n M r : ℕ} (hn : 1 ≤ n) (hr : r.Prime)
    (hdvd : ∀ i, 2 ≤ i → i ≤ M → r ∣ i ^ n - 1) (K j : ℕ) (hKM : K ≤ M) (hKj : K ^ j < r) :
    (Nat.primeCounting K).choose j ≤ n := by
  classical
  have := Fact.mk hr
  rw [← Nat.primesLE_card_eq_primeCounting, ← Finset.card_powersetCard]
  set A := (Nat.primesLE K).powersetCard j
  let f : Finset ℕ → ZMod r := fun T => ((∏ p ∈ T, p : ℕ) : ZMod r)
  have hprime : ∀ T ∈ A, ∀ p ∈ T, p.Prime ∧ p ≤ K := fun T hT p hp => by
    rw [Finset.mem_powersetCard] at hT
    exact (Nat.mem_primesLE.1 (hT.1 hp)).symm
  have hlt : ∀ T ∈ A, ∏ p ∈ T, p < r := fun T hT => by
    have hc := (Finset.mem_powersetCard.1 hT).2
    calc ∏ p ∈ T, p ≤ K ^ T.card := Finset.prod_le_pow_card T id K fun p hp => (hprime T hT p hp).2
      _ = K ^ j := by rw [hc]
      _ < r := hKj
  have hmaps : ∀ T ∈ A, f T ∈ (Polynomial.nthRoots n (1 : ZMod r)).toFinset := fun T hT => by
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (by omega)]
    simp only [f, Nat.cast_prod]
    rw [← Finset.prod_pow]
    apply Finset.prod_eq_one
    intro p hp
    obtain ⟨hpp, hpK⟩ := hprime T hT p hp
    exact (dvd_pow_sub_one_iff hpp.one_lt.le).1 (hdvd p hpp.two_le (hpK.trans hKM))
  have hinj : Set.InjOn f A := fun T hT T' hT' hTT' => by
    have h1 := (ZMod.natCast_eq_natCast_iff' _ _ r).1 hTT'
    rw [Nat.mod_eq_of_lt (hlt T hT), Nat.mod_eq_of_lt (hlt T' hT')] at h1
    have := congrArg Nat.primeFactors h1
    rwa [Nat.primeFactors_prod fun p hp => (hprime T hT p hp).1,
      Nat.primeFactors_prod fun p hp => (hprime T' hT' p hp).1] at this
  calc A.card ≤ (Polynomial.nthRoots n (1 : ZMod r)).toFinset.card :=
        Finset.card_le_card_of_injOn f hmaps hinj
    _ ≤ Multiset.card (Polynomial.nthRoots n (1 : ZMod r)) := Multiset.toFinset_card_le _
    _ ≤ n := Polynomial.card_nthRoots n 1

/-- `C (log x)² + 1 < x^ε` for large `x`. -/
lemma eventually_lt_rpow (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, C * Real.log x ^ 2 + 1 < x ^ ε := by
  have hO := isLittleO_log_rpow_rpow_atTop 2 hε
  set c : ℝ := 1 / (2 * (|C| + 1)) with hc_def
  have hc0 : 0 < c := by positivity
  have hCc : |C| * c < 1 / 2 := by
    rw [hc_def]
    rw [show |C| * (1 / (2 * (|C| + 1))) = |C| / (|C| + 1) / 2 by field_simp]
    have : |C| / (|C| + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    linarith
  filter_upwards [hO.bound hc0, (tendsto_rpow_atTop hε).eventually_ge_atTop 2,
    eventually_gt_atTop 0] with x hx hx2 hx0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ ε),
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    abs_of_nonneg (by positivity)] at hx
  have e1 : C * Real.log x ^ 2 ≤ |C| * Real.log x ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have e2 : |C| * Real.log x ^ 2 ≤ |C| * (c * x ^ ε) :=
    mul_le_mul_of_nonneg_left hx (abs_nonneg C)
  have e3 : |C| * (c * x ^ ε) = (|C| * c) * x ^ ε := by ring
  have e4 : (|C| * c) * x ^ ε < 1 / 2 * x ^ ε :=
    mul_lt_mul_of_pos_right hCc (by positivity)
  linarith

/-- Counting the individual residues suffices to exclude the smallest n. -/
lemma count_small_roots {n M q : ℕ} (hn : 0 < n) (hp : q.Prime) (hq : M < q)
    (hd : ∀ i, 2 ≤ i → i ≤ M → q ∣ i ^ n - 1) : M ≤ n := by
  let : Fact q.Prime := ⟨hp⟩
  let R := Polynomial.nthRoots n (1 : ZMod q)
  let f := fun i : ℕ => (i : ZMod q)
  have hm : Set.MapsTo f (Icc 1 M) R.toFinset := by
    intro i hi
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_nthRoots hn).mpr
    have h := Finset.mem_Icc.mp hi
    by_cases h1 : i = 1
    · simp [f, h1]
    exact (dvd_pow_sub_one_iff h.1).mp (hd i (by omega) h.2)
  have hu : Set.InjOn f (Icc 1 M) := by
    intro i hi j hj he
    simpa only [f, ZMod.val_cast_of_lt ((mem_Icc.mp hi).2.trans_lt hq),
      ZMod.val_cast_of_lt ((mem_Icc.mp hj).2.trans_lt hq)] using congrArg ZMod.val he
  have := (card_le_card_of_injOn f hm hu).trans
    (R.toFinset_card_le.trans (Polynomial.card_nthRoots n _))
  simpa using this

theorem bad_large {n M q : ℕ} (hp : q.Prime) (hq : M < q) (hn : ¬ (q - 1) ∣ n)
    (h : ∀ i, 2 ≤ i → i ≤ M → q ∣ i ^ n - 1) : M ^ 2 < q := by
  let : Fact q.Prime := ⟨hp⟩
  by_contra! hc
  have hm : 0 < M := Nat.pos_of_ne_zero (by rintro rfl; simp at hc; omega)
  have allpow : ∀ r : ℕ, 0 < r → r < q → (r : ZMod q) ^ n = 1 := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro hr hrq
      by_cases hr1 : r = 1
      · simp [hr1]
      by_cases hrm : r ≤ M
      · have hz := (ZMod.natCast_eq_zero_iff _ q).mpr (h r (by omega) hrm)
        have hrn : 1 ≤ r ^ n := one_le_pow₀ hr
        rwa [Nat.cast_sub hrn, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hz
      -- Write q = a r - b, where 0 < a,b < r. Thus r is a quotient
      -- of two smaller nth roots of unity in the residue field.
      let a := q / r + 1
      let b := r - q % r
      have ha : a < r := by
        have hlt : q < M * r := hc.trans_lt (by
          rw [pow_two]
          exact Nat.mul_lt_mul_of_pos_left (by omega) hm)
        have := (Nat.div_lt_iff_lt_mul hr).mpr hlt
        unfold a
        omega
      have hrem : 0 < q % r := by
        by_contra! hh
        have hd : r ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
        rcases (Nat.dvd_prime hp).mp hd with he | he <;> omega
      have hlt := Nat.mod_lt q hr
      have hb : b < r := Nat.sub_lt hr hrem
      have ha' := ih a ha (Nat.succ_pos _) (ha.trans hrq)
      have hb' := ih b hb (Nat.sub_pos_of_lt hlt) (hb.trans hrq)
      have he : a * r = q + b := by
        have := Nat.div_add_mod' q r
        simp only [a, b, add_mul, one_mul]
        omega
      have he' : (a : ZMod q) * r = b := by rw [← Nat.cast_mul, he]; simp
      have he'' := congrArg (fun z : ZMod q => z ^ n) he'
      simpa only [mul_pow, ha', hb', one_mul] using he''
  apply hn
  have hu : ∀ u : (ZMod q)ˣ, u ^ n = 1 := by
    intro u
    apply Units.ext
    have hh := allpow (u : ZMod q).val (ZMod.val_pos.mpr u.ne_zero) (ZMod.val_lt _)
    simpa using hh
  simpa using (FiniteField.forall_pow_eq_one_iff (ZMod q) n).mp hu

theorem numeric16 {n : ℕ} (hn : 2 ≤ n) (hu : 5 ≤ Real.log n) :
    ∃ j : ℕ, ⌈16 * Real.log n ^ 2⌉₊ ^ j ≤ n ^ 4 ∧
      n < (Nat.primeCounting ⌈16 * Real.log n ^ 2⌉₊).choose j := by
  set u := Real.log n with hu_def
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hu5 : 5 ≤ u := hu
  set K := ⌈16 * u ^ 2⌉₊ with hK_def
  have hK1 : 16 * u ^ 2 ≤ K := Nat.le_ceil _
  have hK2 : (K : ℝ) < 16 * u ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hu2 : 1 ≤ u ^ 2 := by nlinarith
  have hK3' : (K : ℝ) + 1 ≤ ((21/10) * (2*u)) ^ 2 := by nlinarith
  have hK7 : 7 ≤ K := by
    have : (7 : ℝ) ≤ K := by nlinarith
    exact_mod_cast this
  have hKpos : (0 : ℝ) < K := by positivity
  set L := Real.log K with hL_def
  have hL0 : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  set ℓ := Real.log (2 * u) with hℓ_def
  have hℓ0 : 0 < ℓ := Real.log_pos (by linarith)
  have haux : 3 * Real.log (21/10) ≤ ℓ := by
    have hx := Real.log_le_log (by positivity : (0:ℝ) < (21/10)^3)
      (by norm_num; linarith : (21/10:ℝ)^3 ≤ 2*u)
    rwa [Real.log_pow, Nat.cast_ofNat] at hx
  have hL1ℓ : 3 * Real.log ((K : ℝ) + 1) ≤ 8 * ℓ := by
    have hx := Real.log_le_log (by positivity) hK3'
    rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)] at hx
    push_cast at hx
    linarith
  have hLℓ : 3 * L ≤ 8 * ℓ := by
    have := Real.log_le_log hKpos (le_add_of_nonneg_right (zero_le_one : (0:ℝ) ≤ 1))
    linarith
  have hℓu : ℓ ≤ (3/5) * u := by
    have hten : Real.log 10 < 3 := by
      have hh := Real.log_le_log (by norm_num : (0:ℝ) < 10) (by norm_num : (10:ℝ) ≤ 2^4)
      rw [Real.log_pow] at hh
      push_cast at hh
      linarith [Real.log_two_lt_d9]
    rw [hℓ_def, show 2 * u = 10 * (u/5) by ring, Real.log_mul (by norm_num) (by linarith)]
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < u/5)
    linarith
  -- Chebyshev
  set s := Nat.primeCounting K with hs_def
  have hs : (K : ℝ) * Real.log 2 - Real.log ((K : ℝ) + 1) ≤ s * L :=
    (Chebyshev.psi_ge K).trans (Chebyshev.psi_le_primeCounting_mul_log K)
  have hlog2 := Real.log_two_gt_d9
  set j := ⌊4 * u / L⌋₊ with hj_def
  have hj1 : (j : ℝ) * L ≤ 4 * u := by
    have := Nat.floor_le (by positivity : 0 ≤ 4 * u / L)
    rwa [← hj_def, le_div_iff₀ hL0] at this
  have hj2 : 4 * u < (j + 1) * L := by
    have := Nat.lt_floor_add_one (4 * u / L)
    rwa [← hj_def, div_lt_iff₀ hL0] at this
  refine ⟨j, ?_, ?_⟩
  · -- K ^ j ≤ n ^ 4
    have : ((K : ℝ)) ^ j ≤ (n : ℝ) ^ 4 := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast
      linarith
    exact_mod_cast this
  · -- n < choose s j
    have hj2' : (2 : ℝ) ≤ j := by
      have hjnat : 2 ≤ j := by
        rw [hj_def, Nat.le_floor_iff (by positivity)]
        apply (le_div_iff₀ hL0).mpr
        push_cast
        linarith
      exact_mod_cast hjnat
    have hjℓ : u < j * ℓ := by nlinarith
    have hjpos : (0 : ℝ) < j := by linarith
    have hsj : (2 * u + 1) * j ≤ s := by
      have h0 : (j : ℝ) * L * (2*u+1) ≤ 4*u*(2*u+1) :=
        mul_le_mul_of_nonneg_right hj1 (by linarith)
      have h1 : (j : ℝ) * L * (2*u+1) ≤ s * L := by nlinarith
      exact le_of_mul_le_mul_right (by linarith) hL0
    have hjs : j ≤ s + 1 := by
      have : (j : ℝ) ≤ s := by nlinarith
      exact_mod_cast (by linarith : (j : ℝ) ≤ s + 1)
    have hcast : ((s + 1 - j : ℕ) : ℝ) = s + 1 - j := by
      rw [Nat.cast_sub hjs]; push_cast; ring
    have hbase : 2 * u * j ≤ ((s + 1 - j : ℕ) : ℝ) := by rw [hcast]; nlinarith
    have hfac : ((j.factorial : ℕ) : ℝ) ≤ (j : ℝ) ^ j := by exact_mod_cast Nat.factorial_le_pow j
    have hfacpos : (0 : ℝ) < (j.factorial : ℕ) := by exact_mod_cast Nat.factorial_pos j
    have hchoose : (2 * u) ^ j ≤ (s.choose j : ℝ) := by
      refine le_trans ?_ (Nat.pow_le_choose j s)
      rw [le_div_iff₀ hfacpos]
      have h21 : (0 : ℝ) ≤ 2 * u := by linarith
      calc (2 * u) ^ j * (j.factorial : ℕ) ≤ (2 * u) ^ j * (j : ℝ) ^ j :=
            mul_le_mul_of_nonneg_left hfac (pow_nonneg h21 j)
        _ = (2 * u * j) ^ j := by ring
        _ ≤ ((s + 1 - j : ℕ) : ℝ) ^ j :=
            pow_le_pow_left₀ (mul_nonneg h21 hjpos.le) hbase j
    have hpow : (n : ℝ) < (2 * u) ^ j := by
      rw [← Real.log_lt_log_iff hnpos (by positivity), Real.log_pow]
      linarith
    exact_mod_cast hpow.trans_le hchoose


lemma outsider (h : LeastPrimeOutsideSubgroupRough) :
    ∀ q : ℕ, q.Prime → 3000 ≤ q → ∀ H : Subgroup (ZMod q)ˣ, H ≠ ⊤ →
    ∃ a : (ZMod q)ˣ, a ∉ H ∧ ((a : ZMod q).val : ℝ) ≤ log q ^ 2 := by
  intro q hq hlarge H hH
  let : NeZero q := ⟨hq.ne_zero⟩
  by_cases hbig : log q ^ 2 ≤ q
  · have rough : ∀ p : ℕ, p.Prime → p ∣ q → log q ^ 2 ≤ p := by
      intro p hp hd
      rcases (Nat.dvd_prime hq).mp hd with h1 | rfl
      · exact (hp.ne_one h1).elim
      · exact hbig
    obtain ⟨ℓ, _, hc, hout, hb⟩ := h q hlarge rough H hH
    refine ⟨ZMod.unitOfCoprime ℓ hc, hout, ?_⟩
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
    exact (Nat.cast_le.mpr (Nat.mod_le ℓ q)).trans hb
  · have hout : ∃ a : (ZMod q)ˣ, a ∉ H := by
      by_contra! hall
      exact hH (eq_top_iff.mpr fun a _ => hall a)
    obtain ⟨a, ha⟩ := hout
    exact ⟨a, ha, (Nat.cast_le.mpr (ZMod.val_lt (a : ZMod q)).le).trans
      (le_of_not_ge hbig)⟩


theorem lt_of_lls (h1 : LeastPrimeOutsideSubgroupRough) {n M r : ℕ} (hn : 1 ≤ n)
    (hb : 3000 ≤ r) (hr : r.Prime) (hMr : M < r) (hPM : sSup {m : ℕ | m.Prime ∧ m - 1 ∣ n} ≤ M)
    (hdvd : ∀ i, 2 ≤ i → i ≤ M → r ∣ i ^ n - 1) :
    (M : ℝ) < Real.log r ^ 2 := by
  have := Fact.mk hr
  let H : Subgroup (ZMod r)ˣ := (powMonoidHom n : (ZMod r)ˣ →* (ZMod r)ˣ).ker
  have hmem : ∀ x : (ZMod r)ˣ, x ∈ H ↔ x ^ n = 1 := fun x => by
    simp [H, MonoidHom.mem_ker]
  have hH : H ≠ ⊤ := by
    intro htop
    have hall : ∀ x : (ZMod r)ˣ, x ^ n = 1 := fun x => (hmem x).1 (htop ▸ Subgroup.mem_top x)
    have hexp : Monoid.exponent (ZMod r)ˣ ∣ n := Monoid.exponent_dvd_of_forall_pow_eq_one hall
    rw [IsCyclic.exponent_eq_card, Nat.card_eq_fintype_card, ZMod.card_units] at hexp
    have := le_P hn hr hexp
    omega
  obtain ⟨a, haH, hav⟩ := outsider h1 r hr hb H hH
  refine lt_of_lt_of_le ?_ hav
  by_contra hle
  push Not at hle
  have hle' : (a : ZMod r).val ≤ M := by exact_mod_cast hle
  have hv0 : (a : ZMod r).val ≠ 0 := by
    rw [Ne, ZMod.val_eq_zero]
    exact a.ne_zero
  apply haH
  rw [hmem]
  ext
  push_cast
  rw [← ZMod.natCast_zmod_val (a : ZMod r)]
  rcases Nat.lt_or_ge (a : ZMod r).val 2 with h | h
  · have : (a : ZMod r).val = 1 := by omega
    rw [this]
    simp
  · exact (dvd_pow_sub_one_iff (by omega)).1 (hdvd _ h hle')

theorem explicit16 (h1 : LeastPrimeOutsideSubgroupRough) (n : ℕ) (hn : 2 ≤ n) :
    h n ≤ ((max (sSup {m : ℕ | m.Prime ∧ m - 1 ∣ n}) ⌈16 * Real.log n ^ 2⌉₊ : ℕ) : ℕ∞) := by
  set K := ⌈16 * Real.log n ^ 2⌉₊ with hK_def
  set M := max (sSup {m : ℕ | m.Prime ∧ m - 1 ∣ n}) K with hM_def
  have hlog2 : (0.69 : ℝ) < Real.log n := by
    have := Real.log_two_gt_d9
    have : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    linarith
  have hK3 : 2 < K := by
    rw [hK_def, Nat.lt_ceil]
    push_cast
    nlinarith
  have hKM : K ≤ M := le_max_right _ _
  apply h_le_of_gcd (by omega)
  by_contra hg
  obtain ⟨r, hr, hMr, hr2, hdvd⟩ := exists_bad_prime (by omega) (by omega) hg
  have hP : sSup {m : ℕ | m.Prime ∧ m - 1 ∣ n} ≤ M := le_max_left _ _
  have hnr : ¬ r-1 ∣ n := fun h => hMr.not_ge ((le_P (by omega) hr h).trans hP)
  have hsquare := bad_large hr hMr hnr hdvd
  have hMn := count_small_roots (by omega) hr hMr hdvd
  have hklo : 16 * Real.log n ^ 2 ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hKM)
  have hm8 : 8 ≤ M := by
    have hm' : (7 : ℝ) < M := by nlinarith
    exact_mod_cast hm'
  have hn8 : 8 ≤ n := hm8.trans hMn
  have hlog8 : 2 ≤ Real.log n := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2^3)
      (by norm_num; exact_mod_cast hn8 : (2 : ℝ)^3 ≤ n)
    rw [Real.log_pow] at hh
    push_cast at hh
    linarith [Real.log_two_gt_d9]
  have hm64 : 64 ≤ M := by
    have hm' : (64 : ℝ) ≤ M := by nlinarith
    exact_mod_cast hm'
  have hn64 : 64 ≤ n := hm64.trans hMn
  have hlog64 : 4 ≤ Real.log n := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 6)
      (by norm_num; exact_mod_cast hn64 : (2 : ℝ) ^ 6 ≤ n)
    rw [Real.log_pow] at hh
    push_cast at hh
    linarith [Real.log_two_gt_d9]
  have hn243 : 243 ≤ n := by
    have hm' : (243 : ℝ) ≤ M := by nlinarith
    exact le_trans (by exact_mod_cast hm') hMn
  have hu : 5 ≤ Real.log n := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 3^5)
      (by norm_num; exact_mod_cast hn243 : (3 : ℝ)^5 ≤ n)
    have hx : 1 ≤ Real.log 3 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    rw [Real.log_pow] at hh
    push_cast at hh
    linarith
  have hb : 3000 ≤ r := by nlinarith
  have hlt := lt_of_lls h1 (by omega) hb hr hMr hP hdvd
  by_cases hsmall : r ≤ n ^ 4
  · have hlogr : Real.log r ≤ 4 * Real.log n := by
      have := Real.log_le_log (by exact_mod_cast hr.pos : (0 : ℝ) < r)
        (by exact_mod_cast hsmall : (r : ℝ) ≤ ((n ^ 4 : ℕ) : ℝ))
      rw [Nat.cast_pow, Real.log_pow] at this
      push_cast at this
      linarith
    have hlogr0 : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast hr.one_lt.le)
    have hh1 : Real.log r ^ 2 ≤ 16 * Real.log n ^ 2 := by nlinarith
    have hh2 : 16 * Real.log n ^ 2 ≤ (K : ℝ) := Nat.le_ceil _
    have hh3 : (K : ℝ) ≤ M := by exact_mod_cast hKM
    linarith
  · push Not at hsmall
    obtain ⟨j, hj1, hj2⟩ := numeric16 hn hu
    rw [← hK_def] at hj1 hj2
    have := choose_le_of_bad (by omega) hr hdvd K j hKM (lt_of_le_of_lt hj1 hsmall)
    omega

theorem main : LeastPrimeOutsideSubgroupRough → type_of% @Erdos770.erdos_770.parts.iii := by
  intro h1 ε hε
  have hreal := eventually_lt_rpow 16 hε
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hreal, eventually_ge_atTop 2]
    with n hn hn2
  intro p hp
  have hKp : ⌈(16 : ℝ) * Real.log n ^ 2⌉₊ ≤ sSup {m : ℕ | m.Prime ∧ m - 1 ∣ n} := by
    rw [Nat.ceil_le]
    have : (p : ℝ) = ((sSup {m : ℕ | m.Prime ∧ m - 1 ∣ n} : ℕ) : ℝ) := rfl
    linarith
  have hup := explicit16 h1 n hn2
  rw [max_eq_left hKp] at hup
  exact le_antisymm hup (P_le_h (by omega))


end Erdos770Bridge
