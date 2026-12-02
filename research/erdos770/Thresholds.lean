import FormalConjectures.ErdosProblems.«770»
import Mathlib

/-! Partial results for Erdos 770. FC 9097e2f90e66, Lean 4.33.1. -/
section

/- Thresholds for the Erdős gcd problem as sets of multiples.
For comparison, @Oceanswave's R1.H1 uses prime congruences directly. -/

namespace Erdos770

noncomputable def L (m q : ℕ) : ℕ :=
  (Finset.Icc 2 m).lcm (fun a => orderOf (a : ZMod q))

theorem L_dvd {m q : ℕ} (hp : q.Prime) (hq : m < q) : L m q ∣ q - 1 := by
  let : Fact q.Prime := ⟨hp⟩
  apply Finset.lcm_dvd
  intro a ha
  obtain ⟨ha2, ham⟩ := Finset.mem_Icc.mp ha
  apply orderOf_dvd_iff_pow_eq_one.mpr
  apply ZMod.pow_card_sub_one_eq_one
  intro he
  have := Nat.le_of_dvd (by omega : 0 < a) ((ZMod.natCast_eq_zero_iff _ _).mp he)
  omega

theorem L_pos {m q : ℕ} (hp : q.Prime) (hq : m < q) : 0 < L m q :=
  Nat.pos_of_dvd_of_pos (L_dvd hp hq) (Nat.sub_pos_of_lt hp.one_lt)

lemma L_criterion (m q n : ℕ) :
    L m q ∣ n ↔ ∀ a ∈ Finset.Icc 2 m, q ∣ a ^ n - 1 := by
  simp only [L, Finset.lcm_dvd_iff, orderOf_dvd_iff_pow_eq_one]
  refine forall₂_congr fun a ha => ?_
  have ha1 : 1 ≤ a ^ n := one_le_pow₀ (by have := (Finset.mem_Icc.mp ha).1; omega)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub ha1, Nat.cast_pow, Nat.cast_one,
    sub_eq_zero]

lemma L_gcd (m q n : ℕ) :
    L m q ∣ n ↔ q ∣ ((Finset.Icc 2 m).image fun i => i ^ n - 1).gcd id := by
  simp only [L_criterion, Finset.dvd_gcd_iff, Finset.forall_mem_image, id_eq]

theorem h_gt (m n : ℕ) :
    (m : ℕ∞) < h n ↔ m < 3 ∨ ∃ q : ℕ, q.Prime ∧ m < q ∧ L m q ∣ n := by
  constructor
  · intro hh
    by_cases hm : m < 3
    · exact .inl hm
    right
    by_cases hn : n = 0
    · obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (m + 1)
      exact ⟨q, hp, by omega, by simp [hn]⟩
    have hg : ((Finset.Icc 2 m).image fun i => i ^ n - 1).gcd id ≠ 1 := by
      intro he
      apply hh.not_ge
      apply sInf_le
      exact ⟨by exact_mod_cast (by omega : 2 < m), by simpa using he⟩
    obtain ⟨q, hp, hd⟩ := Nat.exists_prime_and_dvd hg
    have hL := (L_gcd m q n).mpr hd
    refine ⟨q, hp, ?_, hL⟩
    by_contra! hq
    have hx : orderOf (q : ZMod q) ∣ n :=
      Finset.lcm_dvd_iff.mp hL q (Finset.mem_Icc.mpr ⟨hp.two_le, hq⟩)
    let : Fact q.Prime := ⟨hp⟩
    have := orderOf_dvd_iff_pow_eq_one.mp hx
    simp [hn] at this
  · intro hh
    apply lt_of_lt_of_le (show (m : ℕ∞) < ↑(m + 1) by exact_mod_cast Nat.lt_succ_self m)
    apply le_sInf
    intro x hx
    induction x using ENat.recTopCoe with
    | top => exact le_top
    | coe b =>
      obtain ⟨hb, hg⟩ := hx
      have hb' : 2 < b := by exact_mod_cast hb
      rw [ENat.toNat_natCast] at hg
      suffices m + 1 ≤ b by exact_mod_cast this
      by_contra! hbm
      rcases hh with hm | ⟨q, hp, _, hL⟩
      · omega
      have hd : L b q ∣ n := (L_criterion b q n).mpr (fun a ha =>
        (L_criterion m q n).mp hL a (Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp ha).1, (Finset.mem_Icc.mp ha).2.trans (by omega)⟩))
      have hd' := (L_gcd b q n).mp hd
      rw [hg] at hd'
      exact hp.ne_one (Nat.dvd_one.mp hd')

end Erdos770
end

section

/- All finite values are prime. -/

namespace Erdos770

/-- Composite indices do not change the gcd: both factors appeared earlier. -/
theorem h_prime {n k : ℕ} (hk : h n = k) : k.Prime := by
  have hk2 : 2 < k := by
    have hh := (h_gt 2 n).mpr (.inl (by decide))
    rw [hk] at hh
    exact_mod_cast hh
  by_cases hk3 : k = 3
  · subst k
    decide
  by_contra! hn
  obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp hn
  have ha2 : 2 ≤ a := by
    by_contra! hh
    rcases (show a = 0 ∨ a = 1 by omega) with h | h <;> simp [h] at hab <;> omega
  have hb2 : 2 ≤ b := by
    by_contra! hh
    rcases (show b = 0 ∨ b = 1 by omega) with h | h <;> simp [h] at hab <;> omega
  have hkm : (↑(k - 1) : ℕ∞) < h n := by
    rw [hk]
    exact_mod_cast (by omega : k - 1 < k)
  rcases (h_gt (k - 1) n).mp hkm with h | ⟨q, hp, hq, hL⟩
  · omega
  have hqk : k < q := by
    have : q ≠ k := fun he => hn (he ▸ hp)
    omega
  have hh : (k : ℕ∞) < h n := by
    refine (h_gt k n).mpr (.inr ⟨q, hp, hqk, ?_⟩)
    simp only [L, Finset.lcm_dvd_iff, orderOf_dvd_iff_pow_eq_one, Finset.mem_Icc] at hL ⊢
    intro i hi
    by_cases he : i = k
    · rw [he, ← hab, Nat.cast_mul, mul_pow, hL a (by omega), hL b (by omega), one_mul]
    · exact hL i (by omega)
  rw [hk] at hh
  exact lt_irrefl _ hh

end Erdos770

end

section

open Filter Topology Finset
open scoped Classical
namespace Erdos770

private lemma affine_limit (u : ℕ → ℝ) (B : ℕ) (hB : 0 < B) (C : ℝ)
    (h : ∀ n, u (n+B) = u n + C) :
    Tendsto (fun n : ℕ => u n / n) atTop (𝓝 (C/B)) := by
  let v (n : ℕ) := u n - (C/B)*(n:ℝ)
  have hb : (B:ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have hp (n : ℕ) : v (n+B) = v n := by
    dsimp [v]
    rw [h, Nat.cast_add, mul_add, div_mul_cancel₀ _ hb]
    ring
  let A := ∑ j ∈ range B, |v j|
  have hv (n : ℕ) : |v n| ≤ A := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < B
      · exact single_le_sum (fun j _ => abs_nonneg (v j)) (mem_range.mpr hn)
      · rw [← show n-B+B=n by omega, hp]
        exact ih _ (by omega)
  have hu : Tendsto (fun n : ℕ => v n / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero (Eventually.of_forall (fun n => (abs_le.1 (hv n)).1))
      (Eventually.of_forall (fun n => (abs_le.1 (hv n)).2)) tendsto_natCast_atTop_atTop
  have ht := hu.add_const (C/(B:ℝ))
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  dsimp [v]
  rw [sub_div,mul_div_cancel_right₀ _ hn', sub_add_cancel]

/-- The proportion of members of S among the first N nonnegative integers. -/
theorem partialDensity_range (S : Set ℕ) (N : ℕ) :
    S.partialDensity Set.univ N = (((range N).filter (· ∈ S)).card : ℝ) / N := by
  have he : S ∩ Set.Iio N = ↑((range N).filter (· ∈ S)) := by
    ext n
    simp [and_comm]
  have hr : Set.Iio N = ↑(range N) := by ext n; simp
  rw [hr] at he
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, he, hr,
    Set.ncard_coe_finset, card_range]

/-- For a periodic set any full period computes its natural density. -/
theorem periodic_density (S : Set ℕ) (B : ℕ) (hB : 0 < B)
    (hS : ∀ n, n+B ∈ S ↔ n ∈ S) : S.HasDensity (S.partialDensity Set.univ B) := by
  let u (n : ℕ) := ((range n).filter (· ∈ S)).card
  have step (n : ℕ) : u (n+1) = u n + if n ∈ S then 1 else 0 := by
    unfold u
    rw [range_add_one, filter_insert]
    split <;> simp
  have hp (n : ℕ) : u (n+B) = u n + u B := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      rw [show n+1+B=n+B+1 by omega, step, step n, ih, hS n]
      omega
  simp only [Set.HasDensity, partialDensity_range]
  exact affine_limit (fun n => (u n:ℝ)) B hB (u B)
    (fun n => by rw [hp, Nat.cast_add])

/-- Multiples of finitely many positive moduli form a periodic set.
The product is a common period even for the empty family. -/
theorem finite_multiples_density (D : Finset ℕ) (hD : ∀ d ∈ D, 0 < d) :
    Set.HasDensity {n : ℕ | ∃ d ∈ D, d ∣ n}
      (Set.partialDensity {n : ℕ | ∃ d ∈ D, d ∣ n} Set.univ (D.prod id)) := by
  apply periodic_density _ _ (Finset.prod_pos hD)
  intro n
  change (∃ d ∈ D, d ∣ n + D.prod id) ↔ ∃ d ∈ D, d ∣ n
  constructor
  · rintro ⟨d,hd,h⟩
    exact ⟨d,hd,(Nat.dvd_add_iff_left (Finset.dvd_prod_of_mem id hd)).mpr h⟩
  · rintro ⟨d,hd,h⟩
    exact ⟨d,hd,dvd_add h (Finset.dvd_prod_of_mem id hd)⟩

end Erdos770
end

section

namespace Erdos770

/-- Each order modulus divides q-1, so Q! is a common period for the
truncation at Q. This also covers the constant set arising when m < 3. -/
theorem truncated_density (m Q : ℕ) :
    let S := {n : ℕ | m < 3 ∨ ∃ q : ℕ, q ≤ Q ∧ q.Prime ∧ m < q ∧ L m q ∣ n}
    S.HasDensity (S.partialDensity Set.univ Q.factorial) := by
  have hd (q : ℕ) (hq : q ≤ Q) (hp : q.Prime) (hm : m < q) : L m q ∣ Q.factorial :=
    (L_dvd hp hm).trans (Nat.dvd_factorial (Nat.sub_pos_of_lt hp.one_lt) (by omega))
  apply periodic_density _ _ (Nat.factorial_pos Q)
  intro n
  constructor
  · rintro (h | ⟨q,hq,hp,hm,hn⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q,hq,hp,hm,(Nat.dvd_add_iff_left (hd q hq hp hm)).mpr hn⟩
  · rintro (h | ⟨q,hq,hp,hm,hn⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q,hq,hp,hm,dvd_add hn (hd q hq hp hm)⟩

theorem truncated_exists (m Q : ℕ) :
    ∃ a : ℝ, Set.HasDensity {n : ℕ | m < 3 ∨ ∃ q : ℕ, q ≤ Q ∧ q.Prime ∧ m < q ∧
      (Finset.Icc 2 m).lcm (fun b => orderOf (b : ZMod q)) ∣ n} a :=
  ⟨_,truncated_density m Q⟩

end Erdos770
end

section

/- From prime orders to finite periodic approximations.
H3 controls only new multiples beyond the truncation. It allows arbitrary
overlap, unlike summability of the reciprocal moduli. Compare the
Davenport–Erdős theorem on the lower density of sets of multiples.
-/
namespace OMA.R_Erdos770_erdos_770_parts_i_R2
open Filter Topology Erdos770

def H1 : Prop :=
  ∀ m n : ℕ, (m : ℕ∞) < h n ↔ m < 3 ∨ ∃ q : ℕ, q.Prime ∧ m < q ∧
    (Finset.Icc 2 m).lcm (fun b => orderOf (b : ZMod q)) ∣ n

def H2 : Prop :=
  ∀ m Q : ℕ, ∃ a : ℝ, Set.HasDensity {n : ℕ | m < 3 ∨ ∃ q : ℕ, q ≤ Q ∧
    q.Prime ∧ m < q ∧ (Finset.Icc 2 m).lcm (fun b => orderOf (b : ZMod q)) ∣ n} a

def H3 : Prop :=
  ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ,
    let L := fun q : ℕ => (Finset.Icc 2 m).lcm (fun b => orderOf (b : ZMod q))
    let A := {n : ℕ | m < 3 ∨ ∃ q : ℕ, q.Prime ∧ m < q ∧ L q ∣ n}
    let B := {n : ℕ | m < 3 ∨ ∃ q : ℕ, q ≤ Q ∧ q.Prime ∧ m < q ∧ L q ∣ n}
    ∀ᶠ N : ℕ in atTop, (A \ B).partialDensity Set.univ N < ε

lemma diff (A B : Set ℕ) (hBA : B ⊆ A) (N : ℕ) :
    (A \ B).partialDensity Set.univ N =
    A.partialDensity Set.univ N - B.partialDensity Set.univ N := by
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, ← sub_div]
  have he : (A \ B) ∩ Set.Iio N = (A ∩ Set.Iio N) \ (B ∩ Set.Iio N) := by
    ext n
    simp only [Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  rw [he]
  have hh := Set.ncard_sdiff_add_ncard_of_subset
    (show B ∩ Set.Iio N ⊆ A ∩ Set.Iio N from fun _ hn => ⟨hBA hn.1,hn.2⟩)
    ((Set.finite_Iio N).subset Set.inter_subset_right)
  congr 1
  apply eq_sub_of_add_eq
  exact_mod_cast hh

lemma approx (A : Set ℕ) (B : ℕ → Set ℕ) (hs : ∀ Q, B Q ⊆ A)
    (hd : ∀ Q, ∃ a, (B Q).HasDensity a)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ Q, ∀ᶠ N in atTop, (A \ B Q).partialDensity Set.univ N < ε) :
    ∃ a, A.HasDensity a := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  obtain ⟨Q,hQ⟩ := ht (ε/4) (by positivity)
  obtain ⟨b,hb⟩ := hd Q
  have hv : ∀ᶠ N in atTop, |A.partialDensity Set.univ N - b| < ε/2 := by
    filter_upwards [hQ, (Metric.tendsto_nhds.mp hb) (ε/4) (by positivity)] with N hN hD
    have h0 : 0 ≤ (A \ B Q).partialDensity Set.univ N := by positivity
    rw [diff A _ (hs Q)] at hN h0
    rw [Real.dist_eq, abs_lt] at hD
    rw [abs_lt]
    constructor <;> linarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp hv
  refine ⟨N, fun i hi j hj => ?_⟩
  have hi' := abs_lt.mp (hN i hi)
  have hj' := abs_lt.mp (hN j hj)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem main : H1 → H2 → H3 → type_of% @Erdos770.erdos_770.parts.i := by
  intro h1 h2 h3 p hp
  let T (m : ℕ) := {n : ℕ | (m : ℕ∞) < h n}
  have hT (m : ℕ) : ∃ a, (T m).HasDensity a := by
    let L := fun q : ℕ => (Finset.Icc 2 m).lcm (fun b => orderOf (b : ZMod q))
    let A := {n : ℕ | m < 3 ∨ ∃ q : ℕ, q.Prime ∧ m < q ∧ L q ∣ n}
    let B := fun Q : ℕ => {n : ℕ | m < 3 ∨ ∃ q : ℕ, q ≤ Q ∧ q.Prime ∧ m < q ∧ L q ∣ n}
    rw [show T m = A from Set.ext fun n => h1 m n]
    refine approx A B ?_ (h2 m) (h3 m)
    rintro Q n (hn | ⟨q,_,hq⟩)
    · exact Or.inl hn
    · exact Or.inr ⟨q,hq⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  obtain ⟨a,ha⟩ := hT m
  obtain ⟨b,hb⟩ := hT (m+1)
  have hs : T (m+1) ⊆ T m := fun n hn =>
    lt_trans (show (m:ℕ∞) < ((m+1:ℕ):ℕ∞) by exact_mod_cast Nat.lt_succ_self m) hn
  have he : {n : ℕ | h n = (m.succ : ℕ∞)} = T m \ T (m+1) := by
    ext n
    simp only [T, Set.mem_sdiff,Set.mem_ofPred_eq, not_lt, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
    rw [← ENat.natCast_add_one_le_iff]
    exact ⟨fun e => ⟨e.ge,e.le⟩, fun e => le_antisymm e.2 e.1⟩
  refine ⟨a-b,?_⟩
  rw [he]
  unfold Set.HasDensity
  simp_rw [diff _ _ hs]
  exact ha.sub hb
end OMA.R_Erdos770_erdos_770_parts_i_R2
end

section

/- Reduced fractions in a square inject into the group of roots of unity. -/

namespace Erdos770
open Finset

def pairs (M : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 M) ×ˢ (Icc 1 M)).filter (fun ab => ab.1.Coprime ab.2)

lemma pair_both {n M q : ℕ} (hn : 0 < n) (hp : q.Prime) (hq : M ^ 2 < q)
    (h : ∀ i, 2 ≤ i → i ≤ M → q ∣ i ^ n - 1) : (pairs M).card ≤ n ∧
      (Even n → 2 * M ^ 2 < q → 2 * (pairs M).card ≤ n) := by
  classical
  let : Fact q.Prime := ⟨hp⟩
  have hpow (i : ℕ) (hi : i ∈ Icc 1 M) : (i : ZMod q) ^ n = 1 := by
    obtain ⟨hi0, hiM⟩ := mem_Icc.mp hi
    by_cases h1 : i = 1
    · simp [h1]
    have hz := (ZMod.natCast_eq_zero_iff _ q).mpr (h i (by omega) hiM)
    have hi1 : 1 ≤ i ^ n := one_le_pow₀ hi0
    rwa [Nat.cast_sub hi1, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hz
  have hne (i : ℕ) (hi : i ∈ Icc 1 M) : (i : ZMod q) ≠ 0 := by
    have hi' := hpow i hi
    intro hz
    simp [hz, hn.ne'] at hi'
  have hprod (i j : ℕ) (hi : i ∈ Icc 1 M) (hj : j ∈ Icc 1 M) : i * j < q :=
    (Nat.mul_le_mul (mem_Icc.mp hi).2 (mem_Icc.mp hj).2).trans_lt (by simpa [pow_two] using hq)
  let R := Polynomial.nthRoots n (1 : ZMod q)
  let f : ℕ × ℕ → ZMod q := fun x => (x.1 : ZMod q) / x.2
  have hm : Set.MapsTo f (pairs M) R.toFinset := by
    rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := mem_product.mp (mem_filter.mp hab).1
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_nthRoots hn).mpr
    change ((a : ZMod q) / b) ^ n = 1
    rw [div_pow, hpow a ha, hpow b hb, div_one]
  have hu : Set.InjOn f (pairs M) := by
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd heq
    obtain ⟨ha, hb⟩ := mem_product.mp (mem_filter.mp hab).1
    obtain ⟨hc, hd⟩ := mem_product.mp (mem_filter.mp hcd).1
    have hab' : a.Coprime b := (mem_filter.mp hab).2
    have hcd' : c.Coprime d := (mem_filter.mp hcd).2
    have he : (a : ZMod q) * d = (c : ZMod q) * b :=
      (div_eq_div_iff (hne b hb) (hne d hd)).mp heq
    rw [← Nat.cast_mul, ← Nat.cast_mul] at he
    have he' : a * d = c * b := by
      simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (hprod a d ha hd),
        Nat.mod_eq_of_lt (hprod c b hc hb)] using congrArg ZMod.val he
    have hac : a = c := Nat.dvd_antisymm
      (hab'.dvd_of_dvd_mul_right (he' ▸ dvd_mul_right a d))
      (hcd'.dvd_of_dvd_mul_right (he'.symm ▸ dvd_mul_right c b))
    subst c
    have ha0 : 0 < a := (mem_Icc.mp ha).1
    have hdb : d = b := mul_left_cancel₀ ha0.ne' he'
    rw [hdb]
  have trans_bound : R.toFinset.card ≤ n :=
    R.toFinset_card_le.trans (Polynomial.card_nthRoots n _)
  refine ⟨(card_le_card_of_injOn f hm hu).trans trans_bound, ?_⟩
  intro he hlarge
  let C := (pairs M).image f
  have hin : C ⊆ R.toFinset := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact hm hx
  have hneg : C.image Neg.neg ⊆ R.toFinset := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    have hh := (Polynomial.mem_nthRoots hn).mp (Multiset.mem_toFinset.mp (hin hw))
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots hn).mpr ((he.neg_pow w).trans hh))
  have dis : Disjoint C (C.image Neg.neg) := by
    apply Finset.disjoint_left.mpr
    intro z hz hw
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := mem_image.mp hz
    obtain ⟨w, hw, heq⟩ := mem_image.mp hw
    obtain ⟨⟨c,d⟩, hcd, rfl⟩ := mem_image.mp hw
    obtain ⟨ha, hb⟩ := mem_product.mp (mem_filter.mp hab).1
    obtain ⟨hc, hd⟩ := mem_product.mp (mem_filter.mp hcd).1
    change - ((c : ZMod q) / d) = (a : ZMod q) / b at heq
    rw [← neg_div] at heq
    have hx := (div_eq_div_iff (hne d hd) (hne b hb)).mp heq
    have hz : (↑(a*d + c*b) : ZMod q) = 0 := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ← hx, neg_mul, neg_add_cancel]
    have hpos : 0 < a*d + c*b :=
      Nat.lt_of_lt_of_le (Nat.mul_pos (mem_Icc.mp ha).1 (mem_Icc.mp hd).1) (Nat.le_add_right _ _)
    have hlim : a*d + c*b ≤ 2 * M ^ 2 := by
      rw [two_mul, pow_two]
      exact Nat.add_le_add (Nat.mul_le_mul (mem_Icc.mp ha).2 (mem_Icc.mp hd).2)
        (Nat.mul_le_mul (mem_Icc.mp hc).2 (mem_Icc.mp hb).2)
    exact (hlim.trans_lt hlarge).not_ge (Nat.le_of_dvd hpos ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  have hcard : C.card = (pairs M).card := card_image_of_injOn hu
  have := (card_le_card (union_subset hin hneg)).trans trans_bound
  rw [card_union_of_disjoint dis, card_image_of_injective _ neg_injective, hcard, ← two_mul] at this
  exact this

theorem pair_bound {n M q : ℕ} (hn : 0 < n) (hp : q.Prime) (hq : M ^ 2 < q)
    (h : ∀ i, 2 ≤ i → i ≤ M → q ∣ i ^ n - 1) : (pairs M).card ≤ n :=
  (pair_both hn hp hq h).1

theorem pair_even {n M q : ℕ} (he : Even n) (hn : 0 < n) (hp : q.Prime)
    (hq : 2 * M ^ 2 < q) (h : ∀ i, 2 ≤ i → i ≤ M → q ∣ i ^ n - 1) :
    2 * (pairs M).card ≤ n :=
  (pair_both hn hp (by omega) h).2 he hq

end Erdos770
end

section

/- For even exponents the two signs give twice as many distinct roots. -/

namespace Erdos770
open Finset

theorem bad_even {n M q : ℕ} (he : Even n) (hm : 2 ≤ M) (hp : q.Prime)
    (_hq : M < q) (hn : ¬ (q - 1) ∣ n)
    (h : ∀ i, 2 ≤ i → i ≤ M → q ∣ i ^ n - 1) : 2 * M ^ 2 < q := by
  let : Fact q.Prime := ⟨hp⟩
  by_contra! hc
  have base (i : ℕ) (hi0 : 0 < i) (hiM : i ≤ M) : (i : ZMod q) ^ n = 1 := by
    by_cases hi1 : i = 1
    · simp [hi1]
    have hz := (ZMod.natCast_eq_zero_iff _ q).mpr (h i (by omega) hiM)
    have hi : 1 ≤ i ^ n := one_le_pow₀ hi0
    rwa [Nat.cast_sub hi, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hz
  have doubled (a : ℕ) (ha : 0 < a) (haM : a ≤ 2 * M) (ha2 : 2 ∣ a) :
      (a : ZMod q) ^ n = 1 := by
    obtain ⟨b, rfl⟩ := ha2
    rw [Nat.cast_mul, mul_pow, base 2 (by omega) hm, base b (by omega) (by omega), one_mul]
  have allpow : ∀ r : ℕ, 0 < r → r < q → (r : ZMod q) ^ n = 1 := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro hr hrq
      by_cases hrm : r ≤ M
      · exact base r hr hrm
      -- One of the consecutive multipliers a and a+1 is even.
      let a := q / r
      let b := q % r
      have ha : 0 < a := Nat.div_pos hrq.le hr
      have haM : a < 2 * M := by
        apply (Nat.div_lt_iff_lt_mul hr).mpr
        apply hc.trans_lt
        rw [pow_two, ← mul_assoc]
        exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have hb : 0 < b := by
        by_contra! hh
        have hd : r ∣ q := Nat.dvd_of_mod_eq_zero (by unfold b at hh; omega)
        rcases (Nat.dvd_prime hp).mp hd with h1 | h1 <;> omega
      have hbr : b < r := Nat.mod_lt q hr
      have hdiv : a * r + b = q := Nat.div_add_mod' q r
      by_cases hd : 2 ∣ a
      · have eq : (a : ZMod q) * r = - (b : ZMod q) := by
          apply eq_neg_of_add_eq_zero_left
          rw [← Nat.cast_mul, ← Nat.cast_add, hdiv]; simp
        have eq' := congrArg (fun z : ZMod q => z ^ n) eq
        simpa only [mul_pow, doubled a ha haM.le hd, he.neg_pow,
          ih b hbr hb (hbr.trans hrq), one_mul] using eq'
      · have ha' := doubled (a + 1) (by omega) (by omega) (by omega)
        have hb' := ih (r - b) (by omega) (by omega) (by omega)
        have hdiv' : (a + 1) * r = q + (r - b) := by rw [add_mul, one_mul]; omega
        have eq : (↑(a + 1) : ZMod q) * r = ↑(r - b) := by rw [← Nat.cast_mul, hdiv']; simp
        have eq' := congrArg (fun z : ZMod q => z ^ n) eq
        simpa only [mul_pow, ha', hb', one_mul] using eq'
  apply hn
  have hu : ∀ u : (ZMod q)ˣ, u ^ n = 1 := by
    intro u
    apply Units.ext
    have hh := allpow (u : ZMod q).val (ZMod.val_pos.mpr u.ne_zero) (ZMod.val_lt _)
    simpa using hh
  simpa using (FiniteField.forall_pow_eq_one_iff (ZMod q) n).mp hu

end Erdos770
end

section

/- More than half of the ordered pairs from 1 through M are coprime. -/

open Finset
namespace Erdos770

private def multiples (M d : ℕ) := (Icc 1 M).filter (d ∣ ·)
private def both (M d : ℕ) := multiples M d ×ˢ multiples M d

private lemma both_le (M d : ℕ) : ((both M d).card : ℝ) ≤ (M:ℝ)^2/(d:ℝ)^2 := by
  have he : multiples M d = (range (M+1)).filter (fun k => k ≠ 0 ∧ d ∣ k) := by
    ext k
    simp only [multiples, mem_filter, mem_Icc, mem_range]
    omega
  rw [both, card_product, he, Nat.card_multiples', Nat.cast_mul, ← pow_two, ← div_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) Nat.cast_div_le 2

private lemma odd_sum (M s : ℕ) :
    (∑ k ∈ range s, ((both M (2*k+3)).card : ℝ)) ≤
      (M:ℝ)^2/4 * (1 - 1/(s+1:ℝ)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hk : ((both M (2*s+3)).card : ℝ) ≤
        (M:ℝ)^2/4 * (1/(s+1:ℝ) - 1/(s+2:ℝ)) := calc
      _ ≤ (M:ℝ)^2/(↑(2*s+3:ℕ):ℝ)^2 := both_le M _
      _ ≤ (M:ℝ)^2/(4*(s+1:ℝ)*(s+2:ℝ)) := by
        apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        push_cast
        nlinarith
      _ = _ := by field_simp; ring
    rw [sum_range_succ]
    refine (add_le_add ih hk).trans_eq ?_
    push_cast
    ring

private lemma cover (M : ℕ) :
    ((Icc 1 M ×ˢ Icc 1 M).filter fun ab => ¬ ab.1.Coprime ab.2) ⊆
      both M 2 ∪ (range M).biUnion (fun k => both M (2*k+3)) := by
  rintro ⟨a,b⟩ hab
  obtain ⟨hs,hn⟩ := mem_filter.mp hab
  obtain ⟨ha,hb⟩ := mem_product.mp hs
  have ha' : 1 ≤ a ∧ a ≤ M := mem_Icc.mp ha
  let g := a.gcd b
  have hga : g ∣ a := Nat.gcd_dvd_left _ _
  have hgb : g ∣ b := Nat.gcd_dvd_right _ _
  have hgp : 0 < g := Nat.pos_of_dvd_of_pos hga ha'.1
  have hgM : g ≤ M := (Nat.le_of_dvd ha'.1 hga).trans ha'.2
  change g ≠ 1 at hn
  have hp (d : ℕ) (hd : d ∣ g) : (a,b) ∈ both M d :=
    mem_product.mpr ⟨mem_filter.mpr ⟨ha, hd.trans hga⟩, mem_filter.mpr ⟨hb, hd.trans hgb⟩⟩
  by_cases he : 2 ∣ g
  · exact mem_union_left _ (hp _ he)
  have heq : 2*(g/2-1)+3 = g := by omega
  exact mem_union_right _ (mem_biUnion.mpr ⟨g/2-1, mem_range.mpr (by omega),
    hp _ (dvd_of_eq heq)⟩)

/-- Even common factors cost at most a quarter of the square.
The odd common factors cost less than a quarter by a telescoping sum. -/
theorem pairs_lower (M : ℕ) (hM : 0 < M) :
    M^2 < 2 * ((Icc 1 M ×ˢ Icc 1 M).filter fun ab => ab.1.Coprime ab.2).card := by
  let S := Icc 1 M ×ˢ Icc 1 M
  let B := S.filter (fun ab => ¬ ab.1.Coprime ab.2)
  have hcard : B.card ≤ (both M 2).card + ∑ k ∈ range M, (both M (2*k+3)).card :=
    (card_le_card (cover M)).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have ho : (∑ k ∈ range M, ((both M (2*k+3)).card : ℝ)) < (M:ℝ)^2/4 := by
    refine (odd_sum M M).trans_lt ?_
    have hp : 0 < 1/(M+1:ℝ) := by positivity
    exact mul_lt_of_lt_one_right (by positivity) (by linarith)
  have he := both_le M 2
  have hbad : 2*B.card < M^2 := by
    have hh : (B.card:ℝ) ≤ (both M 2).card + ∑ k ∈ range M, ((both M (2*k+3)).card:ℝ) := by
      exact_mod_cast hcard
    have h : (2:ℝ)*B.card < (M:ℝ)^2 := by norm_num at he; linarith
    exact_mod_cast h
  have heq : (S.filter fun ab => ab.1.Coprime ab.2).card + B.card = M^2 := by
    unfold B
    rw [card_filter_add_card_filter_not]
    simp [S, pow_two]
  change M^2 < 2 * (S.filter fun ab => ab.1.Coprime ab.2).card
  omega

end Erdos770
end

section

/-
# The square-root range of Erdős 770(iii)

The lower bound from Fermat's little theorem also appears in @senamakel's R1 of part (iii).
Here the upper bound uses signed reduced fractions and holds unconditionally.
-/

open Filter
namespace Erdos770

noncomputable abbrev threshold (n : ℕ) : ℕ := sSup {p : ℕ | p.Prime ∧ p - 1 ∣ n}

/-- For positive n the primes with p-1 dividing n include 2 and are bounded by n+1. -/
theorem threshold_spec {n : ℕ} (hn : 0 < n) :
    IsGreatest {p : ℕ | p.Prime ∧ p - 1 ∣ n} (threshold n) := by
  let S := {p : ℕ | p.Prime ∧ p - 1 ∣ n}
  have hb : BddAbove S := by
    refine ⟨n+1, ?_⟩
    intro p hp
    have := Nat.le_of_dvd hn hp.2
    omega
  exact ⟨Nat.sSup_mem ⟨2, Nat.prime_two, by simp⟩ hb, fun _ hp => le_csSup hb hp⟩

theorem threshold_le_h {n : ℕ} (hn : 0 < n) : (threshold n : ℕ∞) ≤ h n := by
  obtain ⟨hp, hd⟩ := (threshold_spec hn).1
  have hlt : threshold n - 1 < threshold n := by have := hp.two_le; omega
  have hh := (h_gt (threshold n - 1) n).mpr
    (.inr ⟨threshold n, hp, hlt, (L_dvd hp hlt).trans hd⟩)
  rw [← show threshold n - 1 + 1 = threshold n by omega,
    Nat.cast_add, Nat.cast_one, ENat.natCast_add_one_le_iff]
  exact hh

/-- When M is at least the threshold, any obstruction supplies more than M² distinct
nth roots of unity modulo a prime. -/
theorem square_upper {n M : ℕ} (hn : 0 < n) (he : Even n)
    (hM : max 3 (threshold n) ≤ M) (hs : n ≤ M^2) : h n ≤ (M : ℕ∞) := by
  obtain ⟨hm, hP⟩ := max_le_iff.mp hM
  by_contra! hh
  rcases (h_gt M n).mp hh with hsmall | ⟨q, hp, hq, hL⟩
  · omega
  have hnd : ¬ q - 1 ∣ n := fun hd => hq.not_ge (((threshold_spec hn).2 ⟨hp,hd⟩).trans hP)
  have hdvd (i : ℕ) (hi : 2 ≤ i) (hiM : i ≤ M) : q ∣ i^n - 1 :=
    (L_criterion M q n).mp hL i (Finset.mem_Icc.mpr ⟨hi,hiM⟩)
  have hlarge := bad_even he (by omega) hp hq hnd hdvd
  have hu := pair_even he hn hp hlarge hdvd
  have hl : M^2 < 2*(pairs M).card := pairs_lower M (by omega)
  exact (not_lt_of_ge hs) (hl.trans_le hu)

/-- A threshold of at least three forces even parity. -/
theorem square_criterion {n : ℕ} (hn : 0 < n) (hP : 3 ≤ threshold n)
    (hs : n ≤ (threshold n)^2) : h n = (threshold n : ℕ∞) := by
  obtain ⟨hp,hd⟩ := (threshold_spec hn).1
  have he : Even n := even_iff_two_dvd.mpr ((hp.even_sub_one (by omega)).two_dvd.trans hd)
  exact le_antisymm (square_upper hn he (max_le hP le_rfl) hs) (threshold_le_h hn)

/-- Part (iii) for every exponent at least 1/2, including the endpoint. -/
theorem parts_iii_half (ε : ℝ) (hε : 1/2 ≤ ε) :
    ∀ᶠ n : ℕ in atTop,
      let p := sSup {m : ℕ | m.Prime ∧ m - 1 ∣ n}
      (p:ℝ) > (n:ℝ)^ε → h n = (p:ℕ∞) := by
  filter_upwards [eventually_ge_atTop 4] with n hn
  change (n:ℝ)^ε < threshold n → h n = (threshold n : ℕ∞)
  intro hgt
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hroot : Real.sqrt (n:ℝ) < threshold n := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le hn' hε).trans_lt hgt
  have hpos : (0:ℝ) < threshold n := (Real.sqrt_nonneg _).trans_lt hroot
  have hs : n < (threshold n)^2 := by exact_mod_cast (Real.sqrt_lt' hpos).mp hroot
  have hp : 3 ≤ threshold n := by
    by_contra! hsmall
    have hb := Nat.pow_le_pow_left (show threshold n ≤ 2 by omega) 2
    omega
  exact square_criterion (by omega) hp hs.le

end Erdos770
end

namespace OMA.R_Erdos770_erdos_770_parts_i_R2
theorem h1_proved : H1 := Erdos770.h_gt
theorem h2_proved : H2 := Erdos770.truncated_exists
theorem density_of_tail : H3 → type_of% @Erdos770.erdos_770.parts.i :=
  main h1_proved h2_proved
#print axioms h1_proved
#print axioms h2_proved
#print axioms density_of_tail
end OMA.R_Erdos770_erdos_770_parts_i_R2
#print axioms Erdos770.h_prime
#print axioms Erdos770.truncated_density
#print axioms Erdos770.square_criterion
#print axioms Erdos770.parts_iii_half
