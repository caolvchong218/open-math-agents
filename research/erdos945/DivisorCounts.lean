/-
Copyright 2026 Jonathan Kleid.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import FormalConjectures.ErdosProblems.«945»

/-! Adapted from Erdos945.erdos_945.R1 by @marcusbuffett
(git blob 08130e2d8cf25d16fddd4410a65f8ff020c7e678), including
maximal-run lemmas from Jonathan Kleid, jkleid/erdos945-equivalence
at a8ec707e749946646455ecd749afd45169098840 (Apache-2.0).
Modified by @caolvchong218 with AI assistance. Replace squarefree hits
by hits with bounded number of distinct prime factors of the divisor
count. Separate finite value counting from the open gap estimate. -/

open Filter Real

namespace OMA.R_Erdos945_erdos_945_R2
open Erdos945

/- ### Groundwork on F -/

/-- The witness set defining F x. -/
private def runSet (x : ℝ) : Set ℕ := {k | ∃ (n : ℕ), n + k ≤ x ∧ (Set.Ioc n (n + k)).InjOn τ}

lemma F_def' (x : ℝ) : F x = sSup (runSet x) := rfl

lemma runSet_bddAbove (x : ℝ) : BddAbove (runSet x) := by
  refine ⟨⌊x⌋.toNat, fun k hk => ?_⟩
  obtain ⟨n, hnk, -⟩ := hk
  have h1 : (k : ℝ) ≤ x :=
    le_trans (le_add_of_nonneg_left (Nat.cast_nonneg n)) hnk
  have h2 : (k : ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr (by exact_mod_cast h1)
  have h3 := Int.toNat_le_toNat h2
  simpa using h3

lemma zero_mem_runSet {x : ℝ} (hx : 0 ≤ x) : 0 ∈ runSet x :=
  ⟨0, by simpa using hx, by simp⟩

lemma F_mem_runSet {x : ℝ} (hx : 0 ≤ x) : F x ∈ runSet x :=
  Nat.sSup_mem ⟨0, zero_mem_runSet hx⟩ (runSet_bddAbove x)

def H1 : Prop := ∀ K m : ℕ, ∃ V : Finset ℕ,
  V.card ≤ (m+2)^(2*K) ∧ ∀ q : ℕ, 0 < q → q ≤ 2^m →
    (τ q).primeFactors.card ≤ K → τ q ∈ V

def H2 : Prop := ∃ K A D : ℕ, ∀ m n : ℕ, n ≤ 2^m →
  ∃ q : ℕ, n < q ∧ q ≤ n+D*(m+1)^A ∧ (τ q).primeFactors.card ≤ K

private theorem length_le (spec : H1) {K m n k L : ℕ} (hmax : n+k ≤ 2^m)
    (hrun : (Set.Ioc n (n+k)).InjOn τ)
    (hits : ∀ a : ℕ, a ≤ 2^m → ∃ b : ℕ, a < b ∧ b ≤ a+L ∧
      (τ b).primeFactors.card ≤ K) :
    k ≤ (m+2)^(2*K+1)*L := by
  classical
  obtain ⟨V, hV, hval⟩ := spec K m
  have hcap : V.card+1 ≤ (m+2)^(2*K+1) := by
    rw [pow_succ]
    have hp : 0 < (m+2)^(2*K) := by positivity
    nlinarith
  apply le_trans (b := (V.card+1)*L) _ (Nat.mul_le_mul_right L hcap)
  by_contra! hlong
  have hstart (j : Fin (V.card+1)) : n+j.val*L ≤ 2^m := by
    have hb := Nat.mul_le_mul_right L j.isLt.le
    omega
  choose q hqlo hqhi hsq using fun j : Fin (V.card+1) => hits _ (hstart j)
  have hmem (j : Fin (V.card+1)) : q j ∈ Set.Ioc n (n+k) := by
    have hh := hqhi j
    have hlo := hqlo j
    have hb' := Nat.mul_le_mul_right L (Nat.succ_le_of_lt j.isLt)
    rw [Nat.succ_mul] at hb'
    exact ⟨by omega, by omega⟩
  have hmono : StrictMono q := by
    intro i j hij
    have hb := Nat.mul_le_mul_right L (Nat.succ_le_of_lt (show i.val < j.val from hij))
    rw [Nat.succ_mul] at hb
    have h₁ := hqhi i
    have h₂ := hqlo j
    omega
  let f (j : Fin (V.card+1)) : ↥V :=
    ⟨τ (q j), hval _ (Nat.zero_le n |>.trans_lt (hmem j).1)
      ((hmem j).2.trans hmax) (hsq j)⟩
  have hf : Function.Injective f := by
    intro i j he
    exact hmono.injective (hrun (hmem i) (hmem j) (congrArg Subtype.val he))
  have hn := Fintype.card_le_of_injective f hf
  simp at hn

theorem main : H1 → H2 → type_of% @Erdos945.erdos_945 := by
  rintro spec ⟨K,A,D,gap⟩
  let d : ℕ := 2*(2*K+1)+1+2*A
  refine ⟨fun _ => (d:ℝ), Asymptotics.isBigO_const_const _ (one_ne_zero : (1:ℝ) ≠ 0) atTop,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop
    (max (D:ℝ) (max 1 ((Real.log 2)⁻¹+3)))] with x hx hlog
  let m := ⌈Real.logb 2 x⌉₊
  have hxpos : 0 < x := by linarith
  have hm : x ≤ (2:ℝ)^m := by
    rw [← Real.rpow_natCast, ←Real.rpow_logb (by norm_num : 0 < (2:ℝ)) (by norm_num) hxpos]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  obtain ⟨n,hbound,hrun⟩ := F_mem_runSet hxpos.le
  have hn : n + F x ≤ (2:ℕ)^m := by exact_mod_cast hbound.trans hm
  have hb := length_le spec hn hrun (gap m)
  have hL : 1 ≤ log x := le_trans (le_max_left _ _) ((le_max_right _ _).trans hlog)
  have hK : (log 2)⁻¹+3 ≤ log x := le_trans (le_max_right _ _) ((le_max_right _ _).trans hlog)
  have hD : (D:ℝ) ≤ log x := (le_max_left _ _).trans hlog
  have hbpos := Real.log_nonneg hx
  have hlogb : 0 ≤ Real.logb 2 x := by rw [Real.logb]; positivity
  have hceil : (m:ℝ) < Real.logb 2 x + 1 := Nat.ceil_lt_add_one hlogb
  have hmsq : (m:ℝ)+2 ≤ log x ^ 2 := by
    rw [Real.logb,div_eq_mul_inv] at hceil
    nlinarith [mul_le_mul_of_nonneg_right hK hbpos]
  have hsq : (m:ℝ)+1 ≤ log x ^ 2 := by linarith
  have hbc : (F x : ℝ) ≤ ((m:ℝ)+2)^(2*K+1) * ((D:ℝ)*((m:ℝ)+1)^A) := by exact_mod_cast hb
  calc
    (F x:ℝ) ≤ _ := hbc
    _ ≤ ((log x)^2)^(2*K+1) * (log x * ((log x)^2)^A) := by
      gcongr
    _ = (log x)^d := by dsimp [d]; simp only [pow_add, pow_mul, pow_one, mul_assoc]
    _ = Real.rpow (log x) (d:ℝ) := (Real.rpow_natCast _ _).symm
end OMA.R_Erdos945_erdos_945_R2


/- Counting the possible values of the divisor function with few distinct
prime factors in its value. -/
open Finset
namespace DivisorValues
private def powers (m : ℕ) : Finset ℕ :=
  (range (m+2) ×ˢ range (m+2)).image (fun a => a.1^a.2)

private def vals (m : ℕ) : ℕ → Finset ℕ
  | 0 => {1}
  | k+1 => (powers m ×ˢ vals m k).image (fun a => a.1*a.2)

private theorem card_vals (m k : ℕ) : (vals m k).card ≤ (m+2)^(2*k) := by
  have hp : (powers m).card ≤ (m+2)^2 := by
    unfold powers
    exact card_image_le.trans_eq (by simp [pow_two])
  induction k with
  | zero => simp [vals]
  | succ k ih =>
    rw [vals]
    refine card_image_le.trans ?_
    rw [card_product, Nat.mul_succ, pow_add, Nat.mul_comm ((m+2)^(2*k))]
    exact Nat.mul_le_mul hp ih

private theorem mem_vals (m k : ℕ) (S : Finset ℕ) (f : ℕ → ℕ)
    (hs : S.card ≤ k) (hf : ∀ p ∈ S, f p ∈ powers m) :
    (∏ p ∈ S, f p) ∈ vals m k := by
  induction k generalizing S with
  | zero =>
    have : S = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    simp [this, vals]
  | succ k ih =>
    rw [vals, mem_image]
    by_cases h : S.Nonempty
    · obtain ⟨p,hp⟩ := h
      have ht : (S.erase p).card ≤ k := by
        have := card_erase_add_one hp
        omega
      refine ⟨(f p, ∏ a ∈ S.erase p, f a), mem_product.mpr ⟨hf p hp, ?_⟩, ?_⟩
      · exact ih _ ht (fun a ha => hf a (mem_of_mem_erase ha))
      · exact mul_prod_erase S f hp
    · have he := not_nonempty_iff_eq_empty.mp h
      have ho : 1 ∈ powers m := mem_image.mpr ⟨(1,0), by simp, by simp⟩
      exact ⟨(1,∏ p ∈ S, f p), mem_product.mpr ⟨ho,ih _ (by simp [he]) hf⟩,by simp⟩

private theorem exponent_le {q m p : ℕ} (hq : 0 < q) (hm : q ≤ 2^m) (hp : p.Prime) :
    q.factorization p ≤ m := by
  have ha : p^(q.factorization p) ∣ q := (hp.pow_dvd_iff_le_factorization hq.ne').mpr le_rfl
  have hb := (Nat.le_of_dvd hq ha).trans hm
  apply (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
  exact (Nat.pow_le_pow_left hp.two_le _).trans hb

theorem values (K m : ℕ) : ∃ V : Finset ℕ,
    V.card ≤ (m+2)^(2*K) ∧ ∀ q : ℕ, 0 < q → q ≤ 2^m →
      q.divisors.card.primeFactors.card ≤ K → q.divisors.card ∈ V := by
  refine ⟨vals m K, card_vals _ _, ?_⟩
  intro q hq hm hk
  let t := q.divisors.card
  have ht : 0 < t := card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hq.ne'⟩
  have htm : t ≤ 2^m := (Nat.card_divisors_le_self q).trans hm
  have hprod : (∏ p ∈ t.primeFactors, p^t.factorization p) = t :=
    Nat.prod_factorization_pow_eq_self ht.ne'
  change t ∈ _
  rw [← hprod]
  apply mem_vals m K t.primeFactors _ hk
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  have hd : p ∣ (∏ a ∈ q.primeFactors, (q.factorization a + 1)) := by
    rw [← Nat.card_divisors hq.ne']
    exact Nat.dvd_of_mem_primeFactors hp
  obtain ⟨a,ha,hpa⟩ := (pp.prime.dvd_finsetProd_iff _).mp hd
  have ha' := exponent_le hq hm (Nat.prime_of_mem_primeFactors ha)
  have hpb := Nat.le_of_dvd (Nat.zero_lt_succ (q.factorization a)) hpa
  have he := exponent_le ht htm pp
  exact mem_image.mpr ⟨(p,t.factorization p), mem_product.mpr
    ⟨mem_range.mpr (by dsimp; omega),mem_range.mpr (by dsimp; omega)⟩,rfl⟩
#print axioms values
end DivisorValues
namespace OMA.R_Erdos945_erdos_945_R2
theorem finite_values : H1 := DivisorValues.values
theorem of_short_gaps : H2 → type_of% @Erdos945.erdos_945 := main finite_values
#print axioms of_short_gaps
end OMA.R_Erdos945_erdos_945_R2