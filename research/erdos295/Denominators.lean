import FormalConjectures.ErdosProblems.«295»
import Mathlib

/-! Partial results for Erdos 295. FC 9097e2f90e66, Lean 4.33.1. -/
section

/- Chebyshev bounds give linear logarithmic mass in the interval (N, 5N/2]. -/

namespace Erdos295
open Filter Finset Chebyshev

private lemma theta_lower :
    ∀ᶠ n : ℕ in atTop, (9/10:ℝ) * Real.log 2 * n ≤ theta n := by
  have hc : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have ho := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).def
    (show 0 < Real.log 2 / 40 by positivity)
  filter_upwards [eventually_ge_atTop 2, tendsto_natCast_atTop_atTop.eventually ho] with n hn hh
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hr : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by linarith)
  have hb : Real.log n ≤ Real.log 2 / 40 * Real.sqrt n := by
    simpa only [← Real.sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg hl,
      abs_of_nonneg (Real.sqrt_nonneg _)] using hh
  have hu : Real.log (n+1:ℝ) ≤ 2*Real.log n := calc
    _ ≤ Real.log ((n:ℝ)^2) := Real.log_le_log (by positivity) (by nlinarith)
    _ = _ := by rw [Real.log_pow]; norm_num
  have he : Real.log (n+1:ℝ) + 2*Real.sqrt n*Real.log n ≤ Real.log 2/10*n := calc
    _ ≤ 4*Real.sqrt n*Real.log n := by nlinarith [mul_nonneg (sub_nonneg.mpr hr) hl]
    _ ≤ 4*Real.sqrt n*(Real.log 2/40*Real.sqrt n) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = Real.log 2/10 * (Real.sqrt n)^2 := by ring
    _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  linarith [theta_ge n]

private lemma sum_interval (a b : ℕ) (h : a ≤ b) :
    (∑ p ∈ (Ioc a b).filter Nat.Prime, Real.log p) = theta b - theta a := by
  have hs : Nat.primesLE a ⊆ Nat.primesLE b := by
    intro p hp
    obtain ⟨hp,hp'⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hp.trans h,hp'⟩
  have he : (Ioc a b).filter Nat.Prime = Nat.primesLE b \ Nat.primesLE a := by
    ext p
    by_cases hp : p.Prime <;> simp [Nat.mem_primesLE, hp, and_comm]
  rw [he, theta_eq_sum_primesLE_log, theta_eq_sum_primesLE_log, eq_sub_iff_add_eq]
  exact sum_sdiff hs

theorem prime_mass_explicit :
    ∀ᶠ N : ℕ in atTop, Real.log 2/10 * N ≤ ∑ p ∈ (Ioc N (5*N/2)).filter Nat.Prime, Real.log p := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp theta_lower
  filter_upwards [eventually_ge_atTop (max A 10)] with N hN
  let M := 5*N/2
  have hm : N ≤ M := by dsimp [M]; omega
  rw [sum_interval N M hm]
  have hu := theta_le_log4_mul_x (x:=(N:ℝ)) (Nat.cast_nonneg N)
  have hl := hA M (by omega)
  have he : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
  rw [he] at hu
  have hb : (7:ℝ)*N ≤ 3*M := by exact_mod_cast (show 7*N ≤ 3*M by dsimp [M]; omega)
  linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ Real.log 2 by positivity)]

theorem prime_mass :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c*N ≤ ∑ p ∈ (Ioc N (5*N/2)).filter Nat.Prime, Real.log p :=
  ⟨Real.log 2/10, by positivity, prime_mass_explicit⟩

end Erdos295
end

section

/- Distinct primes dividing members of a finite family have product
at most the product of that family, provided its elements are positive. -/

namespace Erdos295
open Finset

private theorem log_cover (A B : Finset ℕ) (V : ℕ)
    (hp : ∀ p ∈ A, Nat.Prime p) (hb : ∀ y ∈ B, 0 < y ∧ y ≤ V)
    (hd : ∀ p ∈ A, ∃ y ∈ B, p ∣ y) :
    (∑ p ∈ A, Real.log p) ≤ B.card * Real.log V := by
  have hA : 0 < ∏ p ∈ A, p := prod_pos (fun p h => (hp p h).pos)
  have hB : 0 < ∏ y ∈ B, y := prod_pos (fun y h => (hb y h).1)
  have hs : A ⊆ (∏ y ∈ B, y).primeFactors := by
    intro p h
    obtain ⟨y,hy,hpy⟩ := hd p h
    exact Nat.mem_primeFactors.mpr ⟨hp p h,hpy.trans (dvd_prod_of_mem id hy),hB.ne'⟩
  have hdiv : (∏ p ∈ A, p) ∣ ∏ y ∈ B, y :=
    (prod_dvd_prod_of_subset _ _ id hs).trans (Nat.prod_primeFactors_dvd _)
  have hle : (∏ p ∈ A, p) ≤ V^B.card :=
    (Nat.le_of_dvd hB hdiv).trans (prod_le_pow_card B id V (fun y h => (hb y h).2))
  rw [← Real.log_pow, ← Real.log_prod (fun p h => Nat.cast_ne_zero.mpr (hp p h).ne_zero)]
  have hh : (∏ p ∈ A, (p:ℝ)) = ↑(∏ p ∈ A, p) := by rw [Nat.cast_prod]
  rw [hh, ← Nat.cast_pow]
  exact Real.log_le_log (Nat.cast_pos.mpr hA) (Nat.cast_le.mpr hle)

/-- Omitted integers and long denominators together cover all prime
factors needed for the logarithmic mass in (N, 5N/2]. -/
theorem mass_upper (N Y : ℕ) (S : Finset ℕ) (hN : 1 ≤ N) (hY : N ≤ Y)
    (hbound : ∀ y ∈ S, y ≤ Y)
    (hcover : ∀ p ∈ S, N < p → p ≤ 5*N/2 → p.Prime → ∃ y ∈ S, 3*N ≤ y ∧ p ∣ y) :
    (∑ p ∈ (Ioc N (5*N/2)).filter Nat.Prime, Real.log p) ≤
      (((Ioc N (5*N/2) \ S).card + (S.filter (fun y => 3*N ≤ y)).card : ℕ) : ℝ) *
        Real.log (3*(Y:ℝ)) := by
  let A := (Ioc N (5*N/2)).filter Nat.Prime
  let miss := Ioc N (5*N/2) \ S
  let long := S.filter (fun y => 3*N ≤ y)
  have hb (y : ℕ) (hy : y ∈ miss ∪ long) : 0 < y ∧ y ≤ 3*Y := by
    rcases mem_union.mp hy with hh | hh
    · have := mem_Ioc.mp (Finset.mem_sdiff.mp hh).1
      omega
    · obtain ⟨hs,hl⟩ := mem_filter.mp hh
      have := hbound y hs
      omega
  have hd (p : ℕ) (hp : p ∈ A) : ∃ y ∈ miss ∪ long, p ∣ y := by
    obtain ⟨hi,hpp⟩ := mem_filter.mp hp
    by_cases hs : p ∈ S
    · obtain ⟨y,hy,hl,hpy⟩ := hcover p hs (mem_Ioc.mp hi).1 (mem_Ioc.mp hi).2 hpp
      exact ⟨y,mem_union_right _ (mem_filter.mpr ⟨hy,hl⟩),hpy⟩
    · exact ⟨p,mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,hs⟩),dvd_rfl⟩
  have hu := log_cover A (miss ∪ long) (3*Y) (fun _ hp => (mem_filter.mp hp).2) hb hd
  rw [Nat.cast_mul, Nat.cast_ofNat] at hu
  refine hu.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_union_le miss long)) ?_)
  exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3*Y by omega))

end Erdos295
end

section

/- A denominator equal to a large prime requires another denominator
divisible by that prime, even after allowing twice the prime. -/

namespace Erdos295
open Finset

lemma avoid_prime {p : ℕ} (hp : p.Prime) (T : Finset ℕ) (h : ∀ x ∈ T, ¬ p ∣ x) :
    ∃ a b : ℕ, ¬ p ∣ b ∧ (∑ x ∈ T, 1 / (x : ℝ)) = a / (b : ℝ) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0, 1, hp.not_dvd_one, by simp⟩
  | @insert x T hx ih =>
    obtain ⟨a, b, hb, hab⟩ := ih (fun y hy => h y (mem_insert_of_mem hy))
    have hn := h x (mem_insert_self ..)
    have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (fun e => hb (by simp [e]))
    have hx0 : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (fun e => hn (by simp [e]))
    refine ⟨b + a * x, x * b, by simpa [hp.dvd_mul] using And.intro hn hb, ?_⟩
    rw [sum_insert hx, hab, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    field_simp

theorem prime_divisor {N : ℕ} (hN : 4 ≤ N) {S : Finset ℕ} (hS : ∀ x ∈ S, N ≤ x)
    (hsum : ∑ x ∈ S, 1 / (x : ℝ) = 1) {p : ℕ} (hp : p.Prime) (hNp : N < p)
    (hpm : p ∈ S) : ∃ y ∈ S, 3 * N ≤ y ∧ p ∣ y := by
  by_contra! bad
  let T := (S.erase p).erase (2 * p)
  have avoid : ∀ x ∈ T, ¬ p ∣ x := by
    intro x hx hd
    obtain ⟨h2, hx⟩ := mem_erase.mp hx
    obtain ⟨h1, hx⟩ := mem_erase.mp hx
    have hxlo := hS x hx
    have hxhi : x < 3 * N := lt_of_not_ge (fun hh => bad x hx hh hd)
    obtain ⟨k, rfl⟩ := hd
    by_cases hk : 3 ≤ k
    · have := Nat.mul_le_mul_left p hk
      omega
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> omega
  obtain ⟨a, b, hb, hab⟩ := avoid_prime hp T avoid
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (fun e => hb (by simp [e]))
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hs := (sum_erase_add S (fun x => 1 / (x : ℝ)) hpm).trans hsum
  have eqn : ∃ c : ℕ, 0 < c ∧ c < p ∧ (a : ℝ) / b + c / (2 * (p : ℝ)) = 1 := by
    by_cases h2 : 2 * p ∈ S.erase p
    · rw [← sum_erase_add (S.erase p) (fun x => 1 / (x : ℝ)) h2, hab, Nat.cast_mul] at hs
      refine ⟨3, by omega, by omega, ?_⟩
      push_cast at hs ⊢
      convert hs using 1; ring
    · unfold T at hab
      rw [Finset.erase_eq_of_notMem h2] at hab
      rw [hab] at hs
      refine ⟨2, by omega, by omega, ?_⟩
      push_cast
      convert hs using 1; ring
  obtain ⟨c, hc0, hcp, he⟩ := eqn
  have eq : a * (2 * p) + c * b = b * (2 * p) := by
    field_simp at he
    rw [← mul_assoc, ← mul_assoc, mul_comm c b]
    exact_mod_cast he
  have hd : p ∣ c * b := by
    rw [Nat.dvd_add_iff_right (show p ∣ a * (2 * p) by simp [← mul_assoc]), eq]
    simp [← mul_assoc]
  exact (hcp.not_ge (Nat.le_of_dvd hc0 ((hp.dvd_mul.mp hd).resolve_right hb)))

end Erdos295
end

section

open Finset
namespace Erdos295
private lemma inv_succ (x : ℝ) (hx : 0 < x) :
    1/(x+1) ≤ Real.log (x+1) - Real.log x := by
  have hb := Real.log_le_sub_one_of_pos (show 0 < x/(x+1) by positivity)
  rw [Real.log_div hx.ne' (by positivity)] at hb
  have he : x/(x+1)-1 = -(1/(x+1)) := by field_simp; ring
  linarith

lemma envelope (N : ℕ) (hN : 0 < N) :
    ∑ x ∈ Icc N ⌊Real.exp 1 * N⌋₊, (Real.exp 1*(N:ℝ)/(x:ℝ) - 1) ≤ (N:ℝ)+4 := by
  let E := Real.exp 1 * (N:ℝ)
  let M := ⌊E⌋₊
  have hpos : (0:ℝ) < N := by exact_mod_cast hN
  have he : 0 < E := by dsimp [E]; positivity
  have hm : N ≤ M := Nat.le_floor (by dsimp [E]; nlinarith [Real.exp_one_gt_two])
  have hh (m : ℕ) (hnm : N ≤ m) :
      ∑ x ∈ Icc N m, (E/(x:ℝ)-1) ≤
      Real.exp 1-1 + E*(Real.log m - Real.log N) - ((m:ℝ)-N) := by
    induction m, hnm using Nat.le_induction with
    | base => simp [E, hpos.ne']
    | succ m hnm ih =>
      have hx : (0:ℝ) < m := by exact_mod_cast (hN.trans_le hnm)
      have h := mul_le_mul_of_nonneg_left (inv_succ m hx) he.le
      rw [mul_one_div] at h
      rw [sum_Icc_succ_top (by omega)]
      push_cast
      linarith
  have hmpos : (0:ℝ) < M := by exact_mod_cast hN.trans_le hm
  have hlog := Real.log_le_log hmpos (Nat.floor_le he.le)
  change Real.log (M:ℝ) ≤ Real.log (Real.exp 1 * (N:ℝ)) at hlog
  rw [Real.log_mul (Real.exp_ne_zero _) hpos.ne', Real.log_exp] at hlog
  have hle : E*(Real.log M-Real.log N) ≤ E :=
    mul_le_of_le_one_right he.le (by linarith)
  have hfloor : E < (M:ℝ)+1 := Nat.lt_floor_add_one _
  change (∑ x ∈ Icc N M, (E/(x:ℝ)-1)) ≤ (N:ℝ)+4
  linarith [hh M hm, Real.exp_one_lt_three]
end Erdos295
end

section

namespace Erdos295
open Finset

private lemma charge (A B T : Finset ℕ) (w : ℕ → ℝ) (hT : T ⊆ A \ B)
    (hA : ∀ i ∈ A \ B, 0 ≤ w i) (hw : ∀ i ∈ T, (1/20:ℝ) ≤ w i) :
    (T.card:ℝ)/20 + ∑ i ∈ A ∩ B, w i ≤ ∑ i ∈ A, w i := by
  have h : (T.card:ℝ) / 20 ≤ ∑ i ∈ A \ B, w i := calc
    _ = ∑ _i ∈ T, (1/20:ℝ) := by simp [div_eq_mul_inv]
    _ ≤ ∑ i ∈ T, w i := sum_le_sum hw
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hT (fun i hi _ => hA i hi)
  have he := sum_sdiff (f := w) (show A ∩ B ⊆ A from inter_subset_left)
  have hs : A \ (A ∩ B) = A \ B := by ext; simp
  rw [hs] at he
  linarith

theorem slack (N : ℕ) (S : Finset ℕ) (hn : 0<N)
    (hs : ∀ x ∈ S, N ≤ x) (hu : ∑ x ∈ S, 1/(x:ℝ)=1) :
    (((Ioc N (5*N/2) \ S).card + (S.filter (fun y => 3*N ≤ y)).card : ℕ):ℝ)
      ≤ 20*((S.card:ℝ)-(Real.exp 1-1)*N+4) := by
  let E := Real.exp 1 * (N:ℝ)
  let w (x : ℕ) := E/(x:ℝ)-1
  let J := Icc N ⌊E⌋₊
  let U := Ioc N (5*N/2) \ S
  let V := S.filter (fun y => 3*N ≤ y)
  have hn' : (0:ℝ)<N := Nat.cast_pos.mpr hn
  have el : 2.7 * (N:ℝ) ≤ E :=
    mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_gt_d9]) hn'.le
  have eu : E ≤ 2.8 * (N:ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) hn'.le
  have ep : 0 ≤ E := by linarith
  have hU (i : ℕ) (hi : i ∈ U) : i ∈ J \ S ∧ 1/20 ≤ w i := by
    obtain ⟨hi,hni⟩ := mem_sdiff.mp hi
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hi
    have ip : (0:ℝ) < i := Nat.cast_pos.mpr (hn.trans hl)
    have hb : 2*(i:ℝ) ≤ 5*(N:ℝ) := by exact_mod_cast (show 2*i ≤ 5*N by omega)
    have hf : i ≤ ⌊E⌋₊ := Nat.le_floor (by linarith)
    refine ⟨mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hl.le,hf⟩,hni⟩,?_⟩
    have : (21/20:ℝ) ≤ E/i := (le_div_iff₀ ip).2 (by linarith)
    dsimp [w]; linarith
  have hV (i : ℕ) (hi : i ∈ V) : i ∈ S \ J ∧ 1/20 ≤ -w i := by
    obtain ⟨his,hl⟩ := mem_filter.mp hi
    have hb : 3*(N:ℝ) ≤ i := by exact_mod_cast hl
    have ip : (0:ℝ) < i := by linarith
    have hf : ⌊E⌋₊ < i := (Nat.floor_lt ep).2 (by linarith)
    refine ⟨mem_sdiff.mpr ⟨his,fun h => not_le.mpr hf (mem_Icc.1 h).2⟩,?_⟩
    have : E/i ≤ (19/20:ℝ) := (div_le_iff₀ ip).2 (by linarith)
    dsimp [w]; linarith
  have hj (i : ℕ) (hi : i ∈ J \ S) : 0 ≤ w i := by
    obtain ⟨hnl,hfl⟩ := mem_Icc.1 (mem_sdiff.1 hi).1
    have ip : (0:ℝ) < i := Nat.cast_pos.mpr (hn.trans_le hnl)
    have hle : (i:ℝ) ≤ E := (Nat.cast_le.2 hfl).trans (Nat.floor_le ep)
    exact sub_nonneg.2 ((le_div_iff₀ ip).2 (by simpa using hle))
  have hsj (i : ℕ) (hi : i ∈ S \ J) : 0 ≤ -w i := by
    obtain ⟨his,hij⟩ := mem_sdiff.1 hi
    have hn' := hs i his
    have ip : (0:ℝ) < i := Nat.cast_pos.mpr (hn.trans_le hn')
    have hf : ⌊E⌋₊ < i := lt_of_not_ge (fun h => hij (mem_Icc.2 ⟨hn',h⟩))
    have hlt : E < (i:ℝ) := (Nat.floor_lt ep).1 hf
    exact neg_nonneg.2 (sub_nonpos.2 ((div_le_iff₀ ip).2 (by simpa using hlt.le)))
  have h1 := charge J S U w (fun i hi => (hU i hi).1) hj (fun i hi => (hU i hi).2)
  have h2 := charge S J V (fun i => -w i) (fun i hi => (hV i hi).1) hsj (fun i hi => (hV i hi).2)
  rw [inter_comm S J,sum_neg_distrib,sum_neg_distrib] at h2
  have h3 : ∑ i ∈ J, w i ≤ (N:ℝ)+4 := envelope N hn
  have h4 : ∑ i ∈ S, w i = E-S.card := by
    simp only [w, sum_sub_distrib, div_eq_mul_inv, ← mul_sum, sum_const, nsmul_eq_mul,mul_one]
    simp only [one_div] at hu
    rw [hu,mul_one]
  change ((U.card+V.card:ℕ):ℝ) ≤ _
  rw [Nat.cast_add]
  dsimp [E] at h4
  linarith
end Erdos295
end

section
open Filter Finset
namespace Erdos295

theorem denominator_tradeoff :
    ∀ᶠ N : ℕ in atTop, ∀ (Y : ℕ) (S : Finset ℕ), N ≤ Y →
      (∀ y ∈ S, N ≤ y ∧ y ≤ Y) → (∑ y ∈ S, 1/(y:ℝ)) = 1 →
      (Real.log 2/200) * N ≤ ((S.card:ℝ)-(Real.exp 1-1)*N+4)*Real.log (3*(Y:ℝ)) := by
  filter_upwards [prime_mass_explicit, eventually_ge_atTop 4] with N hm hN Y S hY hs hu
  have hlo : ∀ x ∈ S, N ≤ x := fun x hx => (hs x hx).1
  have hhi : ∀ x ∈ S, x ≤ Y := fun x hx => (hs x hx).2
  have ha := mass_upper N Y S (by omega) hY hhi
    (fun p hpm hNp _ hp => prime_divisor hN hlo hu hp hNp hpm)
  have hl : 0 ≤ Real.log (3*(Y:ℝ)) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3*Y by omega))
  have hb := mul_le_mul_of_nonneg_right (slack N S (by omega) hlo hu) hl
  have hh := (hm.trans ha).trans hb
  linarith only [hh]

end Erdos295
end

section
open Filter Finset
namespace Erdos295

/-- A bounded excess forces an exponential denominator even with no
optimality condition on the chosen representation. -/
theorem near_lower (C : ℝ) (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ (Y : ℕ) (S : Finset ℕ), N ≤ Y →
      (∀ y ∈ S, N ≤ y ∧ y ≤ Y) → (∑ y ∈ S, 1/(y:ℝ)) = 1 →
      (S.card:ℝ) ≤ (Real.exp 1-1)*N+C →
      (Real.log 2/(400*(C+4)))*N ≤ Real.log Y ∧
        (S.filter (fun y => 3*N ≤ y)).card ≤ ⌈20*(C+4)⌉₊ := by
  filter_upwards [denominator_tradeoff, eventually_ge_atTop 4] with N h hN Y S hY hs hu hk
  have hlo : ∀ x ∈ S, N ≤ x := fun x hx => (hs x hx).1
  have hsl := slack N S (by omega) hlo hu
  have hx : (3:ℝ) ≤ Y := by exact_mod_cast (show 3 ≤ Y by omega)
  have hz : 0 ≤ Real.log (3*(Y:ℝ)) := Real.log_nonneg (by linarith)
  have hb : Real.log (3*(Y:ℝ)) ≤ 2*Real.log Y := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<3) hx]
  constructor
  · have hh := (h Y S hY hs hu).trans
      (mul_le_mul_of_nonneg_right (show (S.card:ℝ)-(Real.exp 1-1)*N+4 ≤ C+4 by linarith) hz)
    have hh' := hh.trans (mul_le_mul_of_nonneg_left hb (by linarith))
    rw [div_mul_eq_mul_div,div_le_iff₀ (show 0 < 400*(C+4) by linarith)]
    linarith only [hh']
  · apply Nat.cast_le (α := ℝ) |>.mp
    refine le_trans ?_ (Nat.le_ceil (20*(C+4)))
    rw [Nat.cast_add] at hsl
    linarith [Nat.cast_nonneg (α := ℝ) (Ioc N (5*N/2) \ S).card]

end Erdos295
end

section

/- An exponential bound when only finitely many denominators exceed a cutoff. -/

namespace Erdos295
open Finset

/-- Clearing the least remaining denominator at most squares the scaled
clearing factor. -/
theorem residual_bound (r D : ℕ) (T : Finset ℕ) (hD : 0 < D)
    (hT : ∀ x ∈ T, 0 < x) (hc : T.card ≤ r)
    (hz : ∃ z : ℤ, (D : ℝ) * (∑ x ∈ T, 1 / (x : ℝ)) = z) :
    ∀ y ∈ T, y ≤ (r * D) ^ (2 ^ r) := by
  induction r generalizing D T with
  | zero => simp [card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)]
  | succ r ih =>
    intro y hy
    let x := T.min' ⟨y, hy⟩
    have hx : x ∈ T := min'_mem _ _
    have hxp : (0 : ℝ) < x := by exact_mod_cast hT x hx
    have hdp : (0 : ℝ) < D := by exact_mod_cast hD
    obtain ⟨z, he⟩ := hz
    have hzpos : (0 : ℝ) < z := by
      rw [← he]
      apply mul_pos hdp
      exact sum_pos (fun i hi => one_div_pos.mpr (Nat.cast_pos.mpr (hT i hi))) ⟨y, hy⟩
    have hz1 : (1 : ℝ) ≤ z := by
      have : (0 : ℤ) < z := by exact_mod_cast hzpos
      exact_mod_cast (show 1 ≤ z by omega)
    have hs : (∑ i ∈ T, 1 / (i : ℝ)) ≤ (↑(r + 1) : ℝ) / x := calc
      _ ≤ ∑ _i ∈ T, 1 / (x : ℝ) := sum_le_sum fun i hi =>
        one_div_le_one_div_of_le hxp (Nat.cast_le.mpr (min'_le _ _ hi))
      _ = (T.card : ℝ) / x := by simp [div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) hxp.le
    have hxmin : x ≤ (r + 1) * D := by
      have h := hz1.trans (he.symm.le.trans (mul_le_mul_of_nonneg_left hs hdp.le))
      rw [← mul_div_assoc, le_div_iff₀ hxp, one_mul, mul_comm] at h
      exact_mod_cast h
    by_cases hyx : y = x
    · rw [hyx]
      exact hxmin.trans (le_self_pow (Nat.mul_pos (Nat.succ_pos r) hD) (by positivity))
    have hz' : ∃ w : ℤ, (↑(D * x) : ℝ) * (∑ i ∈ T.erase x, 1 / (i : ℝ)) = w := by
      refine ⟨x * z - D, ?_⟩
      rw [Nat.cast_mul, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ← he,
        ← sum_erase_add T (fun i => 1 / (i : ℝ)) hx]
      field_simp
      ring
    have hh := ih (D * x) (T.erase x) (Nat.mul_pos hD (hT x hx))
      (fun i hi => hT i (mem_of_mem_erase hi)) (by rw [card_erase_of_mem hx]; omega) hz'
      y (mem_erase.mpr ⟨hyx, hy⟩)
    have hstep : r * (D * x) ≤ ((r + 1) * D) ^ 2 := by
      rw [← mul_assoc, pow_two]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right D (Nat.le_succ r)) hxmin
    refine hh.trans ((Nat.pow_le_pow_left hstep _).trans_eq ?_)
    rw [← pow_mul, pow_succ']

/-- Clear the small denominators at once using their common multiple. -/
theorem denominator_le (N r : ℕ) (S : Finset ℕ)
    (hS : ∀ x ∈ S, 0 < x) (hu : ∑ x ∈ S, 1 / (x : ℝ) = 1)
    (hc : (S.filter (fun y => 3 * N ≤ y)).card ≤ r) :
    ∀ y ∈ S, y ≤ max (3 * N) ((r * Nat.lcmUpto (3 * N)) ^ (2 ^ r)) := by
  let D := Nat.lcmUpto (3 * N)
  let T := S.filter (fun y => 3 * N ≤ y)
  have hd : 0 < D := Nat.lcmUpto_pos _
  have ht : T ⊆ S := filter_subset _ _
  have he : (D : ℝ) * (∑ i ∈ S \ T, 1 / (i : ℝ)) = ↑(∑ i ∈ S \ T, D / i) := by
    rw [mul_sum, Nat.cast_sum]
    apply sum_congr rfl
    intro i hi
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hi
    have hil : i < 3 * N := lt_of_not_ge (fun hh => hn (mem_filter.mpr ⟨hm, hh⟩))
    have hiD : i ∣ D := dvd_lcm (f := id) (mem_Icc.mpr ⟨hS i hm, hil.le⟩)
    rw [Nat.cast_div hiD (Nat.cast_ne_zero.mpr (hS i hm).ne'), mul_one_div]
  have hz : ∃ z : ℤ, (D : ℝ) * (∑ x ∈ T, 1 / (x : ℝ)) = z := by
    refine ⟨(D : ℤ) - ↑(∑ i ∈ S \ T, D / i), ?_⟩
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ← he, eq_sub_iff_add_eq,
      ← mul_add, add_comm, sum_sdiff ht, hu, mul_one]
  intro y hy
  by_cases h : 3 * N ≤ y
  · exact le_max_of_le_right (residual_bound r D T hd (fun x hx => hS x (ht hx))
      hc hz y (mem_filter.mpr ⟨hy, h⟩))
  · exact le_max_of_le_left (le_of_not_ge h)

theorem log_denominator_le (N r : ℕ) (S : Finset ℕ) (hN : 0 < N)
    (hS : ∀ x ∈ S, N ≤ x) (hu : ∑ x ∈ S, 1 / (x : ℝ) = 1)
    (hc : (S.filter (fun y => 3 * N ≤ y)).card ≤ r) :
    ∀ y ∈ S, Real.log (y : ℝ) ≤ (2 ^ r : ℕ) * (Real.log ((r : ℝ) + 1) + 21 * (N : ℝ)) := by
  let D := Nat.lcmUpto (3 * N)
  have hd : 0 < D := Nat.lcmUpto_pos _
  have hd' : 3 * N ≤ D :=
    Nat.le_of_dvd hd (dvd_lcm (f := id) (mem_Icc.mpr ⟨by omega, le_rfl⟩))
  have hlog : Real.log (D : ℝ) ≤ 21 * (N : ℝ) := by
    rw [← Chebyshev.psi_eq_log_lcmUpto]
    refine (Chebyshev.psi_le_const_mul_self (by positivity)).trans ?_
    have h4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    push_cast
    nlinarith [show (0 : ℝ) ≤ N by positivity]
  intro y hy
  have hmax := denominator_le N r S (fun x hx => hN.trans_le (hS x hx)) hu hc y hy
  have hy' : y ≤ ((r + 1) * D) ^ (2 ^ r) := by
    refine hmax.trans (max_le ?_ ?_)
    · exact hd'.trans ((Nat.le_mul_of_pos_left D (Nat.succ_pos r)).trans
        (le_self_pow (Nat.mul_pos (Nat.succ_pos r) hd) (by positivity)))
    · exact Nat.pow_le_pow_left (Nat.mul_le_mul_right D (Nat.le_succ r)) _
  have hbound := Real.log_le_log (Nat.cast_pos.mpr (hN.trans_le (hS y hy)))
    (Nat.cast_le.mpr hy')
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Real.log_mul (by positivity) (by positivity)] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_left (add_le_add_right hlog _) (by positivity))


end Erdos295
end

section

/- H1 bounds the additive excess in terms of the largest denominator.
H2 asks for a replacement with subexponential denominators at bounded
additive cost whenever the minimum length is within a fixed excess.
If the original limit holds then H2 is vacuous for each fixed excess.
-/

namespace OMA.R_Erdos295_erdos_295_R2
open Filter Erdos295

def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ (Y : ℕ) (S : Finset ℕ),
    N ≤ Y → (∀ y ∈ S, N ≤ y ∧ y ≤ Y) → (∑ y ∈ S, 1 / (y : ℝ)) = 1 →
    c * N ≤ ((S.card : ℝ) - (Real.exp 1 - 1) * N + 4) * Real.log (3 * (Y : ℝ))

def H2 : Prop :=
  ∀ C : ℝ, ∃ B : ℝ, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
    (k N : ℝ) - (Real.exp 1 - 1) * N ≤ C →
    ∃ (Y : ℕ) (S : Finset ℕ), N ≤ Y ∧ (∀ y ∈ S, N ≤ y ∧ y ≤ Y) ∧
      (∑ y ∈ S, 1 / (y : ℝ)) = 1 ∧ (S.card : ℝ) ≤ k N + B ∧
      Real.log (3 * (Y : ℝ)) ≤ δ * N

theorem main : H1 → H2 → type_of% @Erdos295.erdos_295 := by
  rintro ⟨c, hc, hlarge⟩ hcompress
  refine tendsto_atTop.mpr ?_
  intro C
  obtain ⟨B, hB⟩ := hcompress C
  let A := |C + B + 4| + 1
  have hA : 0 < A := by unfold A; positivity
  filter_upwards [hlarge, hB (c / A) (div_pos hc hA), eventually_ge_atTop 1]
    with N hl hr hN
  by_contra! hsmall
  obtain ⟨Y, S, hY, hS, hs, hcard, hlog⟩ := hr hsmall.le
  have hpos : 0 < Real.log (3 * (Y : ℝ)) := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ Y := by exact_mod_cast hN.trans hY
    linarith
  have hexcess : (S.card : ℝ) - (Real.exp 1 - 1) * N + 4 < A := by
    unfold A
    linarith [le_abs_self (C + B + 4)]
  apply lt_irrefl (c * (N : ℝ))
  calc
    _ ≤ ((S.card : ℝ) - (Real.exp 1 - 1) * N + 4) * Real.log (3 * (Y : ℝ)) :=
      hl Y S hY hS hs
    _ < A * Real.log (3 * (Y : ℝ)) := mul_lt_mul_of_pos_right hexcess hpos
    _ ≤ A * (c / A * N) := mul_le_mul_of_nonneg_left hlog hA.le
    _ = _ := by rw [← mul_assoc, mul_div_cancel₀ _ hA.ne']

end OMA.R_Erdos295_erdos_295_R2
end
open Filter Finset
namespace Erdos295
theorem near_sandwich (C : ℝ) (hc : 0 ≤ C) :
    let r := ⌈20*(C+4)⌉₊
    ∀ᶠ N : ℕ in atTop, ∀ (Y : ℕ) (S : Finset ℕ), Y ∈ S →
      (∀ y ∈ S, N ≤ y ∧ y ≤ Y) → (∑ y ∈ S, 1/(y:ℝ)) = 1 →
      (S.card:ℝ) ≤ (Real.exp 1-1)*N+C →
      (Real.log 2/(400*(C+4)))*N ≤ Real.log Y ∧
        Real.log Y ≤ (2^r:ℕ) * (Real.log ((r:ℝ)+1) + 21*(N:ℝ)) := by
  dsimp only
  filter_upwards [near_lower C hc, eventually_gt_atTop 0] with N hl hN Y S hY hs hu hk
  obtain ⟨ha,hb⟩ := hl Y S (hs Y hY).1 hs hu hk
  exact ⟨ha, log_denominator_le N _ S hN (fun i hi => (hs i hi).1) hu hb Y hY⟩
end Erdos295
namespace OMA.R_Erdos295_erdos_295_R2
theorem h1_proved : H1 := ⟨Real.log 2/200, by positivity, Erdos295.denominator_tradeoff⟩
theorem of_compression : H2 → type_of% @Erdos295.erdos_295 := main h1_proved
end OMA.R_Erdos295_erdos_295_R2
#print axioms Erdos295.denominator_tradeoff
#print axioms Erdos295.near_sandwich
#print axioms OMA.R_Erdos295_erdos_295_R2.of_compression
