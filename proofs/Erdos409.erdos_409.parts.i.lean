import FormalConjectures.ErdosProblems.«409»
import Mathlib

/-!
A finite determinant and a uniform bound for the first prime time.
Credit: @caolvchong218. Developed with OpenAI Codex.

The matrix entries require divisor information only up to n. The value is
one integer determinant, involving neither orbit iteration nor minimization.
Wouter van Doorn gave the square-root order upper bound in the forum.
The explicit estimate here improves the constant 4 recorded at
https://erdosproblems.ai/wiki/research/prime_basins_phi_plus_one .
No assertion is made about the optimal growth of the worst-case time or
about prime basins. The estimate is included to address the upper-bound
interpretation of the original problem.
-/

namespace Direct409
open Finset
noncomputable section

def A (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
  fun i j => (if j = i then 1 else 0) -
    if j.val = i.val.totient+1 ∧ j.val < i.val then 1 else 0

def b (n : ℕ) (i : Fin (n+1)) : ℤ := if i.val.totient+1 < i.val then 1 else 0

def D (n : ℕ) : ℕ :=
  if n = 1 then 1 else (((A n).updateCol (Fin.last n) (b n)).det).toNat

lemma detA (n : ℕ) : (A n).det = 1 := by
  have hl : (A n).IsLowerTriangular := by
    intro i j hij
    have hlt : i.val < j.val := hij
    have hn : j ≠ i := by intro he; subst j; omega
    simp only [A,if_neg hn,if_neg (show ¬ (j.val = i.val.totient+1 ∧ j.val < i.val) by omega),sub_zero]
  rw [Matrix.det_of_isLowerTriangular _ hl]
  simp [A]

def v (n : ℕ) := (A n).cramer (b n)
lemma balance (n : ℕ) (i : Fin (n+1)) :
    v n i - ∑ j : Fin (n+1), (if j.val = i.val.totient+1 ∧ j.val < i.val
      then v n j else 0) = b n i := by
  have hh := congrFun (Matrix.mulVec_cramer (A n) (b n)) i
  rw [detA, one_smul] at hh
  change ∑ j, A n i j * v n j = _ at hh
  simpa only [A,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,
    sum_ite_eq',mem_univ,if_true] using hh

def times (m : ℕ) : Set ℕ := {i | ((fun x : ℕ => x.totient+1)^[i] m).Prime}

lemma step {m l : ℕ} (hn : ¬m.Prime) (h : IsLeast (times (m.totient+1)) l) :
    IsLeast (times m) (l+1) := by
  refine ⟨?_,?_⟩
  · simpa [times,Function.iterate_succ_apply] using h.1
  · intro i hi
    cases i with
    | zero => exact (hn hi).elim
    | succ i =>
      exact Nat.succ_le_succ (h.2 (by simpa [times,Function.iterate_succ_apply] using hi))

lemma exact_time (n m : ℕ) (hm : 2 ≤ m) (hn : m < n+1) :
    ∃ l : ℕ, v n ⟨m,hn⟩ = l ∧ IsLeast (times m) l := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    let i : Fin (n+1) := ⟨m,hn⟩
    have hv := balance n i
    change v n i - ∑ j : Fin (n+1), (if j.val = m.totient+1 ∧ j.val < m
      then v n j else 0) = (if m.totient+1 < m then 1 else 0) at hv
    by_cases hp : m.Prime
    · have he := (Nat.totient_eq_iff_prime (show 0 < m by omega)).2 hp
      have ht : m.totient+1 = m := by omega
      have hh (j : Fin (n+1)) : ¬ (j.val = m.totient+1 ∧ j.val < m) := by omega
      simp only [hh,if_false,sum_const_zero,sub_zero,if_neg (show ¬m.totient+1 < m by omega)] at hv
      exact ⟨0,hv,hp,fun _ _ => Nat.zero_le _⟩
    · have he := mt (Nat.totient_eq_iff_prime (show 0 < m by omega)).1 hp
      have ht := Nat.totient_lt m (by omega)
      have hg := Nat.totient_pos.mpr (show 0 < m by omega)
      have hl : m.totient+1 < m := by omega
      let j' : Fin (n+1) := ⟨m.totient+1,hl.trans hn⟩
      obtain ⟨l,heq,hmin⟩ := ih (m.totient+1) hl (by omega) (hl.trans hn)
      have hh (j : Fin (n+1)) : (j.val = m.totient+1 ∧ j.val < m) ↔ j = j' := by
        rw [Fin.ext_iff]
        change _ ↔ j.val = m.totient+1
        omega
      simp only [hh,sum_ite_eq',mem_univ,if_true,if_pos hl] at hv
      refine ⟨l+1,?_,step hp hmin⟩
      change v n i = ↑(l+1)
      change v n j' = ↑l at heq
      omega

theorem direct (n : ℕ) (hn : 0 < n) : IsLeast (times n) (D n) := by
  by_cases he : n = 1
  · subst n
    simp only [D,↓reduceIte]
    exact step Nat.not_prime_one ⟨by norm_num [times],fun _ _ => Nat.zero_le _⟩
  obtain ⟨l,hh,hl⟩ := exact_time n n (by omega) (Nat.lt_succ_self n)
  change v n (Fin.last n) = ↑l at hh
  rw [v,Matrix.cramer_apply] at hh
  simpa [D,he,hh] using hl
end
end Direct409

namespace Rank409

def F (n : ℕ) : ℕ := n.totient + 1

theorem deficit {p : ℕ} (hp : p.Prime) (q : ℕ) :
    (p*q).totient + q ≤ p*q := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    by_cases h0 : q = 0
    · simp [h0]
    by_cases h : p ∣ q
    · rw [Nat.totient_mul_of_prime_of_dvd hp h]
      obtain ⟨k, rfl⟩ := h
      have hk : 0 < k := by cases k <;> simp_all
      have hl : k < p*k := by nlinarith [hp.two_le]
      simpa [mul_add] using Nat.mul_le_mul_left p (ih k hl)
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
      have hu := Nat.mul_le_mul_left (p-1) (Nat.totient_le q)
      have he : p-1+1=p := by have := hp.two_le; omega
      nlinarith

theorem wide {p q : ℕ} (hp : p.Prime) (hn : 64 ≤ p*q) (hw : 5*p ≤ q) :
    (F (p*q)).sqrt < (p*q).sqrt := by
  let k := (p*q).sqrt
  have hk : 8 ≤ k := Nat.le_sqrt.mpr hn
  have hl : k*k ≤ p*q := Nat.sqrt_le _
  have hu : p*q < (k+1)*(k+1) := Nat.lt_succ_sqrt _
  have hq : 2*k+2 ≤ q := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right q hw]
  apply Nat.sqrt_lt.mpr
  change (p*q).totient + 1 < k*k
  nlinarith [deficit hp q]

theorem prime_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p<q) :
    F (p*q) + p + q = p*q + 2 := by
  have hd : ¬p ∣ q := by
    intro h
    have := (Nat.dvd_prime hq).mp h
    have := hp.two_le
    omega
  have h1 : p-1+1=p := by have := hp.two_le; omega
  have h2 : q-1+1=q := by have := hq.two_le; omega
  rw [F, Nat.totient_mul_of_prime_of_not_dvd hp hd, Nat.totient_prime hq]
  nlinarith

theorem pair_drop {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h2 : 2<p) (hgap : p+2 < q) :
    (F (p*q)).sqrt < (p*q).sqrt := by
  let k := (p*q).sqrt
  have hl : k*k ≤ p*q := Nat.sqrt_le _
  have hu : p*q < (k+1)*(k+1) := Nat.lt_succ_sqrt _
  have hh := prime_pair hp hq (by omega)
  have he : p+q > 2*k := by
    by_contra! hw
    nlinarith
  have hs : 2*k+2 ≤ p+q := by
    have := hp.eq_two_or_odd
    have := hq.eq_two_or_odd
    omega
  apply Nat.sqrt_lt.mpr
  change F (p*q) < k*k
  by_cases h : p+q = 2*k+2
  · nlinarith
  · have : 2*k+3 ≤ p+q := by omega
    nlinarith



theorem twin_drop {p : ℕ} (hp : p.Prime) (hq : (p+2).Prime) (h : 10 ≤ p) :
    (F (F (F (p*(p+2))))).sqrt + 3 ≤ (p*(p+2)).sqrt := by
  have h1 := prime_pair hp hq (by omega)
  have he : F (p*(p+2)) = p*p := by nlinarith
  rw [he]
  have he2 : F (p*p) = p*(p-1)+1 := by
    rw [F, Nat.totient_mul_of_prime_of_dvd hp (dvd_refl _), Nat.totient_prime hp]
  rw [he2]
  have hm : p % 3 = 2 := by
    have ha : ¬3 ∣ p := fun h' => by
      have := (Nat.dvd_prime hp).mp h'
      omega
    have hb : ¬3 ∣ p+2 := fun h' => by
      have := (Nat.dvd_prime hq).mp h'
      omega
    omega
  have hm' : (p-1) % 3 = 1 := by omega
  have hd : 3 ∣ p*(p-1)+1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.mul_mod, hm, hm']
  obtain ⟨t, ht⟩ := hd
  rw [ht]
  have ha := deficit (show Nat.Prime 3 by norm_num) t
  have hb : p ≤ (p*(p+2)).sqrt := Nat.le_sqrt.mpr (by nlinarith)
  have hc : (F (3*t)).sqrt < p-2 := by
    apply Nat.sqrt_lt.mpr
    change (3*t).totient+1 < (p-2)*(p-2)
    have hs : p-2+2=p := by omega
    have hs' : p-1+1=p := by omega
    nlinarith
  omega



theorem drop (n : ℕ) (hn : 64 ≤ n) (hcomp : ¬n.Prime) :
    (F n).sqrt < n.sqrt ∨ (F (F (F n))).sqrt + 3 ≤ n.sqrt := by
  let p := n.minFac
  let q := n / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have he : p*q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hpq : p ≤ q := Nat.minFac_le_div (by omega) hcomp
  have hm : 64 ≤ p*q := by omega
  rw [← he]
  by_cases hw : 5*p ≤ q
  · exact Or.inl (wide hp hm hw)
  have h2 : 5 ≤ p := by
    have := hp.eq_two_or_odd
    by_contra! ht
    have : p ≤ 3 := by omega
    nlinarith
  have hq : q.Prime := by
    by_contra h
    have ht : q.minFac^2 ≤ q := Nat.minFac_sq_le_self (by omega) h
    have ht' : p ≤ q.minFac := by
      apply Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q ≠ 1)).two_le
      rw [← he]
      exact dvd_mul_of_dvd_right (Nat.minFac_dvd q) _
    nlinarith
  by_cases hEq : q=p
  · left
    rw [hEq]
    have h : (F (p*p)).sqrt < p := Nat.sqrt_lt.mpr (by
      unfold F
      have hh := deficit hp p
      omega)
    exact lt_of_lt_of_le h (Nat.le_sqrt.mpr le_rfl)
  by_cases hTwin : q=p+2
  · right
    rw [hTwin] at hq hm ⊢
    exact twin_drop hp hq (by
      have hl : 8 ≤ p := by nlinarith
      have ho := hp.eq_two_or_odd
      have hn9 : p ≠ 9 := by rintro h; rw [h] at hp; norm_num at hp
      omega)
  left
  exact pair_drop hp hq (by omega) (by
    have := hp.eq_two_or_odd
    have := hq.eq_two_or_odd
    omega)

set_option maxRecDepth 10000 in
theorem small : ∀ t : Fin 64, 2 ≤ t.val →
    (F^[t.val.sqrt - 1] t.val).Prime := by
  decide +kernel

theorem two_F {n : ℕ} (hn : 2 ≤ n) : 2 ≤ F n := by
  have ht := Nat.totient_pos.mpr (by omega : 0 < n)
  unfold F
  omega

theorem sharp (n : ℕ) (hn : 2 ≤ n) :
    ∃ i < n.sqrt, ((fun x : ℕ => x.totient + 1)^[i] n).Prime := by
  change ∃ i < n.sqrt, (F^[i] n).Prime
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hs : 1 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
    by_cases hp : n.Prime
    · exact ⟨0, by omega, hp⟩
    by_cases h : n < 64
    · exact ⟨n.sqrt-1, by omega, small ⟨n,h⟩ hn⟩
    have lt_from : ∀ t : ℕ, t.sqrt < n.sqrt → t < n := fun _ ht =>
      lt_of_lt_of_le (Nat.sqrt_lt.mp ht) (Nat.sqrt_le n)
    rcases drop n (by omega) hp with h1 | h3
    · obtain ⟨i, hi, hf⟩ := ih (F n) (lt_from _ h1) (two_F hn)
      exact ⟨i+1, by omega, by rwa [Function.iterate_succ_apply]⟩
    · obtain ⟨i, hi, hf⟩ := ih (F (F (F n))) (lt_from _ (by omega)) (two_F (two_F (two_F hn)))
      exact ⟨i+1+1+1, by omega, by simpa only [Function.iterate_succ_apply] using hf⟩

end Rank409

noncomputable def OMA.answer : ℕ → ℕ := Direct409.D

theorem OMA.time_lt_sqrt (n : ℕ) (hn : 2 ≤ n) : OMA.answer n < n.sqrt := by
  obtain ⟨i, hi, hf⟩ := Rank409.sharp n hn
  exact lt_of_le_of_lt ((Direct409.direct n (by omega)).2 hf) hi

theorem OMA.solution : Erdos409.erdos_409.parts.i.answer = OMA.answer →
    type_of% @Erdos409.erdos_409.parts.i := by
  intro h
  rw [h]
  exact Direct409.direct
