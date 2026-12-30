import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
A Lucas trace certificate for both signs of c * 5^N ± 1.
If the penultimate trace satisfies t^2+t=1, every prime divisor p of q
satisfies 5^N ∣ p-1 or 5^N ∣ p+1. This makes the square-root test uniform.
-/
namespace Twin10
open Polynomial

def step (q x : ℕ) : ℕ :=
  let s := x*x % q
  x * ((s + (q-5)) * s + 5) % q

def walk (q x : ℕ) : ℕ → ℕ
  | 0 => x
  | k+1 => step q (walk q x k)

def check (q x k : ℕ) : Bool :=
  let v := walk q x k
  (v*v+v) % q == 1

section Field
variable {K : Type} [Field K]

lemma trace_five (y : K) (hy : y ≠ 0) :
    (y+y⁻¹)*(((y+y⁻¹)*(y+y⁻¹)-5)*((y+y⁻¹)*(y+y⁻¹))+5) =
    y^5 + (y^5)⁻¹ := by
  field_simp
  ring

lemma cyclo (y : K) (hy : y ≠ 0)
    (h : (y+y⁻¹)*(y+y⁻¹)+(y+y⁻¹) = 1) :
    y^5 = 1 ∧ (y = 1 → (5 : K) = 0) := by
  have e : y^4+y^3+y^2+y+1=0 := by
    field_simp at h
    linear_combination h
  refine ⟨?_,?_⟩
  · linear_combination (y-1)*e
  · intro a
    rw [a] at e
    linear_combination e

lemma trace_root [IsAlgClosed K] (t : K) :
    ∃ y : K, y ≠ 0 ∧ y + y⁻¹ = t := by
  let P : K[X] := X * (X-C t) + 1
  have d : P.degree ≠ 0 := by
    have e : (X * (X-C t) : K[X]).degree = 2 := by
      rw [degree_mul,degree_X,degree_X_sub_C]
      norm_num
    unfold P
    rw [degree_add_eq_left_of_degree_lt (by rw [degree_one,e]; decide), e]
    decide
  obtain ⟨y,h⟩ := IsAlgClosed.exists_root P d
  have eq : y * (y - t) + 1 = 0 := by simpa [P, IsRoot] using h
  have hy : y ≠ 0 := by intro a; simp [a] at eq
  refine ⟨y,hy,?_⟩
  field_simp
  linear_combination eq

lemma cast_rem_trace {q : ℕ} (hq : (q : K) = 0) (v : ℕ) :
    ((v % q : ℕ) : K) = v := by
  have e := congrArg (fun a : ℕ => (a : K)) (Nat.mod_add_div v q)
  simpa only [Nat.cast_add,Nat.cast_mul,hq,zero_mul,add_zero] using e

lemma walk_cast {q x : ℕ} (large : 5 ≤ q) (hq : (q : K) = 0)
    {y : K} (hy : y ≠ 0) (start : y + y⁻¹ = x) (k : ℕ) :
    (walk q x k : K) = y^(5^k) + (y^(5^k))⁻¹ := by
  induction k with
  | zero => simpa [walk] using start.symm
  | succ k ih =>
    rw [walk,step]
    rw [cast_rem_trace hq]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub large,cast_rem_trace hq,hq,ih,Nat.cast_ofNat]
    rw [pow_succ, pow_mul]
    convert trace_five (y^(5^k)) (pow_ne_zero _ hy) using 1
    ring

lemma frobenius_two {p x : ℕ} [Fact p.Prime] [CharP K p]
    {y : K} (hy : y ≠ 0) (start : y+y⁻¹ = (x : K)) :
    orderOf y ∣ p-1 ∨ orderOf y ∣ p+1 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have e : y^p + (y^p)⁻¹ = y+y⁻¹ := by
    rw [← inv_pow, ← add_pow_char, start]
    exact map_natCast (frobenius K p) x
  have h : (y^p-y) * (y^p-y⁻¹) = 0 := by
    have h1 : y^p * (y^p)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hy)
    have h2 : y*y⁻¹ = 1 := mul_inv_cancel₀ hy
    linear_combination y^p*e - h1 + h2
  rcases mul_eq_zero.mp h with a|a
  · left
    rw [orderOf_dvd_iff_pow_eq_one,pow_sub₀ _ hy (by omega),pow_one,sub_eq_zero.mp a,mul_inv_cancel₀ hy]
  · right
    rw [orderOf_dvd_iff_pow_eq_one,pow_succ,sub_eq_zero.mp a,inv_mul_cancel₀ hy]

lemma eval_cert {q x k : ℕ} (h : check q x k = true) (hq : (q : K) = 0) :
    (walk q x k : K)*(walk q x k : K)+(walk q x k : K)=1 := by
  have e : (walk q x k * walk q x k + walk q x k) % q = 1 := eq_of_beq h
  have m := congrArg (fun b : ℕ => (b : K)) e
  change (((walk q x k * walk q x k + walk q x k) % q : ℕ) : K) = (↑(1 : ℕ) : K) at m
  rwa [cast_rem_trace hq, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at m

end Field

theorem divisor {q x k p : ℕ} (ok : check q x k = true) (large : 5 ≤ q)
    (avoid : ¬ 5 ∣ q) (hp : p.Prime) (dvd : p ∣ q) :
    5^(k+1) ∣ p-1 ∨ 5^(k+1) ∣ p+1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  have hq : (q : K) = 0 := (CharP.cast_eq_zero_iff K p q).mpr dvd
  obtain ⟨y,hy,root⟩ := trace_root (x : K)
  have m := eval_cert ok hq
  rw [walk_cast large hq hy root] at m
  have cy := cyclo (y^(5^k)) (pow_ne_zero _ hy) m
  have power : orderOf y ∣ 5^(k+1) := by
    rw [orderOf_dvd_iff_pow_eq_one,pow_succ,pow_mul]
    exact cy.1
  have exact_order : orderOf y = 5^(k+1) := by
    obtain ⟨j,jle,eq⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp power
    by_cases same : j=k+1
    · exact same ▸ eq
    have small : orderOf y ∣ 5^k := eq.symm ▸ Nat.pow_dvd_pow 5 (by omega : j ≤ k)
    have zero := cy.2 (orderOf_dvd_iff_pow_eq_one.mp small)
    have bad : p ∣ 5 := (CharP.cast_eq_zero_iff K p 5).mp (by simpa using zero)
    have pe := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp bad
    exact (avoid (pe ▸ dvd)).elim
  rw [←exact_order]
  exact frobenius_two hy root

theorem prime {q x k : ℕ} (large : 5 ≤ q) (avoid : ¬ 5 ∣ q)
    (size : q < (5^(k+1)-1)^2) (ok : check q x k = true) : Nat.Prime q := by
  by_contra no
  let p := q.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have ge := hp.two_le
  have le : p^2 ≤ q := Nat.minFac_sq_le_self (by omega) no
  have lt : p < 5^(k+1)-1 := by
    by_contra! h
    exact (not_le.mpr (le.trans_lt size)) (Nat.pow_le_pow_left h 2)
  rcases divisor ok large avoid hp (Nat.minFac_dvd _) with h|h
  · have := Nat.le_of_dvd (by omega) h
    omega
  · have := Nat.le_of_dvd (by omega) h
    omega

end Twin10
#print axioms Twin10.prime
