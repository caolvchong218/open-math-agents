import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.NumberTheory.FermatPsp
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# OEIS A124247: n such that n!! - 8 and n!! + 8 are consecutive primes

Source: https://oeis.org/A124247
Credit: Sudharsan Rajendiran

A124247 lists the numbers `n` such that `n!! - 8` and `n!! + 8` are two consecutive primes
(data 41, 91, 299, 341). The entry conjectures that 341 is the largest term.

Conventions: `n!!` is `Nat.doubleFactorial n`. Two consecutive primes means both are prime and no
prime lies strictly between them. (For `n!! ≤ 8` the truncated subtraction gives `0`, which is not
prime, so such `n` are correctly excluded.)
-/

namespace OMA.S_oeis_a124247

/-- `n!! - 8` and `n!! + 8` are consecutive primes. -/
def InSeq (n : ℕ) : Prop :=
  (Nat.doubleFactorial n - 8).Prime ∧ (Nat.doubleFactorial n + 8).Prime ∧
    ∀ m : ℕ, Nat.doubleFactorial n - 8 < m → m < Nat.doubleFactorial n + 8 → ¬ m.Prime

end OMA.S_oeis_a124247

/- The definition above is from the Left To Solve statement for OEIS A124247.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a124247.lean
The binary exponentiation and the starting product use the helpers of
@bdolan02 based on @justinehler. The certificate stream and propagation
argument below check every odd index in one interval.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a124247.R1.H2.R1.H1.lean -/
namespace Odd9
open OMA.S_oeis_a124247


def dfDown : ℕ → ℕ → ℕ → ℕ
  | _, 0, acc => acc
  | hi, k + 1, acc => dfDown (hi - 1) k (acc * (2 * hi + 1))

theorem dfDown_mul (hi k acc : ℕ) :
    dfDown hi k acc = acc * dfDown hi k 1 := by
  induction k generalizing hi acc with
  | zero => simp [dfDown]
  | succ k ih =>
    simp only [dfDown]
    rw [ih, ih (hi - 1) (1 * (2 * hi + 1))]
    ring

theorem dfDown_eq (hi k acc : ℕ) (h : k ≤ hi) :
    dfDown hi k acc * Nat.doubleFactorial (2 * (hi - k) + 1) =
      acc * Nat.doubleFactorial (2 * hi + 1) := by
  induction k generalizing hi acc with
  | zero => simp [dfDown]
  | succ k ih =>
    simp only [dfDown]
    have hih := ih (hi - 1) (acc * (2 * hi + 1)) (by omega)
    have hsub : hi - 1 - k = hi - (k + 1) := by omega
    rw [hsub] at hih
    rw [hih, mul_assoc]
    congr 1
    have hhi : 2 * hi + 1 = (2 * (hi - 1) + 1) + 2 := by omega
    rw [hhi, Nat.doubleFactorial_add_two]

theorem dfDown_odd {n : ℕ} (ho : n % 2 = 1) :
    dfDown (n / 2) (n / 2) 1 = Nat.doubleFactorial n := by
  have h := dfDown_eq (n / 2) (n / 2) 1 le_rfl
  have hsub : n / 2 - n / 2 = 0 := Nat.sub_self _
  have heq : 2 * (n / 2) + 1 = n := by omega
  rw [hsub, heq] at h
  simpa [Nat.doubleFactorial] using h

def pow2Mod : ℕ → ℕ → ℕ → ℕ
  | 0, _, m => 1 % m
  | f + 1, e, m =>
    if e = 0 then 1 % m
    else
      let h := pow2Mod f (e / 2) m
      let h2 := (h * h) % m
      if e % 2 = 0 then h2 else (h2 + h2) % m

theorem pow2Mod_eq (f e m : ℕ) (he : e < 2 ^ f) :
    pow2Mod f e m = 2 ^ e % m := by
  induction f generalizing e with
  | zero =>
    have he0 : e = 0 := by simpa using he
    subst he0
    simp [pow2Mod]
  | succ f ih =>
    simp only [pow2Mod]
    split_ifs with he0 hpar
    · subst he0
      simp
    · have hlt : e / 2 < 2 ^ f := by
        have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      rw [ih (e / 2) hlt, ← Nat.mul_mod, ← pow_add, show e / 2 + e / 2 = e by omega]
    · have hlt : e / 2 < 2 ^ f := by
        have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      rw [ih (e / 2) hlt, ← Nat.mul_mod, ← pow_add, ← Nat.add_mod]
      have hpow : 2 ^ (e / 2 + e / 2) + 2 ^ (e / 2 + e / 2) = 2 ^ e := by
        rw [← two_mul, ← pow_succ']
        congr 1
        omega
      rw [hpow]


/-- Either a proper divisor or a Fermat witness. -/
def reject (q v : ℕ) : Bool :=
  if q = 0 then decide (2 < v) && decide (v % 2 = 1) &&
    decide (v - 1 < 2^15000) && decide (pow2Mod 15000 (v-1) v ≠ 1)
  else decide (1 < q ∧ q < v ∧ v % q = 0)

theorem reject_sound {q v : ℕ} (h : reject q v = true) : ¬ Nat.Prime v := by
  unfold reject at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hv,odd⟩,hlt⟩,ne⟩ := h
    intro prime
    have hcop : Nat.Coprime 2 v := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr odd)
    have hflt : 2 ^ v.totient ≡ 1 [MOD v] := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime prime] at hflt
    rw [pow2Mod_eq 15000 (v-1) v hlt] at ne
    exact ne (Eq.trans hflt (Nat.mod_eq_of_lt (by omega)))
  · obtain ⟨a,b,c⟩ := of_decide_eq_true h
    intro prime
    have := prime.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero c)
    omega

/-- Starting at n!!, move two steps by multiplying by n+2.
The Boolean chooses the upper endpoint. -/
def stream (n v : ℕ) : List (Bool × ℕ) → Bool
  | [] => true
  | (upper,q) :: tail =>
    reject q (if upper then v+8 else v-8) && stream (n+2) ((n+2)*v) tail

theorem sound (n : ℕ) (xs : List (Bool × ℕ))
    (ok : stream n (Nat.doubleFactorial n) xs = true) (i : ℕ) (h : i < xs.length) :
    ¬ InSeq (n+2*i) := by
  induction xs generalizing n i with
  | nil => simp at h
  | cons a tail ih =>
    obtain ⟨upper,q⟩ := a
    rw [stream, Bool.and_eq_true] at ok
    cases i with
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero]
      have no := reject_sound ok.1
      intro yes
      cases upper
      · exact no yes.1
      · exact no yes.2.1
    | succ i =>
      have good : stream (n+2) (Nat.doubleFactorial (n+2)) tail = true := by
        rw [Nat.doubleFactorial_add_two]
        exact ok.2
      rw [show n+2*(i+1)=n+2+2*i by omega]
      exact ih _ good i (by simpa using h)

theorem interval (l r : ℕ) (xs : List (Bool × ℕ)) (odd : l % 2 = 1)
    (len : r < l+2*xs.length) (ok : stream l (dfDown (l/2) (l/2) 1) xs = true)
    (n : ℕ) (lo : l ≤ n) (hi : n ≤ r) (no : n % 2 = 1) : ¬ InSeq n := by
  rw [dfDown_odd odd] at ok
  have h := sound l xs ok ((n-l)/2) (by omega)
  rwa [show l + 2*((n-l)/2) = n by omega] at h

end Odd9
#print axioms Odd9.interval
