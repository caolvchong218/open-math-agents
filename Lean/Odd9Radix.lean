import Odd9Lite
namespace Odd9.Radix
open OMA.S_oeis_a124247

def sq (x m : ℕ) := (x ^ 2) % m
theorem sq_mod (a m : ℕ) : sq (2^a % m) m = 2^(2*a) % m := by
  rw [sq,pow_two,← Nat.mul_mod,← pow_add,two_mul]

/-- Use four binary digits in each recursion step. -/
def pow2Mod : ℕ → ℕ → ℕ → ℕ
  | 0, _, m => 1 % m
  | f + 1, e, m =>
    if e = 0 then 1 % m
    else
      let h := pow2Mod f (e / 16) m
      let v := sq (sq (sq (sq h m) m) m) m
      (v * (2 ^ (e % 16) % m)) % m

theorem pow2Mod_eq (f e m : ℕ) (he : e < 16 ^ f) :
    pow2Mod f e m = 2 ^ e % m := by
  induction f generalizing e with
  | zero =>
    have he0 : e = 0 := by simpa using he
    subst he0
    simp [pow2Mod]
  | succ f ih =>
    simp only [pow2Mod]
    split
    next he0 => subst he0; simp
    have hlt : e / 16 < 16 ^ f := by
      rw [pow_succ] at he
      omega
    rw [ih (e / 16) hlt,sq_mod,sq_mod,sq_mod,sq_mod,← Nat.mul_mod,← pow_add]
    rw [show 2 * (2 * (2 * (2 * (e / 16)))) + e % 16 = e by omega]

/-- Either a proper divisor or a Fermat witness. -/
def reject (q v : ℕ) : Bool :=
  if q = 0 then decide (2 < v) && decide (v % 2 = 1) &&
    decide (v - 1 < 16^3750) && decide (pow2Mod 3750 (v-1) v ≠ 1)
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
    rw [pow2Mod_eq 3750 (v-1) v hlt] at ne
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

end Odd9.Radix
#print axioms Odd9.Radix.interval
