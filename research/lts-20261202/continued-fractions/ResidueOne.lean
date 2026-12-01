import OMAStatements.S_oeis_a336344
import Mathlib

namespace A336344ResidueOne
open OMA.S_oeis_a336344

/-- The Euclidean chain [q;d,t] with denominator one modulo K is unique
when the numerator is K² and the last quotient is at least two. -/
theorem three_quotients {K q d t : ℕ} (hK : 2 ≤ K) (hq : 0 < q)
    (hd : 0 < d) (ht : 2 ≤ t) (hn : K^2 = q*d*t+q+t)
    (hdiv : K ∣ d*t) : q = 1 ∧ d = K ∧ t+1 = K := by
  obtain ⟨s, hs⟩ := hdiv
  have hsum : K ∣ q+t := by
    apply (Nat.dvd_add_iff_left (show K ∣ q*(d*t) by rw [hs]; exact dvd_mul_of_dvd_right (dvd_mul_right K s) q)).mpr
    rw [←mul_assoc]
    rw [show q+t+q*d*t = K^2 by omega]
    exact dvd_pow_self K (by decide : 2 ≠ 0)
  have hdq : K ∣ d*q := by
    apply (Nat.dvd_add_iff_left (show K ∣ d*t from ⟨s,hs⟩)).mpr
    rw [←mul_add]; exact dvd_mul_of_dvd_right hsum d
  obtain ⟨v,hv⟩ := hdq
  have identity : d*K^2 = (d*q)*(d*t) + (d*q+d*t) := by rw [hn]; ring
  have bulk : K^2 ∣ (d*q)*(d*t) := by
    refine ⟨v*s, ?_⟩; rw [hv,hs]; ring
  have both : K^2 ∣ (d*q+d*t) := by
    apply (Nat.dvd_add_iff_right bulk).mpr
    rw [←identity]; exact dvd_mul_left _ _
  have hqt : d*q < K^2 := by nlinarith [Nat.mul_le_mul_left (d*q) (show 1 ≤ t by omega)]
  have hdt : d*t < K^2 := by nlinarith [Nat.mul_le_mul_left (d*t) (show 1 ≤ q by omega)]
  obtain ⟨j, hj⟩ := both
  have hlow : 0 < d*q+d*t := by positivity
  have hbound : K^2*j < K^2*2 := by omega
  have hj2 := Nat.lt_of_mul_lt_mul_left hbound
  have hj1 : j=1 := by
    cases j with
    | zero => rw [mul_zero] at hj; omega
    | succ j => omega
  have htotal : d*q+d*t = K^2 := by simpa [hj1] using hj
  have hq1 : q=1 := by
    by_contra h
    obtain ⟨x,hx⟩ : ∃ x, q=x+2 := ⟨q-2,by omega⟩
    obtain ⟨y,hy⟩ : ∃ y, t=y+2 := ⟨t-2,by omega⟩
    have hprod : q+t ≤ q*t := by rw [hx,hy]; nlinarith
    nlinarith [Nat.mul_le_mul_left d hprod]
  subst q
  have hd1 : d=t+1 := by simp only [one_mul, mul_one] at hn htotal; omega
  have hdk : d = K := by
    apply (pow_left_inj₀ (Nat.zero_le d) (Nat.zero_le K) (by decide : (2:ℕ) ≠ 0)).mp
    nlinarith
  omega

private lemma step (a b : ℕ) (hb : 0 < b) : cfLen a b = cfLen b (a%b)+1 := by
  cases b with
  | zero => omega
  | succ b => rw [cfLen]

private lemma zero_of_len (a b : ℕ) (h : cfLen a b=0) : b=0 := by
  by_contra hpos
  rw [step a b (by omega)] at h
  omega

private lemma pos_of_len (a b : ℕ) (h : 0 < cfLen a b) : 0 < b := by
  by_contra he
  have hz : b=0 := by omega
  rw [hz, cfLen] at h
  omega

/-- Classifies all coprime fractions K²/R of canonical length three with R≡1 mod K. -/
theorem unique_tail (K R : ℕ) (hK : 2 ≤ K) (hlt : R < K^2) (hg : Nat.gcd (K^2) R = 1)
    (hres : R ≡ 1 [MOD K]) (h : cfLen (K^2) R=3) : R+K=K^2+1 := by
  have hR := pos_of_len _ _ (show 0 < cfLen (K^2) R by omega)
  let t := K^2 % R
  let v := R % t
  let q := K^2 / R
  let d := R / t
  have hl2 : cfLen R t = 2 := by rw [step _ _ hR] at h; dsimp [t]; omega
  have ht := pos_of_len _ _ (show 0 < cfLen R t by omega)
  have hl1 : cfLen t v = 1 := by rw [step _ _ ht] at hl2; dsimp [v]; omega
  have hv := pos_of_len _ _ (show 0 < cfLen t v by omega)
  have h0 : t%v = 0 := by
    apply zero_of_len v
    rw [step _ _ hv] at hl1
    omega
  have gcdStep (a b : ℕ) : Nat.gcd a b = Nat.gcd b (a%b) := by
    conv_lhs => rw [Nat.gcd_comm, Nat.gcd_rec]
    rw [Nat.gcd_comm]
  have hv1 : v=1 := by
    rw [gcdStep (K^2) R, gcdStep R t, gcdStep t v, h0, Nat.gcd_zero_right] at hg
    exact hg
  have htR : t<R := Nat.mod_lt _ hR
  have hvt : v<t := Nat.mod_lt _ ht
  have hq : 0<q := Nat.div_pos (by omega) hR
  have hd : 0<d := Nat.div_pos (by omega) ht
  have eq1 : t+R*q=K^2 := Nat.mod_add_div _ _
  have eq2 : v+t*d=R := Nat.mod_add_div _ _
  have hrem : R=d*t+1 := by nlinarith [eq2, hv1]
  have hdiv : K ∣ d*t := by
    have h' := (Nat.modEq_iff_dvd' (show 1 ≤ R by omega)).mp hres.symm
    simpa [hrem] using h'
  have hh := three_quotients hK hq hd (by omega : 2 ≤ t)
    (show K^2=q*d*t+q+t by rw [hrem] at eq1; nlinarith [eq1]) hdiv
  obtain ⟨_, hdK, hk⟩ := hh
  rw [hdK] at hrem
  nlinarith [hrem, hk, congrArg (fun z : ℕ => K*z) hk]

/-- In the residue-one slice the doubling test is equivalent to a single modular equation. -/
theorem residue_one_iff (n K : ℕ) (hK : 3 ≤ K) (hres : n % K = 1) :
    cfLen (n^2) (K^2) = 2 * cfLen n K ↔ n^2 % K^2 + K = K^2+1 := by
  let R := n^2 % K^2
  have hk : 0<K := by omega
  have hk2 : 0<K^2 := by positivity
  have hlen1 (a : ℕ) : cfLen a 1 = 1 := by rw [step a 1 (by decide), Nat.mod_one, cfLen]
  have hlen : cfLen n K = 2 := by rw [step n K hk,hres,hlen1]
  have hmod : n ≡ 1 [MOD K] := by simpa [Nat.ModEq, Nat.mod_eq_of_lt (show 1<K by omega)] using hres
  have hRmod : R ≡ 1 [MOD K] := by
    have h : R ≡ n^2 [MOD K^2] := Nat.mod_modEq _ _
    exact (h.of_dvd (by simp [pow_two])).trans (by simpa using hmod.pow 2)
  have hg : Nat.Coprime n K := by
    change Nat.gcd n K=1
    rw [Nat.gcd_comm n K, Nat.gcd_rec, hres]; simp
  have hgR : Nat.gcd (K^2) R = 1 := by
    have h := (hg.pow_left 2).pow_right 2
    change Nat.gcd (n^2) (K^2)=1 at h
    rw [Nat.gcd_comm (n^2) (K^2), Nat.gcd_rec, Nat.gcd_comm] at h
    exact h
  have hlt : R<K^2 := Nat.mod_lt _ hk2
  change cfLen (n^2) (K^2) = 2*cfLen n K ↔ R+K=K^2+1
  rw [hlen, step _ _ hk2]
  change cfLen (K^2) R+1=2*2 ↔ R+K=K^2+1
  constructor
  · intro h
    exact unique_tail K R (by omega) hlt hgR hRmod (by omega)
  · intro he
    let a := K-1
    have ha : 2 ≤ a := by dsimp [a]; omega
    have hka : a+1=K := by dsimp [a]; omega
    have he1 : K^2=a+R := by omega
    have he2 : R=1+K*a := by nlinarith [congrArg (fun z : ℕ => K*z) hka]
    have hR : a<R := by nlinarith [he2, Nat.mul_le_mul_right a (show 1 ≤ K by omega)]
    have hm1 : K^2%R=a := by rw [he1,Nat.add_mod_right,Nat.mod_eq_of_lt hR]
    have hm2 : R%a=1 := by rw [he2,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
    rw [step _ _ (by omega : 0 < R),hm1,step _ _ (by omega : 0 < a),hm2,hlen1]

/-- Among all lifts of one modulo K there is a doubling class exactly when K is odd.
For odd K the unique lift is n = 1 + K*((K-1)/2) modulo K². -/
theorem classify_lifts (K u : ℕ) (hK : 3 ≤ K) :
    cfLen ((1+K*u)^2) (K^2) = 2*cfLen (1+K*u) K ↔ 2*(u%K)+1=K := by
  have hk : 0<K := by omega
  have hmod : (1+K*u)%K=1 := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [residue_one_iff (1+K*u) K hK hmod]
  let r := (2*u)%K
  let d := (2*u)/K
  let v := u%K
  let e := u/K
  have hr : r<K := Nat.mod_lt _ hk
  have hv : v<K := Nat.mod_lt _ hk
  have hdiv : r+K*d=2*u := Nat.mod_add_div _ _
  have hdiv2 : v+K*e=u := Nat.mod_add_div _ _
  have hsq : (1+K*u)^2 = (1+K*r)+K^2*(u^2+d) := by
    nlinarith [congrArg (fun z : ℕ => K*z) hdiv]
  have hsmall : 1+K*r < K^2 := by
    nlinarith [Nat.mul_le_mul_left K (show r+1 ≤ K by omega)]
  rw [hsq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsmall]
  have hcancel : 1+K*r+K=K^2+1 ↔ r+1=K := by
    constructor
    · intro h
      exact Nat.eq_of_mul_eq_mul_left hk (show K*(r+1)=K*K by nlinarith)
    · intro h
      nlinarith [congrArg (fun z : ℕ => K*z) h]
  rw [hcancel]
  have hdvd : K ∣ 2*u+1 ↔ K ∣ r+1 := by
    rw [show 2*u+1 = (r+1)+K*d by omega]
    exact (Nat.dvd_add_iff_left (dvd_mul_right K d)).symm
  have hdvd2 : K ∣ 2*u+1 ↔ K ∣ 2*v+1 := by
    rw [show 2*u+1 = (2*v+1)+K*(2*e) by nlinarith [hdiv2]]
    exact (Nat.dvd_add_iff_left (dvd_mul_right K (2*e))).symm
  have middle {x : ℕ} (hx : 0<x) (hx2 : x<2*K) : K ∣ x ↔ x=K := by
    constructor
    · rintro ⟨m,hm⟩
      have m2 : m<2 := Nat.lt_of_mul_lt_mul_left (show K*m<K*2 by omega)
      rcases m with _|m
      · simp_all
      · have : m=0 := by omega
        simpa [this] using hm
    · rintro rfl; exact dvd_rfl
  change r+1=K ↔ 2*v+1=K
  rw [← middle (show 0<r+1 by omega) (by omega), ← hdvd, hdvd2,
    middle (show 0<2*v+1 by omega) (by omega)]

private lemma lift_test_dvd (k u : ℕ) (hk : 3 ≤ k) :
    2*(u%k)+1=k ↔ k ∣ 2*u+1 := by
  let v := u%k
  let d := u/k
  have hv : v<k := Nat.mod_lt _ (by omega)
  have hu : v+k*d=u := Nat.mod_add_div _ _
  rw [show 2*u+1 = (2*v+1)+k*(2*d) by nlinarith [hu],
    ← Nat.dvd_add_iff_left (dvd_mul_right k (2*d))]
  constructor
  · intro h; change 2*v+1=k at h; rw [h]
  · rintro ⟨t,ht⟩
    have ht2 : t<2 := Nat.lt_of_mul_lt_mul_left (show k*t<k*2 by omega)
    cases t with
    | zero => simp_all
    | succ t =>
      have : t=0 := by omega
      simpa [this] using ht

/-- In the class providing K as a witness, the witnesses among the divisors k of K
are exactly those whose complementary divisor is one modulo k. -/
theorem divisor_test (k t u : ℕ) (hk : 3 ≤ k) (hK : k*t=2*u+1) :
    cfLen ((1+(k*t)*u)^2) (k^2) = 2*cfLen (1+(k*t)*u) k ↔ t ≡ 1 [MOD k] := by
  rw [mul_assoc, classify_lifts k (t*u) hk, lift_test_dvd k (t*u) hk]
  let z := 2*(t*u)
  have hsum : z+t ≡ 0 [MOD k] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    refine ⟨t*t, ?_⟩
    dsimp [z]
    nlinarith [congrArg (fun x : ℕ => t*x) hK]
  change k ∣ z+1 ↔ _
  rw [← Nat.modEq_zero_iff_dvd]
  constructor
  · intro h
    exact Nat.ModEq.add_left_cancel' z (hsum.trans h.symm)
  · intro h
    exact (Nat.ModEq.add_left z h.symm).trans hsum

end A336344ResidueOne

#print axioms A336344ResidueOne.unique_tail
#print axioms A336344ResidueOne.residue_one_iff
#print axioms A336344ResidueOne.classify_lifts
#print axioms A336344ResidueOne.divisor_test
