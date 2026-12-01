import HighPowerBlock
import SemiprimeInput
import ResidueOne

namespace A336344Least
open OMA.S_oeis_a336344

private lemma tail (a b : ℕ) (h : 0<b) : cfLen a b=cfLen b (a%b)+1 := by
  cases b with
  | zero => omega
  | succ _ => rw [cfLen]

private lemma same_length {a b k : ℕ} (hk : 0<k) (h : a≡b [MOD k]) :
    cfLen a k=cfLen b k := by rw [tail a k hk,tail b k hk,show a%k=b%k from h]

private lemma fails_factor (q t u n : ℕ) (hq : 3≤q) (hu : q*t=2*u+1)
    (hn : n≡1+(q*t)*u [MOD (q*t)^2]) (hbad : ¬ t≡1 [MOD q]) : ¬Witness n q := by
  intro w
  have hd : q ∣ q*t := dvd_mul_right q t
  have hqs := hn.of_dvd (pow_dvd_pow_of_dvd hd 2)
  have hq1 := hqs.of_dvd (show q ∣ q^2 by simp [pow_two])
  have eq := w.2.2.2
  rw [same_length (show 0<q^2 by positivity) (hqs.pow 2),same_length (by omega) hq1] at eq
  exact hbad ((A336344ResidueOne.divisor_test q t u hq hu).mp eq)

theorem prescribed_semiprime_pair (l p P d a B : ℕ) (hl : l.Prime) (hl3 : 2<l)
    (hp : p.Prime) (hlp : l<p) (hclass : ¬p≡1 [MOD l])
    (hP : P.Prime) (hPlp : l*p<P) (ha : Even a) :
    ∃ n, B≤n ∧ n≡a [MOD 2^(d+1)] ∧ Witness n (l*p) ∧
      (∀ k, k<l*p → ¬Witness n k) ∧ Witness n P ∧ (∀ q, q.Prime → q<P → ¬Witness n q) := by
  classical
  let K := l*p
  have hpk : p≤K := by dsimp [K]; nlinarith
  have hKP : K<P := hPlp
  obtain ⟨w,hw⟩ := hl.odd_of_ne_two (by omega)
  obtain ⟨u,hu⟩ := (hl.odd_of_ne_two (by omega)).mul (hp.odd_of_ne_two (by omega))
  have huK : K=2*u+1 := by dsimp [K]; omega
  obtain ⟨v,hv⟩ := hP.odd_of_ne_two (by omega)
  let b := 1+K*u
  obtain ⟨c,hc,hcb,hc0⟩ := canonical_small_negative l K u (by omega) (dvd_mul_right l p) huK
  obtain ⟨y,hy,hyblock⟩ := block_high_prime_powers l w (2*K) b c (by omega) hl3 hc hcb hc0
  let S := (Finset.range (P+1)).filter Nat.Prime
  let e (q : ℕ) := if q=2 then d+1 else if q=l then 2*K+2 else if q=p ∨ q=P then 2 else 1
  let m (q : ℕ) := q^(e q)
  let r (q : ℕ) := if q=2 then a else if q=l then y else if q=p then b else if q=P then 1+P*v else 0
  have mem {q : ℕ} : q∈S ↔ q≤P ∧ q.Prime := by simp [S]
  have mpos (q : ℕ) (hq : q∈S) : 0 < m q := pow_pos (mem.mp hq).2.pos _
  have hcop : Set.Pairwise (S : Set ℕ) (Function.onFun Nat.Coprime m) := by
    intro q hq t ht hne; exact Nat.coprime_pow_primes _ _ (mem.mp hq).2 (mem.mp ht).2 hne
  obtain ⟨x,hx⟩ := Nat.chineseRemainderOfFinset r m S (fun q hq => (mpos q hq).ne') hcop
  let M := ∏ q ∈ S, m q
  have hM : 0<M := Finset.prod_pos mpos
  let n := M*(B+P)+x
  have hlarge : B+P≤n := by
    have := Nat.mul_le_mul_right (B+P) (show 1≤M by omega)
    dsimp [n]; omega
  have hn (q : ℕ) (hq : q∈S) : n≡r q [MOD m q] :=
    (Nat.ModEq.of_dvd (Finset.dvd_prod_of_mem m hq)
      (Nat.ModEq.modulus_mul_add : n≡x [MOD M])).trans (hx q hq)
  have h2 : n≡a [MOD 2^(d+1)] := by simpa [m,r,e] using hn 2 (mem.mpr ⟨by omega,Nat.prime_two⟩)
  have hlift : n≡y [MOD l^(2*K+2)] := by
    simpa [m,r,e,show l≠2 by omega] using hn l (mem.mpr ⟨by omega,hl⟩)
  have hll : n≡b [MOD l^2] := (hlift.of_dvd (pow_dvd_pow l (by omega))).trans hy
  have hpp : n≡b [MOD p^2] := by
    simpa [m,r,e,show p≠2 by omega,show p≠l by omega] using hn p (mem.mpr ⟨by omega,hp⟩)
  have hres : n≡b [MOD (l*p)^2] := by
    rw [mul_pow]
    exact (Nat.modEq_and_modEq_iff_modEq_mul
      (Nat.coprime_pow_primes 2 2 hl hp (by omega))).mp ⟨hll,hpp⟩
  have hRP : n≡1+P*v [MOD P^2] := by
    simpa [m,r,e,show P≠2 by omega,show P≠l by omega,show P≠p by omega] using
      hn P (mem.mpr ⟨le_rfl,hP⟩)
  have hfl := fails_factor l p u n (by omega) huK hres hclass
  have hfp : ¬Witness n p := by
    apply fails_factor p l u n (by omega) (by simpa [K,Nat.mul_comm] using huK)
      (by simpa only [Nat.mul_comm p l] using hres)
    change ¬l%p=1%p
    rw [Nat.mod_eq_of_lt hlp,Nat.mod_eq_of_lt (by omega)]; omega
  have hdvd {q : ℕ} (hq : q∈S) (hnl : q≠l) (hnp : q≠p) (hnP : q≠P) : q∣n := by
    by_cases ht : q=2
    · rw [ht]
      have H := h2.of_dvd (show 2∣2^(d+1) by simp [pow_succ])
      exact Nat.modEq_zero_iff_dvd.mp (H.trans (even_iff_two_dvd.mp ha).modEq_zero_nat)
    · exact Nat.modEq_zero_iff_dvd.mp (by simpa [m,r,e,ht,hnl,hnp,hnP] using hn q hq)
  have ex {q k : ℕ} (hq : q∈S) (hnl : q≠l) (hnp : q≠p) (hnP : q≠P) (hqd : q∣k) :
      ¬Witness n k := by
    intro H
    have bad := Nat.dvd_gcd (hdvd hq hnl hnp hnP) hqd
    rw [H.2.2.1] at bad; exact (mem.mp hq).2.not_dvd_one bad
  refine ⟨n,by omega,h2,odd_witness K u n huK (by omega) (by omega) hres,?_,
    odd_witness P v n (by omega) (by omega) (by omega) hRP,?_⟩
  · intro k hk H
    by_cases hk1 : k=1
    · subst k
      have z (s : ℕ) : cfLen s 1=1 := by rw [tail _ _ (by decide),Nat.mod_one,cfLen]
      have hh := H.2.2.2; simp [z] at hh
    have onlyp {q : ℕ} (hq : q.Prime) (hqd : q∣k) : q=l ∨ q=p := by
      by_contra! bad
      have := Nat.le_of_dvd H.1 hqd
      exact ex (mem.mpr ⟨by omega,hq⟩) bad.1 bad.2 (by omega) hqd H
    by_cases hpk' : p∣k
    · obtain ⟨t,ht⟩ := hpk'
      have hlt : t<l := by nlinarith [hk,ht]
      have ht0 : 0<t := by by_contra! hz; have := H.1; simp [show t=0 by omega] at ht; omega
      by_cases h1 : t=1
      · have keq : k=p := by simpa [h1] using ht
        exact hfp (keq ▸ H)
      · have hd := Nat.minFac_dvd t
        have hle := Nat.le_of_dvd ht0 hd
        obtain h|h := onlyp (Nat.minFac_prime h1) (ht ▸ hd.trans (dvd_mul_left t p))
        all_goals omega
    · have heq := Nat.eq_prime_pow_of_unique_prime_dvd (n:=k) (p:=l)
          (by have := H.1; omega) (by
            intro q hq hqd; obtain h|h := onlyp hq hqd
            · exact h
            · exact False.elim (hpk' (h ▸ hqd)))
      let j := k.primeFactorsList.length
      change k=l^j at heq
      by_cases hj0 : j=0
      · rw [hj0,pow_zero] at heq; contradiction
      by_cases hj1 : j=1
      · rw [hj1,pow_one] at heq; exact hfl (heq ▸ H)
      have hlt : j<l^j := Nat.lt_pow_self (by omega)
      exact hyblock n hlift j (by omega) (by change 2*j≤2*(l*p)+2; omega) (heq ▸ H)
  · intro q hq hqP
    by_cases hql : q=l
    · exact hql ▸ hfl
    by_cases hqp : q=p
    · exact hqp ▸ hfp
    exact ex (mem.mpr ⟨by omega,hq⟩) hql hqp (by omega) dvd_rfl
end A336344Least

#print axioms A336344Least.prescribed_semiprime_pair
