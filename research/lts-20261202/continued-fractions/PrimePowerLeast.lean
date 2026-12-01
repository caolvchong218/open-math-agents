import PrimeLeastWitness

namespace A336344Least

open OMA.S_oeis_a336344

private lemma euclidean_step (a b : ℕ) (hb : 0 < b) : cfLen a b = cfLen b (a % b) + 1 := by
  cases b with
  | zero => omega
  | succ _ => rw [cfLen]

private lemma length_one (a : ℕ) : cfLen a 1 = 1 := by
  rw [euclidean_step _ _ (by decide), Nat.mod_one, cfLen]

/-- If the first remainders are R, T, U, and a nonzero remainder, there are at least five
divisions. The congruence in the middle range of exponents forces this pattern. -/
private lemma long_tail {y X D U : ℕ} (hX : X = U*D) (hU : 1 < U) (hD : U < D-1)
    (hcon : y+D ≡ 1 [MOD X]) (huT : ¬ U ∣ D-1) : 5 ≤ cfLen y X := by
  let T := D-1
  let R := (U-1)*T+U
  have hD' : D=T+1 := by dsimp [T]; omega
  have hU' : U=(U-1)+1 := by omega
  have hR : X=T+R := by dsimp [R]; rw [hX,hD']; nlinarith [hU']
  have hTR : T < R := by
    have := Nat.mul_le_mul_right T (show 1 ≤ U-1 by omega)
    dsimp [R]; omega
  have hRU : U < T := hD
  have hmod : y%X=R := by
    have hsum : R+D = 1+X := by omega
    have hcon' : R+D ≡ 1 [MOD X] := by rw [hsum]; simp [Nat.ModEq]
    have hsame := Nat.ModEq.add_right_cancel' D (hcon.trans hcon'.symm)
    simpa [Nat.ModEq,Nat.mod_eq_of_lt (show R<X by omega)] using hsame
  have hmod2 : X%R=T := by rw [hR,Nat.add_mod_right,Nat.mod_eq_of_lt hTR]
  have hmod3 : R%T=U := by
    dsimp [R]; rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hRU]
  have hmod4 : 0<T%U := Nat.pos_of_ne_zero fun hz => huT (Nat.dvd_of_mod_eq_zero hz)
  rw [euclidean_step y X (by omega), hmod, euclidean_step X R (by omega), hmod2,
      euclidean_step R T (by omega), hmod3, euclidean_step T U (by omega),
      euclidean_step U (T%U) hmod4]
  omega

/-- On the chosen congruence class for p^e, every proper positive power p^j fails. -/
theorem smaller_powers_fail (p e j n u : ℕ) (hp : 2 < p)
    (hj : 0 < j) (hje : j < e) (hodd : p^e=2*u+1)
    (hres : n ≡ 1+(p^e)*u [MOD (p^e)^2]) : ¬ Witness n (p^j) := by
  let K := p^e
  let k := p^j
  have hk1 : 1 < k := by
    dsimp [k]; exact one_lt_pow₀ (by omega) (by omega)
  have hkdiv : k ∣ K := pow_dvd_pow p (by omega)
  have hunit : n ≡ 1 [MOD K] :=
    (hres.of_dvd (show K ∣ K^2 by simp [pow_two])).trans (by simp [Nat.ModEq,K])
  have hmod : n%k=1 := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hk1] using hunit.of_dvd hkdiv
  have hlen : cfLen n k = 2 := by rw [euclidean_step n k (by omega), hmod, length_one]
  intro w
  have he := w.2.2.2
  change cfLen (n^2) (k^2) = 2*cfLen n k at he
  rw [hlen] at he
  by_cases hlow : 2*j ≤ e
  · have hkd : k^2 ∣ K := by
      dsimp [k,K]; rw [←pow_mul]; exact pow_dvd_pow p (by omega)
    have hs : n^2%(k^2)=1 := by
      have := (hunit.of_dvd hkd).pow 2
      simpa [Nat.ModEq, Nat.mod_eq_of_lt (show 1<k^2 by nlinarith)] using this
    rw [euclidean_step (n^2) (k^2) (by positivity),hs,length_one] at he
    omega
  · let U := p^(2*j-e)
    have hX : k^2=U*K := by
      dsimp [k,U,K]; rw [←pow_add, ←pow_mul]; congr 1; omega
    have hU : 1<U := by dsimp [U]; exact one_lt_pow₀ (by omega) (by omega)
    have hKU : U < K-1 := by
      have hl := Nat.pow_le_pow_right (by omega : 0<p) (show 2*j-e+1 ≤ e by omega)
      rw [pow_succ] at hl; change U*p ≤ K at hl
      have : 3*U ≤ p*U := Nat.mul_le_mul_right U hp
      have hKpos : 0 < K := pow_pos (by omega) _
      nlinarith [Nat.sub_add_cancel (show 1 ≤ K by omega)]
    have hsum : n^2+K ≡ 1 [MOD K^2] := by
      have hEq : (1+K*u)^2+K=K^2*(u^2+1)+1 := by
        have hd : K=2*u+1 := hodd
        rw [hd]; ring
      exact ((hres.pow 2).add_right K).trans (by rw [hEq]; exact Nat.ModEq.modulus_mul_add)
    have hcon := hsum.of_dvd (pow_dvd_pow_of_dvd hkdiv 2)
    have hnot : ¬ U ∣ K-1 := by
      intro h
      have hpk : p ∣ K := by
        simpa only [pow_one] using pow_dvd_pow p (show 1 ≤ e by omega)
      have hpu : p ∣ U := by
        simpa only [pow_one] using pow_dvd_pow p (show 1 ≤ 2*j-e by omega)
      have h1 : p ∣ K-(K-1) := Nat.dvd_sub hpk (hpu.trans h)
      have hpos : 0<K := pow_pos (by omega) _
      have : K-(K-1)=1 := by omega
      rw [this] at h1
      have := Nat.le_of_dvd (by decide : 0<1) h1
      omega
    have := long_tail hX hU hKU hcon hnot
    omega

/-- For every odd prime power with exponent ≥2 and every larger prime, one can prescribe
both as the two least witnesses, in any even 2-power residue class, beyond any bound. -/
theorem prescribed_prime_power_pair (p E d a B P : ℕ) (hp : p.Prime) (hodd : p ≠ 2)
    (hE : 2 ≤ E) (ha : Even a) (hP : P.Prime) (hPbig : p^E < P) :
    ∃ n, B ≤ n ∧ n ≡ a [MOD 2^(d+1)] ∧ Witness n (p^E) ∧
      (∀ k, k < p^E → ¬ Witness n k) ∧
      Witness n P ∧ (∀ q, q.Prime → q < P → ¬ Witness n q) := by
  classical
  have hp3 : 2 < p := by have := hp.two_le; omega
  have hple : p ≤ p^E := by
    simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (show 1 ≤ E by omega)
  have hPtwo : P ≠ 2 := by omega
  have hPp : P ≠ p := by omega
  obtain ⟨u,hu⟩ := (hp.odd_of_ne_two hodd).pow (n := E)
  obtain ⟨v,hv⟩ := hP.odd_of_ne_two hPtwo
  let S := (Finset.range (P+1)).filter Nat.Prime
  let e (q : ℕ) := if q=2 then d+1 else if q=p then E*2 else if q=P then 2 else 1
  let m (q : ℕ) := q^(e q)
  let r (q : ℕ) := if q=2 then a else if q=p then 1+(p^E)*u else if q=P then 1+P*v else 0
  have mem {q : ℕ} : q ∈ S ↔ q ≤ P ∧ q.Prime := by simp [S]
  have hmpos (q : ℕ) (hq : q ∈ S) : 0 < m q := pow_pos (mem.mp hq).2.pos _
  have hcop : Set.Pairwise (S : Set ℕ) (Function.onFun Nat.Coprime m) := by
    intro q hq t ht hqt
    exact Nat.coprime_pow_primes _ _ (mem.mp hq).2 (mem.mp ht).2 hqt
  obtain ⟨x,hx⟩ := Nat.chineseRemainderOfFinset r m S (fun q hq => (hmpos q hq).ne') hcop
  let M := ∏ q ∈ S, m q
  have hM : 0 < M := Finset.prod_pos hmpos
  let n := M*(B+P)+x
  have hlarge : B+P ≤ n := by
    have := Nat.mul_le_mul_right (B+P) (show 1 ≤ M by omega)
    dsimp [n]; omega
  have hn (q : ℕ) (hq : q ∈ S) : n ≡ r q [MOD m q] := by
    exact (Nat.ModEq.of_dvd (Finset.dvd_prod_of_mem m hq)
      (Nat.ModEq.modulus_mul_add : n ≡ x [MOD M])).trans (hx q hq)
  have h2 : n ≡ a [MOD 2^(d+1)] := by
    simpa [m,r,e] using hn 2 (mem.mpr ⟨by omega, Nat.prime_two⟩)
  have hres : n ≡ 1+(p^E)*u [MOD (p^E)^2] := by
    simpa [m,r,e,hodd, ←pow_mul] using hn p (mem.mpr ⟨by omega, hp⟩)
  have hResP : n ≡ 1+P*v [MOD P^2] := by
    simpa [m,r,e,hPtwo,hPp] using hn P (mem.mpr ⟨le_rfl, hP⟩)
  have hdvd {q : ℕ} (hq : q ∈ S) (hne : q ≠ p) (hneP : q ≠ P) : q ∣ n := by
    by_cases ht : q=2
    · rw [ht]
      have hmod := h2.of_dvd (show 2 ∣ 2^(d+1) by simp [pow_succ])
      exact Nat.modEq_zero_iff_dvd.mp (hmod.trans (even_iff_two_dvd.mp ha).modEq_zero_nat)
    · exact Nat.modEq_zero_iff_dvd.mp (by simpa [m,r,e,ht,hne,hneP] using hn q hq)
  have exc {k q : ℕ} (hq : q ∈ S) (hqp : q ≠ p) (hqP : q ≠ P) (hqk : q ∣ k) :
      ¬ Witness n k := by
    intro w
    have hdiv := Nat.dvd_gcd (hdvd hq hqp hqP) hqk
    rw [w.2.2.1] at hdiv
    exact (mem.mp hq).2.not_dvd_one hdiv
  have hfail (j : ℕ) (hj : 0<j) (hjE : j<E) : ¬ Witness n (p^j) :=
    smaller_powers_fail p E j n u hp3 hj hjE (by omega) hres
  refine ⟨n, by omega, h2, odd_witness _ u n (by omega) (by omega) (by omega) hres, ?_,
    odd_witness _ v n (by omega) (by omega) (by omega) hResP, ?_⟩
  · intro k hk w
    by_cases hk1 : k=1
    · have hlen := w.2.2.2; subst k; simp [length_one] at hlen
    · have hkpow := Nat.eq_prime_pow_of_unique_prime_dvd (n := k) (p := p)
          (by have := w.1; omega) (by
          intro q hq hqk
          by_contra hne
          have := Nat.le_of_dvd w.1 hqk
          exact exc (mem.mpr ⟨by omega,hq⟩) hne (by omega) hqk w)
      let j := k.primeFactorsList.length
      change k=p^j at hkpow
      have hj : 0<j := by
        by_contra hn
        have hz : j=0 := by omega
        rw [hz,pow_zero] at hkpow; contradiction
      have hjE : j<E := (Nat.pow_lt_pow_iff_right (by omega : 1<p)).mp (hkpow ▸ hk)
      exact hfail j hj hjE (hkpow ▸ w)
  · intro q hq hqc
    by_cases hqp : q=p
    · simpa [hqp] using hfail 1 (by decide) (by omega)
    · exact exc (mem.mpr ⟨by omega,hq⟩) hqp (by omega) dvd_rfl

end A336344Least

#print axioms A336344Least.smaller_powers_fail
#print axioms A336344Least.prescribed_prime_power_pair
