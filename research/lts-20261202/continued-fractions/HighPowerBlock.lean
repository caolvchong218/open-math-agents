import InverseParity
import OddSquareLift

namespace A336344Least

/-- Given a bounded negative inverse at the first layer, a single lifted residue prevents
every higher power up to the requested exponent from being a witness. -/
theorem block_high_prime_powers (ell v h n0 c : ℕ) (hodd : ell=2*v+1) (hl : 2<ell)
    (hc : 0<c) (hb : c≤ell^2) (hinit : ell^2∣c*n0^2+1) :
    ∃ n, n ≡ n0 [MOD ell^2] ∧
      (∀ y, y ≡ n [MOD ell^(h+2)] → ∀ j, 2≤j → 2*j≤h+2 → ¬Witness y (ell^j)) := by
  let M := ell^(h+2)
  let A := M-c
  have hbM : ell^2 ≤ M := Nat.pow_le_pow_right (by omega : 0<ell) (by omega)
  have hsum : A+c=M := by dsimp [A]; omega
  have hdivM : ell^2 ∣ M := pow_dvd_pow _ (by omega)
  have hsum0 : (A*n0^2+c*n0^2) ≡ 0 [MOD ell^2] := by
    rw [←add_mul,hsum]; exact (dvd_mul_of_dvd_left hdivM _).modEq_zero_nat
  have h0 : A*n0^2 ≡ 1 [MOD ell^2] :=
    Nat.ModEq.add_right_cancel' (c*n0^2) (hsum0.trans (by simpa [add_comm] using hinit.zero_modEq_nat))
  obtain ⟨n,hn,hinv⟩ := lift_inverse_square ell v A n0 h hodd (by omega) h0
  refine ⟨n,hn,?_⟩
  intro y hy j hj hjh
  let k := ell^j
  have hk : ell^2≤k := Nat.pow_le_pow_right (by omega : 0<ell) hj
  have hkM : k^2∣M := by dsimp [k,M]; rw [←pow_mul]; exact pow_dvd_pow _ (by omega)
  have hinvy : A*y^2 ≡ 1 [MOD k^2] :=
    (((hy.pow 2).mul_left A).trans hinv).of_dvd hkM
  have hsumy : c*y^2+A*y^2 ≡ 0 [MOD k^2] := by
    rw [←add_mul,add_comm c A,hsum]; exact (dvd_mul_of_dvd_left hkM _).modEq_zero_nat
  have hydiv : k^2∣c*y^2+1 :=
    Nat.modEq_zero_iff_dvd.mp ((hinvy.symm.add_left _).trans hsumy)
  have hktwo : 2 ≤ k := by nlinarith
  have hkprod := Nat.mul_le_mul_right k hktwo
  exact no_witness_of_negative_inverse y k c (by nlinarith) hc (by nlinarith) hydiv

end A336344Least

#print axioms A336344Least.block_high_prime_powers
