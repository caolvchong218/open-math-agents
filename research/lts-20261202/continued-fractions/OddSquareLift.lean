import Mathlib

namespace A336344Least

private lemma first_order (M t j : ℕ) : (1+M*t)^j ≡ 1+j*M*t [MOD M^2] := by
  induction j with
  | zero => simp [Nat.ModEq]
  | succ j ih =>
    rw [pow_succ]
    apply (ih.mul_right _).trans
    rw [show (1+j*M*t)*(1+M*t)=(1+(j+1)*M*t)+M^2*(j*t^2) by ring]
    simp [Nat.ModEq]

private lemma raise_one {M e B : ℕ} (hM : 1<M) (hd : e∣M)
    (hB : B ≡ 1 [MOD M]) : B^e ≡ 1 [MOD e*M] := by
  have hrem : B%M=1 := by simpa [Nat.ModEq,Nat.mod_eq_of_lt hM] using hB
  let t := B/M
  have eq : B=1+M*t := by
    have h := Nat.mod_add_div B M
    rw [hrem] at h; exact h.symm
  have hdiv : e*M∣M^2 := by simpa [pow_two] using mul_dvd_mul hd (dvd_refl M)
  rw [eq]
  exact ((first_order M t e).of_dvd hdiv).trans (by simp [Nat.ModEq])

/-- A unit inverse square prescribed modulo ell² lifts to every higher ell-power, fixing
the square root modulo ell². Only oddness of ell is needed. -/
theorem lift_inverse_square (ell v A n0 h : ℕ) (he : ell=2*v+1) (hl : 1<ell)
    (h0 : A*n0^2 ≡ 1 [MOD ell^2]) :
    ∃ n, n ≡ n0 [MOD ell^2] ∧ A*n^2 ≡ 1 [MOD ell^(h+2)] := by
  induction h with
  | zero => exact ⟨n0,Nat.ModEq.rfl,h0⟩
  | succ h ih =>
    obtain ⟨n,hn,hB⟩ := ih
    let B := A*n^2
    let M := ell^(h+2)
    have hd : ell∣M := by simpa only [pow_one] using pow_dvd_pow ell (show 1≤h+2 by omega)
    have hM : 1<M := one_lt_pow₀ hl (by omega)
    have hred : B ≡ 1 [MOD ell^2] := hB.of_dvd (pow_dvd_pow ell (by omega))
    refine ⟨n*B^v,?_,?_⟩
    · simpa using hn.mul (hred.pow v)
    · have hEq : A*(n*B^v)^2=B^ell := by
        calc
          A*(n*B^v)^2 = B*(B^v)^2 := by dsimp [B]; ring
          _ = B^ell := by rw [←pow_mul,he,show 2*v+1=v*2+1 by omega,pow_succ]; ac_rfl
      rw [hEq]
      change B^ell ≡ 1 [MOD ell^(h+2+1)]
      rw [pow_succ',show ell^(h+2)=M by rfl]
      exact raise_one hM hd hB

end A336344Least

#print axioms A336344Least.lift_inverse_square
