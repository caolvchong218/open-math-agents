import OddSquareLift

namespace A336344Least

/-- The canonical residue for any odd multiple K has inverse square 1+K mod K². -/
theorem canonical_inverse (K u : ℕ) (hu : K=2*u+1) :
    (1+K)*(1+K*u)^2 ≡ 1 [MOD K^2] := by
  have eq : (1+K)*(1+K*u)^2=K^2*(1+2*u+u^2+K*u^2)+1 := by rw [hu]; ring
  rw [eq]; exact Nat.ModEq.modulus_mul_add

/-- For a factor ell of K, choose the positive representative of -(1+K) mod ell².
It is small enough for every higher power and is a negative inverse square at the base. -/
theorem canonical_small_negative (ell K u : ℕ) (hell : 1<ell) (hd : ell∣K)
    (hu : K=2*u+1) :
    ∃ c, 0<c ∧ c≤ell^2 ∧ ell^2∣c*(1+K*u)^2+1 := by
  let M := ell^2
  let r := (1+K)%M
  let c := M-r
  have hlt : r<M := Nat.mod_lt _ (by dsimp [M]; positivity)
  have heq : c+r=M := by dsimp [c]; omega
  have hz : c+(1+K) ≡ 0 [MOD M] := by
    apply ((Nat.mod_modEq (1+K) M).symm.add_left c).trans
    rw [heq]; simp [Nat.ModEq]
  have hB := (canonical_inverse K u hu).of_dvd (pow_dvd_pow_of_dvd hd 2)
  have hh := hz.mul_right ((1+K*u)^2)
  rw [add_mul,zero_mul] at hh
  exact ⟨c,by dsimp [c]; omega,by dsimp [c]; omega,
    Nat.modEq_zero_iff_dvd.mp ((hB.symm.add_left _).trans hh)⟩

end A336344Least

#print axioms A336344Least.canonical_small_negative
