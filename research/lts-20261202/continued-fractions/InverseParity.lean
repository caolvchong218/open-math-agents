import PrimeLeastWitness

namespace A336344Least
open OMA.S_oeis_a336344

private lemma recurse (a b : ℕ) (hb : 0<b) : cfLen a b = cfLen b (a%b)+1 := by
  cases b with
  | zero => omega
  | succ _ => rw [cfLen]

private lemma last (a : ℕ) : cfLen a 1 = 1 := by
  rw [recurse _ _ (by decide),Nat.mod_one,cfLen]

/-- A centered Bezout coefficient determines the parity of the Euclidean length.
The determinant is +1 exactly in the even case. -/
theorem centered_parity (m r : ℕ) (hm : 2 < m) (hr : 0 < r) (hrm : r < m)
    (x y : ℤ) (hy : 0<y) (hc : 2*y≤ m)
    (hdet : (m:ℤ)*x-r*y=1 ∨ (m:ℤ)*x-r*y= -1) :
    cfLen m r % 2 = if (m:ℤ)*x-r*y=1 then 0 else 1 := by
  have hmz : (2:ℤ) < m := by exact_mod_cast hm
  have hrz : (0:ℤ)<r := by exact_mod_cast hr
  by_cases h1 : r=1
  · subst r
    have hx : x=0 := by
      rcases lt_trichotomy x 0 with h|h|h
      · have := mul_neg_of_pos_of_neg (show 0<(m:ℤ) by omega) h
        rcases hdet with h | h <;> simp at h <;> omega
      · exact h
      · have := mul_le_mul_of_nonneg_left (show (1:ℤ)≤x by omega) (show (0:ℤ)≤ m by omega)
        rcases hdet with h | h <;> simp at h <;> nlinarith
    rw [hx,last]; simp; omega
  by_cases h2 : r=2
  · subst r
    have hx : x=1 := by
      rcases lt_trichotomy x 1 with h|h|h
      · have := mul_nonpos_of_nonneg_of_nonpos (show 0≤(m:ℤ) by omega) (show x≤0 by omega)
        rcases hdet with h | h <;> push_cast at h <;> omega
      · exact h
      · have := mul_le_mul_of_nonneg_left (show (2:ℤ)≤x by omega) (show (0:ℤ)≤ m by omega)
        rcases hdet with h | h <;> push_cast at h <;> nlinarith
    subst x
    have hd : (m:ℤ)-2*y=1 := by rcases hdet with h|h <;> push_cast at h <;> nlinarith
    have hrem : m%2=1 := by omega
    rw [recurse _ _ (by decide),hrem,last,if_pos (by push_cast; nlinarith)]
  have hmdiv : (m:ℤ)=((m/r:ℕ):ℤ)*r+(m%r:ℕ) := by
    exact_mod_cast (show m=m/r*r+m%r by simpa only [Nat.mul_comm] using (Nat.div_add_mod m r).symm)
  let z := y-((m/r:ℕ):ℤ)*x
  have hd' : (r:ℤ)*z-(m%r:ℕ)*x= -((m:ℤ)*x-r*y) := by
    calc
      _ = -((((m/r:ℕ):ℤ)*r+(m%r:ℕ))*x-r*y) := by dsimp only [z]; ring
      _ = _ := by rw [←hmdiv]
  have hb : 0< m%r := by
    by_contra! hz
    have hzero : m%r=0 := by omega
    rw [hzero] at hd'; push_cast at hd'
    have rd : (r:ℤ)∣1 := by
      rcases hdet with h|h
      · exact ⟨-z,by nlinarith⟩
      · exact ⟨z,by nlinarith⟩
    have : (r:ℕ)∣1 := by exact_mod_cast rd
    have := Nat.le_of_dvd (by decide : 0<1) this; omega
  have hx : 0<x := by
    by_contra! hz
    have hr3z : 3≤(r:ℤ) := by omega
    have := mul_nonpos_of_nonneg_of_nonpos (show 0≤(m:ℤ) by omega) hz
    have := mul_le_mul_of_nonneg_left (show 1≤y by omega) hrz.le
    rcases hdet with h|h <;> nlinarith
  have hxmid : 2*x≤r := by
    by_contra! hz
    have := mul_le_mul_of_nonneg_left (show (r:ℤ)+1≤2*x by omega) (show (0:ℤ)≤ m by omega)
    have := mul_le_mul_of_nonneg_left hc hrz.le
    rcases hdet with h|h <;> nlinarith
  have hdnext : (r:ℤ)*z-(m%r:ℕ)*x=1 ∨ (r:ℤ)*z-(m%r:ℕ)*x= -1 := by omega
  have ih := centered_parity r (m%r) (by omega) hb (Nat.mod_lt m hr) z x hx hxmid hdnext
  rw [recurse m r hr]
  rcases hdet with h|h
  · rw [if_pos h]
    rw [if_neg (by omega)] at ih
    omega
  · rw [if_neg (by omega)]
    rw [if_pos (by omega)] at ih
    omega
termination_by r
decreasing_by exact Nat.mod_lt _ hr

/-- A negative centered inverse for n² modulo k² forces the squared fraction to have
odd length, and therefore rules out k as a witness. -/
theorem no_witness_of_negative_inverse (n k c : ℕ) (hm : 2<k^2)
    (hc : 0<c) (hsmall : 2*c≤k^2) (hdiv : k^2∣c*n^2+1) : ¬Witness n k := by
  let M := k^2
  let r := n^2 % M
  have hmr : r<M := Nat.mod_lt _ (by omega)
  have hcon : c*r+1 ≡ c*n^2+1 [MOD M] := ((Nat.mod_modEq _ _).mul_left c).add_right 1
  have hdiv' : M∣c*r+1 := Nat.modEq_zero_iff_dvd.mp (hcon.trans hdiv.modEq_zero_nat)
  have hr : 0<r := by
    by_contra! h
    have hzero : r=0 := by omega
    rw [hzero,mul_zero,zero_add] at hdiv'
    have := Nat.le_of_dvd (by decide : 0<1) hdiv'; omega
  obtain ⟨x,hx⟩ := hdiv'
  have heqi : (c:ℤ)*r+1=(M:ℤ)*x := by exact_mod_cast hx
  have heq : (M:ℤ)*x-r*c=1 := by nlinarith
  have hpar := centered_parity M r hm hr hmr x c (by exact_mod_cast hc)
    (by exact_mod_cast hsmall) (Or.inl heq)
  rw [if_pos heq] at hpar
  intro w
  have hlen := w.2.2.2
  rw [recurse (n^2) (k^2) (by omega)] at hlen
  change cfLen M r+1=2*cfLen n k at hlen
  omega

end A336344Least

#print axioms A336344Least.centered_parity
#print axioms A336344Least.no_witness_of_negative_inverse
