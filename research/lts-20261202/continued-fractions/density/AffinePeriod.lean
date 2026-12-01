import UnimodularLength

namespace A336344Period

open OMA.S_oeis_a336344

lemma neighboring_column {w s : ℕ} (hs : 0<s) (hsw : s<w) (co : w.Coprime s) :
    ∃ p q : ℕ, p<w ∧ w*q=p*s+1 := by
  by_cases hone : s=1
  · subst s
    exact ⟨w-1,1,by omega,by simp; omega⟩
  let z := Nat.chineseRemainder co 0 1
  have hzw : z.val % w = 0 := by simpa [Nat.ModEq] using z.prop.1
  have hzs : z.val % s = 1 := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt (show 1<s by omega)] using z.prop.2
  have hbound := Nat.chineseRemainder_lt_mul co 0 1 (by omega) (by omega)
  refine ⟨z.val/s,z.val/w,?_,?_⟩
  · apply (Nat.div_lt_iff_lt_mul hs).2
    simpa [z,Nat.mul_comm] using hbound
  · have hw := Nat.mod_add_div z.val w
    have hh := Nat.mod_add_div z.val s
    rw [hzw] at hw
    rw [hzs] at hh
    simpa [Nat.mul_comm, Nat.add_comm] using (show w*(z.val / w)=1+s*(z.val/s) by omega)

theorem tail_period {w s C T : ℕ} (hs : 0<s) (hsw : s<w) (co : w.Coprime s)
    (hC : 0<C) (hT : 2*(w*C)<T) :
    cfLen (w*(T+w*C)) (s*(T+w*C)+C) = cfLen (w*T) (s*T+C) := by
  obtain ⟨p,q,hp,det⟩ := neighboring_column hs hsw co
  have hpC : p*C ≤ w*C := Nat.mul_le_mul_right _ hp.le
  obtain ⟨X,hX⟩ := Nat.exists_eq_add_of_le (show p*C≤T by omega)
  have hDX : w*C < X := by omega
  have hD : 0<w*C := Nat.mul_pos (by omega) hC
  have h : SameLengths (X+w*C) (w*C) X (w*C) := by
    constructor
    · exact len_add _ _
    · rw [len_of_lt (show w*C<X+w*C by omega), len_of_lt hDX, len_add]
  have main := (transform w p s q det (by omega) hD (by omega) hD h).1
  have he : q*(w*C)=(p*s)*C+C := by
    calc q*(w*C)=(w*q)*C := by ring
         _=(p*s)*C+C := by rw [det]; ring
  rw [he] at main
  rw [hX]
  convert main using 1 <;> congr 1 <;> ring

#print axioms tail_period

end A336344Period

