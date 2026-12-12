import FixedValues

namespace Fixed539
open AnchorScalar
noncomputable section

lemma convex_eq {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (he : (a+b-1)*(E a+E b) = a+b) : a = b := by
  have pa : 2*a-1 ≠ 0 := by linarith
  have pb : 2*b-1 ≠ 0 := by linarith
  have eqn : ((a+b-1)*(E a + E b)-(a+b))*(2*a-1)*(2*b-1)
      = (a-b)^2 := by
    unfold E
    have pa' : a*2-1 ≠ 0 := by linarith
    have pb' : b*2-1 ≠ 0 := by linarith
    field_simp [pa,pb,pa',pb']
    <;> ring
  rw [he,sub_self,zero_mul,zero_mul] at eqn
  nlinarith [sq_nonneg (a-b)]

lemma min_split_eq {d a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hd : d = a+b) (he : beta d = E d)
    (hc : beta d = (beta a+beta b)/(1+beta a+beta b)) :
    a = b ∧ beta a = E a := by
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hd' : (d:ℝ) = (a:ℝ)+(b:ℝ) := by exact_mod_cast hd
  have hD : 0 < 2*(d:ℝ)-1 := by linarith
  have hS : 0 < 1+beta a+beta b := by
    linarith [(beta_bounds ha).1,(beta_bounds hb).1]
  have hc' : (d:ℝ) = ((d:ℝ)-1)*(beta a+beta b) := by
    rw [he,E,div_eq_div_iff hD.ne' hS.ne'] at hc
    nlinarith only [hc]
  have lowera := beta_lower ha
  have lowerb := beta_lower hb
  have hv := convex ha' hb'
  have hsum : E a+E b = beta a+beta b := by
    have hmul := mul_le_mul_of_nonneg_left (add_le_add lowera lowerb)
      (show 0 ≤ (d:ℝ)-1 by linarith)
    rw [← hd'] at hv
    nlinarith only [hc',hv,hmul,show 0 < (d:ℝ)-1 by linarith]
  have hab : (a:ℝ) = b := convex_eq ha' hb' (by rw [hsum,← hd']; exact hc'.symm)
  exact ⟨by exact_mod_cast hab,by linarith only [hsum,lowera,lowerb]⟩

theorem beta_eq_lower_iff {d : ℕ} (hd : 0 < d) :
    beta d = E d ↔ ∃ k : ℕ, d = 2^k := by
  constructor
  · intro he
    induction d using Nat.strong_induction_on with
    | h d ih =>
      by_cases h : d = 1
      · exact ⟨0,by simpa using h⟩
      obtain ⟨a,b,ha,hb,hab,hc⟩ := beta_min (show 2 ≤ d by omega)
      obtain ⟨heq,hea⟩ := min_split_eq ha hb hab he hc
      obtain ⟨k,hk⟩ := ih a (by omega) ha hea
      refine ⟨k+1,?_⟩
      rw [hab,← heq,hk,pow_succ,mul_two]
  · rintro ⟨k,rfl⟩
    exact beta_pow_two k

theorem beta_strict_lower {d : ℕ} (hd : 0 < d) (h : ¬ ∃ k : ℕ, d = 2^k) :
    E d < beta d := by
  exact lt_of_le_of_ne (beta_lower hd) (fun he => h ((beta_eq_lower_iff hd).mp he.symm))

end
end Fixed539
#print axioms Fixed539.beta_eq_lower_iff
#print axioms Fixed539.beta_strict_lower
