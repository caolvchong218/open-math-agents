import FixedBeta
import AnchorScalar

namespace Fixed539
open AnchorScalar
noncomputable section

theorem beta_lower {d : ℕ} (hd : 0 < d) : E d ≤ beta d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : d = 1
    · norm_num [h,beta_one,E]
    obtain ⟨a,b,ha,hb,he,hc⟩ := beta_min (show 2 ≤ d by omega)
    have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
    have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
    have he' : (d:ℝ) = (a:ℝ)+(b:ℝ) := by exact_mod_cast he
    have hh := convex ha' hb'
    rw [← he'] at hh
    have hu := ih a (by omega) ha
    have hv := ih b (by omega) hb
    have hp := mul_le_mul_of_nonneg_left (add_le_add hu hv) (show 0 ≤ (d:ℝ)-1 by linarith)
    have hden : 0 < 1+beta a+beta b := by linarith [(beta_bounds ha).1,(beta_bounds hb).1]
    rw [hc,E,div_le_div_iff₀ (by linarith) hden]
    nlinarith only [hh,hp]

lemma double {d : ℕ} (hd : 0 < d) (he : beta d = E d) : beta (d+d) = E (d+d : ℕ) := by
  apply le_antisymm _ (beta_lower (by omega))
  refine (beta_le hd hd).trans_eq ?_
  have hp : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h₁ : 0 < 1+beta d+beta d := by linarith [(beta_bounds hd).1]
  have h₂ : 0 < 2*(d:ℝ)-1 := by linarith
  have h₃ : 0 < 2*((d:ℝ)+d)-1 := by linarith
  rw [E,Nat.cast_add,div_eq_div_iff h₁.ne' h₃.ne']
  rw [E,eq_div_iff h₂.ne'] at he
  nlinarith only [he]

theorem beta_pow_two (k : ℕ) : beta (2^k) = E ((2^k : ℕ) : ℝ) := by
  induction k with
  | zero => norm_num [beta_one,E]
  | succ k ih =>
    rw [pow_succ,mul_two]
    exact double (by positivity) ih

theorem beta_two : beta 2 = 2/3 := by
  have h := beta_pow_two 1
  norm_num [E] at h
  exact h

theorem beta_three : beta 3 = 5/8 := by
  obtain ⟨a,b,ha,hb,he,hc⟩ := beta_min (d:=3) (by omega)
  rcases (show (a=1 ∧ b=2) ∨ (a=2 ∧ b=1) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals rw [hc,beta_one,beta_two]; norm_num

theorem beta_four : beta 4 = 4/7 := by
  have h := beta_pow_two 2
  norm_num [E] at h
  exact h

end
end Fixed539
#print axioms Fixed539.beta_pow_two
#print axioms Fixed539.beta_three
