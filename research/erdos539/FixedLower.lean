import MinComb
import FixedBeta

/-! A fixed-dimensional power lower bound, via anchored minima. -/
namespace Fixed539
noncomputable section
open MinComb

private def logN (n : ℕ) := Real.log (n : ℝ)
private lemma mono {m n : ℕ} (h : 0 < m) (h' : m ≤ n) : logN m ≤ logN n :=
  Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast h')
private lemma nn {n : ℕ} (h : 0 < n) : 0 ≤ logN n :=
  Real.log_nonneg (by exact_mod_cast h)
private lemma prod {m n : ℕ} (h : 0 < m) (h' : 0 < n) : logN (m*n) = logN m + logN n := by
  unfold logN
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

private lemma fac_mono {a b : ℕ} (h : a ≤ b) : factor a ≤ factor b := by
  have hh : 2^a ≤ 2^b := Nat.pow_le_pow_right (by decide) h
  unfold factor
  exact Nat.pow_le_pow_right (by decide) (by omega)

private lemma step {a b d : ℕ} (ha : 0 < a) (hb : 0 < b) (he : d=a+b)
    {N Z X Y T J K : ℝ} (hn : 0 ≤ N) (ht : 0 ≤ T)
    (hx : N ≤ T+Z+X) (hy : N ≤ T+Z+Y)
    (hu : beta a * X ≤ J+(a:ℝ)*T) (hv : beta b * Y ≤ K+(b:ℝ)*T)
    (hjk : J+K ≤ Z) : beta d * N ≤ Z+(d:ℝ)*T := by
  have pa : 0 < beta a := by linarith [(beta_bounds ha).1]
  have pb : 0 < beta b := by linarith [(beta_bounds hb).1]
  have pd : 0 < 1+beta a+beta b := by linarith
  have de : (d:ℝ) = (a:ℝ)+(b:ℝ) := by exact_mod_cast he
  have hd : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have h : beta d ≤ (beta a+beta b)/(1+beta a+beta b) := by
    rw [he]; exact beta_le ha hb
  refine (mul_le_mul_of_nonneg_right h hn).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ pd]
  have q := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd ht) (add_nonneg pa.le pb.le)
  have h₁ := mul_le_mul_of_nonneg_left hx pa.le
  have h₂ := mul_le_mul_of_nonneg_left hy pb.le
  have ht' := congrArg (fun u : ℝ => u*T) de
  nlinarith only [h₁,h₂,hu,hv,hjk,q,ht']

private lemma bound (t : ℝ) (ht : 0 ≤ t) (d : ℕ) :
    ∀ (ι : Type) [Fintype ι], Fintype.card ι = d → 0 < d → logN (factor d) ≤ t →
      ∀ A : Finset (ι → ℝ), A.Nonempty →
        beta d * logN A.card ≤ logN (M A) + (d:ℝ)*t := by
  induction d using Nat.strong_induction_on with
  | h d IH =>
    intro ι inst hdpos hd hf A hn
    have hm := M_pos hn
    have hc := hn.card_pos
    have fp := factor_pos d
    rcases MinComb.split A hn with h | ⟨κ,τ,ik,it,U,V,hk,hl,hs,hu,hv,hnu,hnv,huv⟩
    · rw [hdpos] at h
      have h₁ := mono hc h
      rw [prod fp hm] at h₁
      have h₂ := mul_le_mul_of_nonneg_right (beta_bounds hd).2 (nn hc)
      have h₃ := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ d by exact_mod_cast hd) ht
      linarith
    · let _ : Fintype κ := ik
      let _ : Fintype τ := it
      rw [hdpos] at hs hnu hnv
      have f : ∀ a ≤ d, logN (factor a) ≤ t := fun a ha =>
        (mono (factor_pos a) (fac_mono ha)).trans hf
      have iu := IH (Fintype.card κ) (by omega) κ rfl hk (f _ (by omega)) U hu
      have iv := IH (Fintype.card τ) (by omega) τ rfl hl (f _ (by omega)) V hv
      have p₁ := mono hc hnu
      have p₂ := mono hc hnv
      have p₃ := mono (Nat.mul_pos (M_pos hu) (M_pos hv)) huv
      rw [prod (Nat.mul_pos fp hm) hu.card_pos,prod fp hm] at p₁
      rw [prod (Nat.mul_pos fp hm) hv.card_pos,prod fp hm] at p₂
      rw [prod (M_pos hu) (M_pos hv)] at p₃
      exact step hk hl hs (nn hc) ht (by linarith only [p₁,hf])
        (by linarith only [p₂,hf]) iu iv p₃

theorem lower (d : ℕ) (hd : 0 < d) : ∃ c : ℝ, 0 < c ∧
    ∀ (ι : Type) [Fintype ι], Fintype.card ι = d → ∀ A : Finset (ι → ℝ),
    A.Nonempty → c * (A.card:ℝ)^(beta d) ≤ (M A : ℝ) := by
  let t := logN (factor d)
  refine ⟨Real.exp (-(d:ℝ)*t),Real.exp_pos _,?_⟩
  intro ι inst hi A hn
  have h := bound t (nn (factor_pos d)) d ι hi hd le_rfl A hn
  have ha : (0:ℝ) < A.card := by exact_mod_cast hn.card_pos
  have hm : (0:ℝ) < M A := by exact_mod_cast M_pos hn
  rw [Real.rpow_def_of_pos ha, ← Real.exp_add, ← Real.exp_log hm,Real.exp_le_exp]
  unfold logN at h
  linarith
end
end Fixed539
#print axioms Fixed539.lower
