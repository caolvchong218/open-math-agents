import FixedBeta
import FixedScale
import FixedJoin

/-! Fixed-dimensional construction on the logarithmic scale. -/
namespace Fixed539
open FixedJoin

theorem upper_exp (d : ℕ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
      ∃ A : Finset (Fin d → ℤ), Real.exp x ≤ A.card ∧
        (D A : ℝ) ≤ C * Real.exp (beta d*x) ∧ (diff A : ℝ) ≤ C * Real.exp x := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h1 : d = 1
    · subst d
      refine ⟨4, by norm_num, ?_⟩
      intro x hx
      obtain ⟨j,hj,lo,up⟩ := scale_ceil x hx
      obtain ⟨A,hA,hD,hF⟩ := one_dim j hj
      refine ⟨A, by rw [hA]; exact lo, ?_, ?_⟩
      · rw [beta_one, one_mul]
        have : (D A : ℝ) ≤ 2*(j:ℝ) := by exact_mod_cast hD
        linarith
      · have : (diff A : ℝ) ≤ 2*(j:ℝ) := by exact_mod_cast hF
        linarith
    · obtain ⟨a,b,ha,hb,eq,bet⟩ := beta_min (show 2 ≤ d by omega)
      obtain ⟨C,hC,hu⟩ := ih a (by omega) ha
      obtain ⟨F,hF,hv⟩ := ih b (by omega) hb
      subst d
      refine ⟨4*C*F+2*(C+F), by positivity, ?_⟩
      intro x hx
      have hs : 1 ≤ beta a + beta b := by
        linarith [(beta_bounds ha).1, (beta_bounds hb).1]
      obtain ⟨y,j,hy,hj,lo,up,hdiv,hprod⟩ := fixed_scale hx hs
      obtain ⟨U,huc,hud,huf⟩ := hu y hy
      obtain ⟨V,hvc,hvd,hvf⟩ := hv y hy
      obtain ⟨A,hac,had,haf⟩ := suspend ha hb hj U V
      have c := counts hC.le hF.le (show (0:ℝ) ≤ j by positivity)
        (show (0:ℝ) ≤ D U by positivity) (show (0:ℝ) ≤ D V by positivity)
        (show (0:ℝ) ≤ diff U by positivity) (show (0:ℝ) ≤ diff V by positivity)
        hud hvd huf hvf up hdiv hprod
      refine ⟨A, ?_, ?_, ?_⟩
      · rw [hac, Nat.cast_mul, Nat.cast_mul]
        refine lo.trans ?_
        gcongr
      · rw [bet]
        exact le_trans (by exact_mod_cast had) c.1
      · exact le_trans (by exact_mod_cast haf) c.2

theorem upper (d : ℕ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∃ A : Finset (Fin d → ℤ),
      n ≤ A.card ∧ (FixedJoin.D A : ℝ) ≤ C * (n:ℝ) ^ beta d := by
  obtain ⟨C,hC,h⟩ := upper_exp d hd
  refine ⟨C,hC,?_⟩
  intro n hn
  have hnp : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨A,hA,hD,_⟩ := h (Real.log n) (Real.log_nonneg (by exact_mod_cast hn))
  rw [Real.exp_log hnp] at hA
  refine ⟨A, by exact_mod_cast hA, ?_⟩
  rw [Real.rpow_def_of_pos hnp, mul_comm (Real.log _)]
  exact hD
end Fixed539
#print axioms Fixed539.upper
