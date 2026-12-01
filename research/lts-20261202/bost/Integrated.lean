import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.CompleteCodomain

/-! Integration of a contractive discrete representation against complex ℓ¹ coefficients. -/

noncomputable section
open scoped ENNReal

namespace BostIntegrated

variable {G A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

abbrev L1 (G : Type*) := lp (fun _ : G => ℂ) 1

private theorem coeffNorm (f : L1 G) : HasSum (fun s => ‖f s‖) ‖f‖ := by
  simpa using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) f

variable (R : G → A) (hR : ∀ g, ‖R g‖ ≤ 1)

section Bounded
include hR

omit [CompleteSpace A] in
theorem terms_norm_summable (f : L1 G) : Summable fun g => ‖f g • R g‖ := by
  apply (coeffNorm f).summable.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro g
  rw [norm_smul]
  simpa using mul_le_mul_of_nonneg_left (hR g) (norm_nonneg (f g))

omit [CompleteSpace A] in
theorem sum_norm_le (f : L1 G) : ‖∑' g, f g • R g‖ ≤ ‖f‖ := by
  calc
    ‖∑' g, f g • R g‖ ≤ ∑' g, ‖f g • R g‖ :=
      norm_tsum_le_tsum_norm (terms_norm_summable R hR f)
    _ ≤ ∑' g, ‖f g‖ := by
      refine (terms_norm_summable R hR f).tsum_le_tsum ?_ (coeffNorm f).summable
      intro g
      rw [norm_smul]
      simpa using mul_le_mul_of_nonneg_left (hR g) (norm_nonneg (f g))
    _ = ‖f‖ := (coeffNorm f).tsum_eq

/-- Operator-norm convergent integration of any pointwise contractive family. -/
def integrated : L1 G →L[ℂ] A :=
  LinearMap.mkContinuous
    { toFun f := ∑' g, f g • R g
      map_add' f h := by
        change (∑' g, (f g+h g) • R g) = _
        simp only [add_smul]
        exact (terms_norm_summable R hR f).of_norm.tsum_add (terms_norm_summable R hR h).of_norm
      map_smul' c f := by
        change (∑' g, (c * f g) • R g) = _
        simp only [mul_smul]
        exact (terms_norm_summable R hR f).of_norm.tsum_const_smul c }
    1 (fun f => by simpa using sum_norm_le R hR f)

theorem integrated_apply (f : L1 G) : integrated R hR f = ∑' g, f g • R g := rfl

theorem norm_integrated_le : ‖integrated R hR‖ ≤ 1 :=
  (integrated R hR).opNorm_le_bound zero_le_one
    (fun f => by simpa only [integrated_apply, one_mul] using sum_norm_le R hR f)

theorem integrated_single [DecidableEq G] (s : G) (c : ℂ) :
    integrated R hR (lp.single 1 s c) = c • R s := by
  rw [integrated_apply,tsum_eq_single s]
  · simp
  · intro t ht
    simp [lp.single_apply,Pi.single_eq_of_ne ht]

end Bounded

section Isometries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable [Group G] (ρ : G →* (E ≃ₗᵢ[ℂ] E))

/-- The original group representation as a homomorphism to the operator algebra. -/
def operators : G →* (E →L[ℂ] E) where
  toFun g := (ρ g).toLinearIsometry.toContinuousLinearMap
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

omit [CompleteSpace E] in
theorem norm_operators_le (g : G) : ‖operators ρ g‖ ≤ 1 :=
  (ρ g).toLinearIsometry.norm_toContinuousLinearMap_le

/-- Integrated form of a group representation by surjective linear isometries. -/
def integratedIsometries : L1 G →L[ℂ] (E →L[ℂ] E) :=
  integrated (operators ρ) (norm_operators_le ρ)

theorem integratedIsometries_contracts (f : L1 G) : ‖integratedIsometries ρ f‖ ≤ ‖f‖ :=
  sum_norm_le _ (norm_operators_le ρ) f

theorem integratedIsometries_single [DecidableEq G] (s : G) (c : ℂ) :
    integratedIsometries ρ (lp.single 1 s c) = c • operators ρ s :=
  integrated_single _ (norm_operators_le ρ) s c

end Isometries
end BostIntegrated

#print axioms BostIntegrated.integratedIsometries_contracts
#print axioms BostIntegrated.integratedIsometries_single
