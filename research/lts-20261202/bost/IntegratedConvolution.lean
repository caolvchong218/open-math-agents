import Integrated
import BostTransport

/-! The integrated form is a unital algebra homomorphism for NicholasWierenga's
convolution algebra in the previously registered BostTransport contribution. -/

noncomputable section
open scoped BostGroupL1
open BostGroupL1

namespace BostIntegrated

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
variable (R : G →* A) (hR : ∀ g, ‖R g‖ ≤ 1)

theorem integrated_leftTranslate (s : G) (y : GroupL1 G) :
    integrated R hR (leftTranslate s y) = R s * integrated R hR y := by
  calc
    integrated R hR (leftTranslate s y) = ∑' t, y (s⁻¹*t) • R t := rfl
    _ = ∑' t, y t • R (s*t) := by
      simpa using ((Equiv.mulLeft s).tsum_eq (fun t => y (s⁻¹*t) • R t)).symm
    _ = ∑' t, R s * (y t • R t) := by simp only [map_mul, Algebra.mul_smul_comm]
    _ = R s * integrated R hR y :=
      (terms_norm_summable R hR y).of_norm.tsum_mul_left (R s)

theorem integrated_convolution (x y : GroupL1 G) :
    integrated R hR (convolution x y) = integrated R hR x * integrated R hR y := by
  calc
    integrated R hR (convolution x y) = ∑' s, integrated R hR (x s • leftTranslate s y) :=
      (integrated R hR).map_tsum (summable_norm_terms x y).of_norm
    _ = ∑' s, (x s • R s) * integrated R hR y := by
      simp only [map_smul, integrated_leftTranslate, Algebra.smul_mul_assoc]
    _ = integrated R hR x * integrated R hR y :=
      (terms_norm_summable R hR x).of_norm.tsum_mul_right _

theorem integrated_dirac (s : G) : integrated R hR (dirac s) = R s := by
  classical
  simpa [dirac] using integrated_single R hR s (1 : ℂ)

theorem integrated_one : integrated R hR (1 : GroupL1 G) = 1 := by
  change integrated R hR (dirac (1 : G)) = 1
  rw [integrated_dirac, map_one]

/-- Every contractive multiplicative family integrates to a unital algebra
homomorphism on the complex Banach group algebra. -/
def integratedAlgHom : GroupL1 G →ₐ[ℂ] A where
  toFun := integrated R hR
  map_one' := integrated_one R hR
  map_mul' := integrated_convolution R hR
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, integrated_one, Algebra.algebraMap_eq_smul_one]

theorem integratedAlgHom_contracts (x : GroupL1 G) : ‖integratedAlgHom R hR x‖ ≤ ‖x‖ :=
  sum_norm_le R hR x

/-- The Dirac coefficients determine a bounded linear extension uniquely. -/
theorem integrated_unique (T : GroupL1 G →L[ℂ] A) (h : ∀ s, T (dirac s) = R s) :
    T = integrated R hR := by
  classical
  apply lp.ext_continuousLinearMap (by simp)
  intro s
  apply ContinuousLinearMap.ext
  intro c
  change T (lp.single 1 s c) = integrated R hR (lp.single 1 s c)
  have hc : lp.single 1 s c = c • dirac s := by
    simpa [dirac] using (lp.single_smul (E := fun _ : G => ℂ) 1 s c (1 : ℂ))
  rw [hc, map_smul, map_smul, h, integrated_dirac]

section Isometries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable (ρ : G →* (E ≃ₗᵢ[ℂ] E))

def isometricAlgHom : GroupL1 G →ₐ[ℂ] (E →L[ℂ] E) :=
  integratedAlgHom (operators ρ) (norm_operators_le ρ)

theorem isometricAlgHom_dirac (s : G) : isometricAlgHom ρ (dirac s) = operators ρ s :=
  integrated_dirac _ (norm_operators_le ρ) s

theorem isometricAlgHom_contracts (x : GroupL1 G) : ‖isometricAlgHom ρ x‖ ≤ ‖x‖ :=
  integratedAlgHom_contracts _ (norm_operators_le ρ) x

theorem isometricAlgHom_apply_vector (x : GroupL1 G) (v : E) :
    isometricAlgHom ρ x v = ∑' s, x s • ρ s v :=
  (ContinuousLinearMap.apply ℂ E v).map_tsum
    (terms_norm_summable (operators ρ) (norm_operators_le ρ) x).of_norm

end Isometries
end BostIntegrated

#print axioms BostIntegrated.integratedAlgHom
#print axioms BostIntegrated.integratedAlgHom_contracts
#print axioms BostIntegrated.integrated_unique
#print axioms BostIntegrated.isometricAlgHom
#print axioms BostIntegrated.isometricAlgHom_apply_vector
