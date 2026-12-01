import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic.NormNum

/-! The finite left regular representation on the actual complex Hilbert space ℓ²(G). -/
namespace Bost
open scoped lp
noncomputable section

variable {G : Type*} [Group G]

private def permute (e : G ≃ G) (v : ℓ²(G, ℂ)) : ℓ²(G, ℂ) :=
  ⟨fun x => v (e x), memℓp_gen <|
    (e.summable_iff (f := fun x => ‖v x‖ ^ (2 : ENNReal).toReal)).2
    ((lp.memℓp v).summable (by norm_num))⟩

/-- Left translation sends v to the function x ↦ v (g⁻¹ x). -/
def leftShift (g : G) : ℓ²(G, ℂ) ≃ₗᵢ[ℂ] ℓ²(G, ℂ) where
  toFun := permute (Equiv.mulLeft g⁻¹)
  invFun := permute (Equiv.mulLeft g)
  left_inv v := by
    apply lp.ext
    funext x
    change v (g⁻¹*(g*x))=v x
    simp
  right_inv v := by
    apply lp.ext
    funext x
    change v (g*(g⁻¹*x))=v x
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    exact congrArg (fun z : ℝ => z ^ (1 / (2 : ENNReal).toReal))
      ((Equiv.mulLeft g⁻¹).tsum_eq (fun x => ‖v x‖ ^ (2 : ENNReal).toReal))

@[simp] theorem leftShift_apply (g x : G) (v : ℓ²(G, ℂ)) : leftShift g v x = v (g⁻¹*x) := rfl

abbrev L2Operators (G : Type*) := ℓ²(G, ℂ) →L[ℂ] ℓ²(G, ℂ)

/-- The regular representation of G as bounded operators, with the standard product order. -/
def leftRegular (G : Type*) [Group G] : G →* L2Operators G where
  toFun g := (leftShift g).toLinearIsometry.toContinuousLinearMap
  map_one' := by
    ext v x
    change v ((1 : G)⁻¹*x) = v x
    simp
  map_mul' g h := by
    ext v x
    change v ((g*h)⁻¹*x)=v (h⁻¹*(g⁻¹*x))
    simp [mul_assoc]

theorem norm_leftRegular_le (g : G) : ‖leftRegular G g‖ ≤ 1 :=
  (leftShift g).toLinearIsometry.norm_toContinuousLinearMap_le

theorem inner_leftShift (g : G) (x y : ℓ²(G, ℂ)) :
    inner ℂ (leftShift g x) (leftShift g y) = inner ℂ x y :=
  (leftShift g).inner_map_map x y

/-- Extension by linearity to the finitely supported complex group algebra. -/
def finiteRegular (G : Type*) [Group G] : MonoidAlgebra ℂ G →ₐ[ℂ] L2Operators G :=
  MonoidAlgebra.lift ℂ _ G (leftRegular G)

theorem finiteRegular_sum (a : MonoidAlgebra ℂ G) :
    finiteRegular G a = ∑ g ∈ a.coeff.support, a.coeff g • leftRegular G g :=
  MonoidAlgebra.lift_apply _ _

theorem finiteRegular_contract (a : MonoidAlgebra ℂ G) :
    ‖finiteRegular G a‖ ≤ ∑ g ∈ a.coeff.support, ‖a.coeff g‖ := by
  rw [finiteRegular_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => ?_)
  rw [norm_smul]
  simpa using mul_le_mul_of_nonneg_left (norm_leftRegular_le g) (norm_nonneg (a.coeff g))

theorem star_leftRegular (g : G) : star (leftRegular G g) = leftRegular G g⁻¹ := by
  change ContinuousLinearMap.adjoint (leftShift g : L2Operators G) = _
  rw [(leftShift g).adjoint_eq_symm]
  ext v x
  change v (g*x)=v (g⁻¹⁻¹*x)
  simp

/-- Translation permutes the canonical delta vectors of the Hilbert space. -/
theorem leftRegular_single [DecidableEq G] (g h : G) (z : ℂ) :
    leftRegular G g (lp.single 2 h z) = lp.single 2 (g*h) z := by
  apply lp.ext
  funext x
  change (lp.single 2 h z : ℓ²(G, ℂ)) (g⁻¹*x) = (lp.single 2 (g*h) z : ℓ²(G, ℂ)) x
  by_cases hx : x=g*h
  · subst x
    simp
  · have hn : g⁻¹*x ≠ h := by
      intro he
      exact hx ((inv_mul_eq_iff_eq_mul).1 he)
    simp [lp.single_apply, hx, hn]

theorem leftRegular_deltaOne [DecidableEq G] (g : G) :
    leftRegular G g (lp.single 2 (1:G) (1:ℂ)) = lp.single 2 g (1:ℂ) := by
  simpa using leftRegular_single g (1:G) (1:ℂ)

#print axioms leftRegular_deltaOne

#print axioms star_leftRegular

#print axioms finiteRegular_contract
#print axioms inner_leftShift
end
end Bost

