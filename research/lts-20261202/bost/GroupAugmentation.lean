import IntegratedConvolution
import ScalarKZero

noncomputable section
open scoped BostGroupL1
open BostGroupL1 BostKZero
namespace BostAugmentation

variable (G : Type*) [Group G]

/-- Sum of all coefficients, i.e. the integrated trivial representation. -/
def augmentation : GroupL1 G →ₐ[ℂ] ℂ :=
  BostIntegrated.integratedAlgHom (1 : G →* ℂ) (fun g => by simp)

theorem augmentation_apply (x : GroupL1 G) : augmentation G x = ∑' g, x g := by
  change (∑' g, x g • (1 : G →* ℂ) g) = _
  simp

theorem continuous_augmentation : Continuous (augmentation G) :=
  (BostIntegrated.integrated (1 : G →* ℂ) (fun g => by simp)).continuous

/-- Applying the augmentation to an idempotent matrix and then taking its rank
induces an integer-valued invariant on the full K₀ group. -/
def dimension : K0 (GroupL1 G) →+ ℤ := rankHom.comp
  (BostKZero.map (augmentation G).toRingHom (continuous_augmentation G))

theorem dimension_unit : dimension G (unitClass (GroupL1 G)) = 1 := by
  change rankHom (BostKZero.map _ _ (ofIdem (n := 1) ⟨1,_⟩)) = 1
  rw [map_ofIdem]
  have h : mapIdem (augmentation G).toRingHom (⟨1,one_mul _⟩ : Idem (GroupL1 G) 1) = ⟨1,one_mul _⟩ := Subtype.ext (map_one _)
  rw [h]; exact rankHom_unit

/-- The unit supplies a split copy of the integers in K₀(ℓ¹(G)) for every discrete group. -/
theorem dimension_splits : Function.LeftInverse (dimension G)
    (zmultiplesHom (K0 (GroupL1 G)) (unitClass (GroupL1 G))) := by
  intro z
  simp [zmultiplesHom_apply, map_zsmul, dimension_unit]

end BostAugmentation
#print axioms BostAugmentation.augmentation_apply
#print axioms BostAugmentation.dimension_splits
