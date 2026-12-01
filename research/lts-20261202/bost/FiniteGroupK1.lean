import FiniteKComparison
import FiniteComplexK1

noncomputable section
open scoped BostGroupL1
open BostGroupL1
namespace BostComparison

variable (G : Type*) [Group G] [Finite G]

/-- Over a finite group, injection into the space of complex coefficient vectors
proves finite dimensionality without a decomposition into irreducible representations. -/
theorem finiteDimensional_groupL1 : FiniteDimensional ℂ (GroupL1 G) := by
  let _ := Fintype.ofFinite G
  let f : GroupL1 G →ₗ[ℂ] (G → ℂ) := LinearMap.pi (fun g => lp.evalₗ (𝕜 := ℂ) (fun _ : G => ℂ) 1 g)
  exact FiniteDimensional.of_injective f (fun a b h => Subtype.ext h)

/-- The stable classes for the complex convolution algebra of a finite group form a singleton. -/
theorem finiteGroupK1_trivial : Subsingleton (BostStableK1.K1 (GroupL1 G)) := by
  let _ := finiteDimensional_groupL1 G
  exact BostStableK1.subsingleton_finite_K1

/-- The same computation for the reduced group C*-algebra. -/
theorem finiteReducedK1_trivial : Subsingleton (BostStableK1.K1 (reduced G).toSubalgebra) := by
  let _ := finiteGroupK1_trivial G
  exact (finiteK1 G).symm.injective.subsingleton

end BostComparison
#print axioms BostComparison.finiteGroupK1_trivial
#print axioms BostComparison.finiteReducedK1_trivial
