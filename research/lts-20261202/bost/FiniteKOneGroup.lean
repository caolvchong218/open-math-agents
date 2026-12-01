import FiniteGroupK1
import StableGroup

noncomputable section
open scoped BostGroupL1
open BostGroupL1
namespace BostComparison

variable (G : Type*) [Group G]

private theorem complexPath (A : Type*) [NormedRing A] [NormedAlgebra ℂ A] :
    PathConnectedSpace A := inferInstance

local instance : PathConnectedSpace (GroupL1 G) := complexPath _
local instance : PathConnectedSpace (reduced G).toSubalgebra := complexPath _

/-- The coefficient comparison on K₁ as a homomorphism of abelian groups. -/
def onK1Hom : BostStableK1.K1 (GroupL1 G) →+ BostStableK1.K1 (reduced G).toSubalgebra :=
  BostStableK1.mapAddHom (comparison G).toRingHom (continuous_comparison G)

/-- For finite groups the canonical comparison is a K₁ group isomorphism. -/
def finiteK1Equiv [Finite G] : BostStableK1.K1 (GroupL1 G) ≃+ BostStableK1.K1 (reduced G).toSubalgebra :=
  BostStableK1.congrAddEquiv (finiteTopologicalEquiv G)

theorem finiteK1Equiv_apply [Finite G] (x : BostStableK1.K1 (GroupL1 G)) :
    finiteK1Equiv G x = onK1Hom G x := rfl

end BostComparison
#print axioms BostComparison.onK1Hom
#print axioms BostComparison.finiteK1Equiv
#print axioms BostComparison.finiteK1Equiv_apply
