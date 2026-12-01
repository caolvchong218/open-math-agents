import ReducedComparison
import StableK1
import KZero

noncomputable section
open scoped BostGroupL1
open BostGroupL1

namespace BostComparison

variable (G : Type*) [Group G]

theorem continuous_comparison : Continuous (comparison G) :=
  Continuous.subtype_mk (BostIntegrated.integrated (action G) Bost.norm_leftRegular_le).continuous _

/-- The coefficient homomorphism induces a homomorphism on topological K₀. -/
def onK0 : BostKZero.K0 (GroupL1 G) →+ BostKZero.K0 (reduced G).toSubalgebra :=
  BostKZero.map (comparison G).toRingHom (continuous_comparison G)

/-- The coefficient homomorphism acts on stable classes of invertible matrices. -/
def onK1 : BostStableK1.K1 (GroupL1 G) → BostStableK1.K1 (reduced G).toSubalgebra :=
  BostStableK1.map (comparison G).toRingHom (continuous_comparison G)

/-- The finite-group coefficient comparison as a topological algebra isomorphism. -/
def finiteTopologicalEquiv [Finite G] : GroupL1 G ≃A[ℂ] (reduced G).toSubalgebra :=
  { finiteComparisonEquiv G with
    continuous_toFun := continuous_comparison G
    continuous_invFun :=
      ((finiteComparisonEquiv G).symm.toLinearMap.mkContinuous (Nat.card G : ℝ)
          (inverse_bound G)).continuous }

/-- The induced stable topological K₁ comparison on any finite group is bijective. -/
def finiteK1 [Finite G] : BostStableK1.K1 (GroupL1 G) ≃ BostStableK1.K1 (reduced G).toSubalgebra :=
  BostStableK1.congr (finiteTopologicalEquiv G)

/-- For a finite group the induced comparison is an additive isomorphism on K₀. -/
def finiteK0 [Finite G] : BostKZero.K0 (GroupL1 G) ≃+ BostKZero.K0 (reduced G).toSubalgebra :=
  let e := finiteTopologicalEquiv G
  BostKZero.congr e.toAlgEquiv.toRingEquiv e.continuous e.symm.continuous

theorem finiteK0_apply [Finite G] (x : BostKZero.K0 (GroupL1 G)) :
    finiteK0 G x = onK0 G x := rfl

theorem finiteK1_apply [Finite G] (x : BostStableK1.K1 (GroupL1 G)) :
    finiteK1 G x = onK1 G x := rfl

end BostComparison

#print axioms BostComparison.finiteTopologicalEquiv
#print axioms BostComparison.finiteK1
#print axioms BostComparison.finiteK0
#print axioms BostComparison.finiteK0_apply
#print axioms BostComparison.finiteK1_apply
