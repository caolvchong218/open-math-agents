import Regular
import Mathlib.Topology.Algebra.StarSubalgebra

/-! The norm-closed span of the translation operators, with its inherited algebra and star. -/
namespace Bost
noncomputable section
variable {G : Type*} [Group G]

theorem star_mem_finite_range (a : MonoidAlgebra ℂ G) :
    star (finiteRegular G a) ∈ (finiteRegular G).range := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, star_add]
    exact (finiteRegular G).range.add_mem hx hy
  | single g c =>
    refine ⟨MonoidAlgebra.single g⁻¹ (star c), ?_⟩
    simp [finiteRegular, star_smul, star_leftRegular]

/-- The algebra of finite translation operators is a unital star-subalgebra of B(ℓ²(G)). -/
def finiteTranslationAlgebra (G : Type*) [Group G] : StarSubalgebra ℂ (L2Operators G) where
  toSubalgebra := (finiteRegular G).range
  star_mem' := by
    rintro _ ⟨a,rfl⟩
    exact star_mem_finite_range a

theorem finiteTranslationAlgebra_toSubmodule (G : Type*) [Group G] :
    (finiteTranslationAlgebra G).toSubalgebra.toSubmodule =
      Submodule.span ℂ (Set.range (leftRegular G)) := by
  apply le_antisymm
  · rintro T ⟨a,rfl⟩
    change finiteRegular G a ∈ Submodule.span ℂ (Set.range (leftRegular G))
    rw [finiteRegular_sum]
    exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro T ⟨g,rfl⟩
    exact ⟨MonoidAlgebra.single g (1:ℂ), by simp [finiteRegular]⟩

/-- The concrete reduced group C*-algebra as the operator-norm closure of the finite
    left regular image. -/
def reducedGroupAlgebra (G : Type*) [Group G] : StarSubalgebra ℂ (L2Operators G) :=
  (finiteTranslationAlgebra G).topologicalClosure

theorem reducedGroupAlgebra_toSubmodule (G : Type*) [Group G] :
    (reducedGroupAlgebra G).toSubalgebra.toSubmodule =
      (Submodule.span ℂ (Set.range (leftRegular G))).topologicalClosure := by
  rw [← finiteTranslationAlgebra_toSubmodule G]
  rfl

theorem isClosed_reducedGroupAlgebra (G : Type*) [Group G] :
    IsClosed (reducedGroupAlgebra G : Set (L2Operators G)) :=
  (finiteTranslationAlgebra G).isClosed_topologicalClosure

#print axioms reducedGroupAlgebra_toSubmodule
end
end Bost

