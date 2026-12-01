import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.Algebra.Module.Basic

namespace BostRegular

open scoped ENNReal Topology
noncomputable section

abbrev H (G : Type*) := lp (fun _ : G => ℂ) 2
abbrev Op (G : Type*) := H G →L[ℂ] H G
abbrev A (G : Type*) := lp (fun _ : G => ℂ) 1

variable {G : Type*} [Group G]

open Classical in
def delta (g : G) : H G := lp.single 2 g (1 : ℂ)

/-- Take the coefficient at h after applying an operator to the delta mass at 1. -/
def coeff (h : G) : Op G →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : G => ℂ) 2 h).comp
    (ContinuousLinearMap.apply ℂ (H G) (delta 1))

lemma coeff_apply (h : G) (T : Op G) : coeff h T = T (delta 1) h := rfl

def integrated (ρ : G → Op G) (a : A G) : Op G := ∑' g, a g • ρ g

/-- Each coefficient is recovered exactly, including for infinite groups. -/
theorem coeff_integrated (ρ : G → Op G) (hρ : ∀ g, ρ g (delta 1) = delta g)
    (a : A G) (hs : Summable (fun g => a g • ρ g)) (h : G) :
    coeff h (integrated ρ a) = a h := by
  classical
  rw [integrated, (coeff h).map_tsum hs, tsum_eq_single h]
  · rw [map_smul, coeff_apply, hρ]
    simp [delta]
  · intro g hg
    rw [map_smul, coeff_apply, hρ]
    simp [delta, Pi.single_eq_of_ne (Ne.symm hg)]

theorem faithful (ρ : G → Op G) (hρ : ∀ g, ρ g (delta 1) = delta g)
    (hs : ∀ a : A G, Summable (fun g => a g • ρ g)) :
    Function.Injective (integrated ρ) := by
  intro a b h
  ext g
  simpa only [coeff_integrated ρ hρ a (hs a) g, coeff_integrated ρ hρ b (hs b) g]
    using congrArg (coeff g) h

/-- An integrated operator is in the norm closure of the finite complex span of the translations. -/
theorem mem_reduced_span (ρ : G → Op G) (a : A G) (hs : Summable (fun g => a g • ρ g)) :
    integrated ρ a ∈ (Submodule.span ℂ (Set.range ρ)).topologicalClosure := by
  classical
  let S := Submodule.span ℂ (Set.range ρ)
  apply S.isClosed_topologicalClosure.mem_of_tendsto hs.hasSum
  exact Filter.Eventually.of_forall fun s : Finset G =>
    S.le_topologicalClosure (S.sum_mem fun g _ => S.smul_mem (a g) (Submodule.subset_span ⟨g,rfl⟩))

end
end BostRegular

#print axioms BostRegular.coeff_integrated
#print axioms BostRegular.faithful
#print axioms BostRegular.mem_reduced_span
