import High14LowerCut
import High14UpperBase
import High13OutsideSlope

namespace E151Next
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.Outside.Global
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- A bound independent of the ambient order and Ramsey threshold. -/
theorem minimal_order (E : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (_sub : E ≤ G) (no : ¬ HasHit E) (minimal : ∀ F, F < E → HasHit F)
    (inside : ∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ links G U u)
    (out : ∀ x ∉ U, N E x = ∅) : 16 ≤ U.card := by
  have D : CoreLower.Support E U :=
    ⟨no,minimal,fun u h => ⟨(inside u h).1,(inside u h).2.trans (links_core G U u)⟩,out⟩
  exact D.sixteen

namespace Frontier14
variable {U : Finset (Fin n)} {z : Fin n}

/-- The cost is charged only on bare labels. Each label absorbs the
first three half units of internal bare degree before summation. -/
theorem full_discount (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 13) :
    4*(N G z ∩ U).card ≤ 4 + 4*NearFlow.cross G U z + 2*NearFlow.spill G U z +
      ∑ h ∈ N G z ∩ U, (2*NearFlow.bareCore G U h - 3) := by
  have rev := Outside.full_bound G (d := 13) D.fail (U := sites G U z)
    (fun h => hz (site_core G h)) hd (S := columns G U z) sdiff_subset (discardable G U z)
  have eq : sites G U z \ N G z = sites G U z := by
    ext x
    exact mem_sdiff.trans ⟨fun h => h.1,fun h => ⟨h,site_out G h⟩⟩
  rw [eq] at rev
  have h := NearFlow.active_pressure G D.core rev
  have lc := labels_card G U z
  change (bareLabels G U z).card + NearFlow.cross G U z = _ at lc
  have sc := columns_card G U z
  have pay (v : Fin n) (_ : v ∈ bareLabels G U z) :
      2*NearFlow.bareCore G U v ≤ 3 + (2*NearFlow.bareCore G U v - 3) := by omega
  have b := sum_le_sum pay
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at b
  have le := sum_le_sum_of_subset (f := fun x => 2*NearFlow.bareCore G U x - 3)
    (show bareLabels G U z ⊆ N G z ∩ U from filter_subset _ _)
  by_cases two : 2 ≤ (bareLabels G U z).card <;> omega

end Frontier14
end E151Next
#print axioms E151Next.minimal_order
#print axioms E151Next.Frontier14.full_discount
