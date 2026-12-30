import High13OutsideEdge
import High13Swap61TaxDefs

namespace E151Next.NearFlow
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.Outside.Counting E151Next.Outside.Global
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z : Fin n}

lemma rough_plus (U : Finset (Fin n)) (z : Fin n) :
    (∑ x ∈ bareLabels G U z, bareCore G U x) ≤
      (bareLabels G U z).card + ∑ x ∈ N G z ∩ U, (bareCore G U x - 1) := by
  have add := sum_le_sum (s := bareLabels G U z)
    (f := bareCore G U) (g := fun x => 1 + (bareCore G U x - 1)) (fun _ _ => by omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at add
  exact add.trans (Nat.add_le_add_left (sum_le_sum_of_subset (filter_subset _ _)) _)

/-- Full degree exterior vertices permit the stronger four-incidence
estimate. Interior degree one in the bare graph of labels is free. -/
theorem active_full_four (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 12) :
    4*(active G U z).card + 16*(N G z ∩ U).card ≤
      20 + 4*spill G U z + 16*cross G U z + 4*(∑ x ∈ N G z ∩ U, (bareCore G U x - 1)) := by
  have rev := Outside.full_bound G (d := 12) D.fail (U := sites G U z)
    (fun h => hz (site_core G h)) hd (S := columns G U z) sdiff_subset (discardable G U z)
  have eq : sites G U z \ N G z = sites G U z := by
    ext x
    exact mem_sdiff.trans ⟨fun h => h.1,fun h => ⟨h,site_out G h⟩⟩
  rw [eq] at rev
  have h := active_pressure G D.core rev
  have lc : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card :=
    labels_card G U z
  have sc := columns_card G U z
  have disc := rough_plus G U z
  rw [full_empty G D hz hd]
  omega

private lemma pool_free4 (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 11)
    (one : (active G U z).Nonempty) : (freeSet G z).card ≤ 2 := by
  obtain ⟨u,hu⟩ := one
  obtain ⟨m,h,ht,_,e⟩ := active_in G hu
  have fr := Labels.slot_free_local G hz (active_sub G)
    (fun _ h => active_clean G h) ht
    (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,(mem_sdiff.mp m).2⟩,e⟩)
  have sp := free_sperner G (d := 11) D.fail hd fr
  have hc : c G z u = 1 := by unfold c; rw [e,card_singleton]
  rw [hc] at sp
  simpa using sp

private lemma free_size4 (D : Data G U) (hd : (N G z).card = 11) :
    2*(sites G U z ∩ freeSet G z).card ≤ 6 + spill G U z := by
  let F := sites G U z ∩ freeSet G z
  have bound : (∑ u ∈ F, (4 - c G z u)) ≤ 6 :=
    (sum_le_sum_of_subset inter_subset_right).trans (free_loss G (d := 11) D.fail D.diam hd)
  have e : (∑ u ∈ F, (c G u z - 2)) ≤ spill G U z :=
    sum_le_sum_of_subset (inter_subset_left.trans sdiff_subset)
  have range := sum_le_sum (s := F) (f := fun _ => (2 : ℕ))
    (g := fun u => (4 - c G z u) + (c G u z - 2)) (fun u _ => by rw [cc G u z]; omega)
  rw [sum_const,smul_eq_mul,sum_add_distrib,Nat.mul_comm _ 2] at range
  exact range.trans (add_le_add bound e)

theorem one_except (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 11)
    (exceptional : (N G z ∩ U).card = 3 → cross G U z = 0 →
      spill G U z = 0 → (∑ x ∈ N G z ∩ U, (bareCore G U x - 1)) = 0 →
      (sites G U z ∩ freeSet G z).card = 3 → False) :
    4*(active G U z).card + 16*(N G z ∩ U).card ≤
      20 + 8*(N G z ∩ U).card + 4*spill G U z + 12*cross G U z +
      4*(∑ x ∈ N G z ∩ U, (bareCore G U x - 1)) + (∑ u ∈ active G U z, alpha61 G U u) := by
  have rev := Outside.live_bound G (d := 12) D.fail (U := sites G U z)
    (fun h => hz (site_core G h)) (S := columns G U z) sdiff_subset (discardable G U z)
  have eq : sites G U z \ N G z = sites G U z := by
    ext x
    exact mem_sdiff.trans ⟨fun h => h.1,fun h => ⟨h,site_out G h⟩⟩
  rw [eq,hd] at rev
  have sc := columns_card G U z
  have cost := card_sdiff_add_card_inter (sites G U z) (freeSet G z)
  have h := active_pressure G (z := z) D.core
    (allowance := 2*(columns G U z).card + 2*(sites G U z ∩ freeSet G z).card) (by omega)
  have lc : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card :=
    labels_card G U z
  have disc := rough_plus G U z
  have f4 := free_size4 G D hd
  have hi := active_one G D hz hd
  have charge : 2*(∑ x ∈ N G z ∩ U, mass G U x) ≤
      4*(∑ x ∈ N G z ∩ U, (bareCore G U x - 1)) := by
    rw [mul_sum,mul_sum]
    refine sum_le_sum ?_
    intro x _
    unfold mass
    split <;> omega
  by_cases small : (N G z ∩ U).card ≤ 2
  · have old := active_one61 G D hz hd
    omega
  by_cases empty : (active G U z).card = 0
  · by_contra! low
    exact exceptional (by omega) (by omega) (by omega) (by omega) (by omega)
  have free := (show (sites G U z ∩ freeSet G z).card ≤ (freeSet G z).card
    from card_le_card inter_subset_right).trans (pool_free4 G D hz hd (card_pos.mp (by omega)))
  by_cases low : (bareLabels G U z).card ≤ 2 <;> omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.active_full_four
#print axioms E151Next.NearFlow.one_except
