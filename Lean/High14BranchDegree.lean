import High14BranchCount

namespace E151Next.Frontier14.Slope
open E151Next.NearFlow (bareCore spill cross)
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.Outside.Counting E151Next.Outside.Global
open E151Next.Outside.Joint
open scoped Classical

variable {n d : ℕ} (G : SimpleGraph (Fin n)) {U S : Finset (Fin n)} {z : Fin n}

open E151Next.Outside.JointColumns
open E151Next.Outside.Flexible14 (prize)
open E151Next.NearFlow.Press22 (spokes spokes_ind spokes_link)

namespace Slope26


noncomputable def supporters (U : Finset (Fin n)) (z a : Fin n) :=
  (liveRows G U z).filter (G.Adj a)
noncomputable def touched (U : Finset (Fin n)) (z a : Fin n) :=
  (N G a ∩ U).filter (G.Adj z)

variable {a b : Fin n}

lemma need (D : Frontier14.Data G U) (hz : z ∉ U) (hd : (N G z).card = 12)
    (ht : (N G z ∩ U).card = 3) (e : spill G U z = 0) (p : cross G U z = 0)
    (fr : (freed G U z).card = 2) (af : a ∈ freed G U z) :
    11 ≤ (supporters G U z a).card + rough26 G U z := by
  have rev := Adjacent.live_degree G D.fail (U := sites G U z)
    (fun m => hz (site_core G m)) (S := columns G U z) sdiff_subset (discardable G U z)
    hd (mem_inter.mp af).2 (site_out G (mem_inter.mp af).1)
  have eq : sites G U z \ N G z = sites G U z := by
    ext x
    exact mem_sdiff.trans ⟨fun h => h.1,fun h => ⟨h,site_out G h⟩⟩
  rw [eq] at rev
  have sc := columns_card G U z
  have lc : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card := labels_card G U z
  have cost := card_sdiff_add_card_inter (sites G U z) (freeSet G z)
  unfold freed at fr
  have h := NearFlow.active_pressure G (z := z) D.core
    (allowance := (columns G U z).card + (supporters G U z a).card + 4)
    (by unfold supporters liveRows; omega)
  unfold rough26
  omega

lemma distinct_two (fr : (freed G U z).card = 2) (af : a ∈ freed G U z) :
    ∃ b ∈ freed G U z, a ≠ b := by
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < ((freed G U z).erase a).card by
    rw [card_erase_of_mem af,fr]; decide)
  exact ⟨b,(mem_erase.mp hb).2,(mem_erase.mp hb).1.symm⟩

lemma add_free (D : Frontier14.Data G U) (hd : (N G z).card = 12)
    (af : a ∈ freed G U z) (bf : b ∈ freed G U z) (ab : a ≠ b) :
    insert b (touched G U z a) ⊆ N G a ∩ U ∧ b ∉ touched G U z a := by
  have ba := free_adj G (d := 12) D.fail hd (mem_inter.mp af).2 (mem_inter.mp bf).2 ab
  exact ⟨insert_subset
    (mem_inter.mpr ⟨(memN G).mpr ba,site_core G (mem_inter.mp bf).1⟩) (filter_subset _ _),
    fun h => site_out G (mem_inter.mp bf).1 ((memN G).mpr (mem_filter.mp h).2)⟩

lemma degree26 (D : Frontier14.Data G U) (hz : z ∉ U) (hd : (N G z).card = 12)
    (ht : (N G z ∩ U).card = 3) (e : spill G U z = 0) (p : cross G U z = 0)
    (fr : (freed G U z).card = 2) (af : a ∈ freed G U z) :
    12 + (touched G U z a).card ≤ (N G a ∩ U).card + rough26 G U z := by
  obtain ⟨b,bf,ab⟩ := distinct_two G fr af
  obtain ⟨inc,ne⟩ := add_free G D hd af bf ab
  have sub : supporters G U z a ⊆ N G a ∩ U := by
    intro x hx
    obtain ⟨xl,ax⟩ := mem_filter.mp hx
    exact mem_inter.mpr ⟨(memN G).mpr ax,site_core G (mem_sdiff.mp xl).1⟩
  have dis : Disjoint (supporters G U z a) (insert b (touched G U z a)) := by
    apply Finset.disjoint_left.mpr
    intro x xs xi
    have m := mem_sdiff.mp (mem_filter.mp xs).1
    rcases mem_insert.mp xi with rfl|xr
    · exact m.2 (mem_inter.mp bf).2
    exact site_out G m.1 ((memN G).mpr (mem_filter.mp xr).2)
  have v := card_le_card (union_subset sub inc)
  rw [card_union_of_disjoint dis,card_insert_of_notMem ne] at v
  have := need G D hz hd ht e p fr af
  omega

end Slope26
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.Slope26.degree26
