import High14Upper74Rate24
import High14Upper74Retain
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Labels E151Next.Outside.Global E151Next.Outside.Joint
namespace Retain
variable {z : Fin n}

lemma full (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card ≤ 24)
    (hz : z ∉ U) (hd : (N G z).card = 13) :
    12 * (received G U z).card + 48 * (N G z ∩ U).card ≤ 48 + weight24 G U z := by
  have empty := active_empty G D hd
  have sub := card_le_card (received_sub G U z)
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
  have pay (v : Fin n) (hv : v ∈ bareLabels G U z) :
      12*bareCore G U v ≤ 6 + tax24 (bareCore G U v) := by
    have vu := (mem_inter.mp (mem_filter.mp hv).1).2
    have high := ten G D hn (by omega) vu
    have k := D.core.eight v vu
    have b := bare_gap G U v
    have e := gap_card G U v
    unfold tax24
    split_ifs <;> omega
  have b := sum_le_sum pay
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at b
  have le := sum_le_sum_of_subset (f := fun x => tax24 (bareCore G U x))
    (show bareLabels G U z ⊆ N G z ∩ U from filter_subset _ _)
  unfold weight24 extra24
  by_cases two : 2 ≤ (bareLabels G U z).card <;> omega


lemma walk24 (D : Frontier14.Data G U) (hz : z ∉ U) (hm : U.card ≤ 24) :
    10 * (N G z ∩ U).card + (received G U z).card ≤ spill G U z + contacts G U z + 48 := by
  have bound := Outside.Next.walk_strength G D.diam D.core hz
  have inc : received G U z ⊆ pool G U U z := by
    intro u hu
    obtain ⟨xm,h,ht,_,e⟩ := active_in G (received_sub G U z hu)
    exact mem_biUnion.mpr ⟨h,ht,mem_filter.mpr ⟨xm,e⟩⟩
  have cap : (received G U z).card ≤ singlesAt G U U z :=
    (card_le_card inc).trans_eq (pool_card G U U z)
  unfold over at bound
  unfold spill
  omega




lemma low (D : Frontier14.Data G U) (hz : z ∉ U) (hm : U.card ≤ 24)
    (hd : (N G z).card ≤ 11) :
    12 * (received G U z).card + 48 * (N G z ∩ U).card ≤ 48 + weight24 G U z := by
  have cap := (card_le_card (received_sub G U z)).trans (active_cap G D z)
  have w := walk24 G D hz hm
  have mono : (∑ u ∈ received G U z, feeFlat G U u) ≤
      ∑ u ∈ received G U z, fee24 G U z u := by
    apply sum_le_sum
    intro u _
    unfold feeFlat fee24
    split_ifs <;> omega
  unfold weight24 extra24
  by_cases hi : (N G z).card = 11
  · have e := Flat.eleven G D hi
    rw [hi]
    omega
  by_cases mid : (N G z).card = 10
  · have h := Flat.three_flat G D hz mid
    rw [mid]
    by_cases sm : (N G z ∩ U).card ≤ 3 <;> omega
  have gap : 14 - (N G z).card = (13 - (N G z).card) + 1 := by omega
  rw [gap,Nat.add_mul,one_mul,Nat.mul_comm (13 - (N G z).card)] at cap
  have m := Nat.mul_le_mul_left (N G z ∩ U).card
    (show 4 ≤ 13 - (N G z).card by omega)
  by_cases sm : (N G z ∩ U).card ≤ 4 <;> omega

theorem column (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card ≤ 24)
    (hz : z ∉ U)
    (aux : (N G z).card = 12 → 12*(received G U z).card +
      24 * (N G z ∩ U).card ≤ 48 + extra24 G U z) :
    12 * (received G U z).card + 48 * (N G z ∩ U).card ≤ 48 + weight24 G U z := by
  have h := D.degree z
  by_cases a : (N G z).card = 13
  · exact full G D hn hm hz a
  by_cases b : (N G z).card = 12
  · have t := aux b
    unfold weight24
    rw [b]
    omega
  exact low G D hz hm (by omega)

end Retain
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.Retain.column
