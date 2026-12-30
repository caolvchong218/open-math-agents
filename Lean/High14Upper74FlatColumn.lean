import High14Upper74FlatLow
import High14Upper74Column26
import High14Upper74Vacant
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Labels E151Next.Outside.Global E151Next.Outside.Joint
variable {z : Fin n}

lemma flat_floor (U : Finset (Fin n)) (z : Fin n) :
    (N G z ∩ U).card ≤ ∑ h ∈ N G z ∩ U, taxFlat (bareCore G U h) := by
  have le := sum_le_sum (s := N G z ∩ U) (f := fun _ => (1 : ℕ))
    (g := fun h => taxFlat (bareCore G U h)) (by intro h _; unfold taxFlat; split <;> omega)
  simpa using le

theorem vacant25b (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card ≤ 25)
    (hz : z ∉ U) (hd : (N G z).card = 12) (ht : (N G z ∩ U).card = 3)
    (hs : (received G U z).card = 0) : 14 ≤ extraFlat G U z := by
  by_contra! cheap
  have floor := flat_floor G U z
  unfold extraFlat at cheap
  have bound := sum_le_sum (s := N G z ∩ U)
    (f := fun h => tax74 (bareCore G U h)) (g := fun _ => 3) (by
      intro h hh
      have one := single_le_sum (f := fun h => taxFlat (bareCore G U h))
        (fun _ _ => Nat.zero_le _) hh
      have minor : taxFlat (bareCore G U h) ≤ 13 := by omega
      have small : bareCore G U h ≤ 1 := by unfold taxFlat at minor; split at minor <;> omega
      unfold tax74
      split <;> omega)
  rw [sum_const,smul_eq_mul] at bound
  have hi := vacant25 G D hn hm hz hd ht
  unfold extra25 at hi
  rw [card_eq_zero.mp hs,sum_empty] at hi
  omega

namespace Flat

lemma full (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card ≤ 25) (hz : z ∉ U) (hd : (N G z).card = 13) :
    12 * (received G U z).card + 48 * (N G z ∩ U).card ≤ 58 + weightFlat G U z := by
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
      12*bareCore G U v ≤ 11 + taxFlat (bareCore G U v) := by
    have vu := (mem_inter.mp (mem_filter.mp hv).1).2
    have high := ten G D hn hm vu
    have k := D.core.eight v vu
    have b := bare_gap G U v
    have e := gap_card G U v
    unfold taxFlat
    split <;> omega
  have b := sum_le_sum pay
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at b
  have le := sum_le_sum_of_subset (f := fun x => taxFlat (bareCore G U x))
    (show bareLabels G U z ⊆ N G z ∩ U from filter_subset _ _)
  unfold weightFlat extraFlat
  by_cases two : 2 ≤ (bareLabels G U z).card <;> omega


lemma low (D : Frontier14.Data G U) (hz : z ∉ U) (hm : U.card ≤ 25)
    (hd : (N G z).card ≤ 11) :
    12 * (received G U z).card + 48 * (N G z ∩ U).card ≤ 58 + weightFlat G U z := by
  have cap := (card_le_card (received_sub G U z)).trans (active_cap G D z)
  have w := Slope26.walk G D hz (by omega)
  have floor := flat_floor G U z
  unfold weightFlat extraFlat
  by_cases hi : (N G z).card = 11
  · have e := eleven G D hi
    rw [hi]
    omega
  by_cases mid : (N G z).card = 10
  · have h := three_flat G D hz mid
    rw [mid]
    by_cases sm : (N G z ∩ U).card ≤ 4 <;> omega
  have gap : 14 - (N G z).card = (13 - (N G z).card) + 1 := by omega
  rw [gap,Nat.add_mul,one_mul,Nat.mul_comm (13 - (N G z).card)] at cap
  have m := Nat.mul_le_mul_left (N G z ∩ U).card
    (show 4 ≤ 13 - (N G z).card by omega)
  by_cases sm : (N G z ∩ U).card ≤ 4 <;> omega

theorem column (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card ≤ 25)
    (hz : z ∉ U)
    (aux : (N G z).card = 12 → 12*(received G U z).card +
      24 * (N G z ∩ U).card ≤ 58 + extraFlat G U z) :
    12 * (received G U z).card + 48 * (N G z ∩ U).card ≤ 58 + weightFlat G U z := by
  have h := D.degree z
  by_cases a : (N G z).card = 13
  · exact full G D hn hm hz a
  by_cases b : (N G z).card = 12
  · have t := aux b
    unfold weightFlat
    rw [b]
    omega
  exact low G D hz hm (by omega)

end Flat
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.vacant25b
#print axioms E151Next.Frontier14.Slope.Flat.column
