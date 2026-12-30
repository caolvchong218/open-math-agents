import High14Upper75Greedy
import High14LowerWalk

namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

open E151Next.Outside.Joint E151Next.Outside.Global

noncomputable def cost (U : Finset (Fin n)) (z : Fin n) :=
  96 * ((N G z ∩ U).card * (13 - (N G z).card)) +
  48 * spill G U z + 120 * cross G U z + 48 * (contacts G U z - cross G U z) +
  fees G U z + 12 * ∑ h ∈ N G z ∩ U, (4 * bareCore G U h - 5)

variable {z : Fin n}

lemma full_cost (D : Frontier14.Data G U) (hz : z ∉ U) (hd : (N G z).card = 13) :
    48 * (received G U z).card + 120 * (N G z ∩ U).card ≤
      120 + cost G U z := by
  have empty := active_empty G D hd
  have sub := card_le_card (received_sub G U z)
  unfold cost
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
      4*NearFlow.bareCore G U v ≤ 5 + (4*NearFlow.bareCore G U v - 5) := by omega
  have b := sum_le_sum pay
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at b
  have le := sum_le_sum_of_subset (f := fun x => 4*NearFlow.bareCore G U x - 5)
    (show bareLabels G U z ⊆ N G z ∩ U from filter_subset _ _)
  by_cases two : 2 ≤ (bareLabels G U z).card <;> omega


lemma two_cost (D : Frontier14.Data G U) (hd : (N G z).card = 11) :
    48 * (received G U z).card + 120 * (N G z ∩ U).card ≤
      120 + cost G U z := by
  have h := internal_two G D hd
  have p := received_le G D z
  have t : bareCore G U z ≤ (N G z ∩ U).card := card_le_card (filter_subset _ _)
  unfold cost
  rw [hd] at p ⊢
  by_cases ne : 0 < (N G z ∩ U).card <;> omega

lemma low_cost (D : Frontier14.Data G U) (hd : (N G z).card ≤ 9) :
    48 * (received G U z).card + 120 * (N G z ∩ U).card ≤
      120 + cost G U z := by
  have t : bareCore G U z ≤ (N G z ∩ U).card := card_le_card (filter_subset _ _)
  have p := (received_le G D z).trans (Nat.mul_le_mul_right (14 - (N G z).card) t)
  have gap : 14 - (N G z).card = (13 - (N G z).card) + 1 := by omega
  rw [gap,Nat.mul_add,mul_one] at p
  have m := Nat.mul_le_mul_left (N G z ∩ U).card
    (show 4 ≤ 13 - (N G z).card by omega)
  unfold cost
  omega

end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.full_cost
#print axioms E151Next.Frontier14.Slope.two_cost
#print axioms E151Next.Frontier14.Slope.low_cost
