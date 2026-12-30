import High14Upper74Free

namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

open E151Next.Outside.Joint E151Next.Outside.Global E151Next.Outside.JointColumns E151Next.Outside.Counting

variable {z : Fin n}

lemma free_columns74 (D : Frontier14.Data G U) (hz : z ∉ U) (hd : (N G z).card = 12)
    (e : spill G U z = 0) (free : 3 ≤ (sites G U z ∩ freeSet G z).card) :
    9 * (bareLabels G U z).card ≤
      18 + (∑ x ∈ bareLabels G U z, bareCore G U x) := by
  have cap (x : Fin n) (hx : x ∈ sites G U z \ N G z) : c G z x ≤ 2 := by
    have le : c G x z - 2 ≤ spill G U z := single_le_sum (f := fun u => c G u z - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mp (mem_sdiff.mp hx).1).1
    rw [cc G x z] at le
    omega
  have bound := FreeTriple.live_bound3 G D hd (free.trans (card_le_card inter_subset_right)) cap
    (fun h => hz (site_core G h)) (S := columns G U z) sdiff_subset (discardable G U z)
  have eq : sites G U z \ N G z = sites G U z := by
    ext x
    exact mem_sdiff.trans ⟨fun h => h.1,fun h => ⟨h,site_out G h⟩⟩
  rw [eq] at bound
  have sc := columns_card G U z
  have f := free_rows74 G D hd
  have cost := card_sdiff_add_card_inter (sites G U z) (freeSet G z)
  have h := NearFlow.active_pressure G (z := z) D.core
    (allowance := (columns G U z).card + 2*(sites G U z ∩ freeSet G z).card) (by omega)
  omega

lemma empty74 (D : Frontier14.Data G U) (hz : z ∉ U) (hd : (N G z).card = 12)
    (ht : (N G z ∩ U).card = 3) (_hs : (received G U z).card = 0) : 6 ≤ extra74 G U z := by
  by_contra! small
  unfold extra74 at small
  have p : cross G U z = 0 := by omega
  have e : spill G U z = 0 := by omega
  have lc : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card := labels_card G U z
  have pay (h : ℕ) : 3*h ≤ tax74 h := by
    unfold tax74
    split <;> omega
  have b := sum_le_sum (s := bareLabels G U z) (fun x _ => pay (bareCore G U x))
  rw [← mul_sum] at b
  have q := sum_le_sum_of_subset (f := fun x => tax74 (bareCore G U x))
    (show bareLabels G U z ⊆ N G z ∩ U from filter_subset _ _)
  have s := slack74 G D hz hd
  have f : 3 ≤ (sites G U z ∩ freeSet G z).card := by omega
  have stronger := free_columns74 G D hz hd e f
  omega

end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.empty74
