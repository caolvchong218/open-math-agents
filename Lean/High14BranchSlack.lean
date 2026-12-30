import High14Upper74Defs
import High14BranchMany
import High14BranchPress

namespace E151Next.Frontier14.Slope
open E151Next.NearFlow (bareCore spill cross)
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.Outside.Counting E151Next.Outside.Global
open E151Next.Outside.Joint
open scoped Classical

variable {n d : ℕ} (G : SimpleGraph (Fin n)) {U S : Finset (Fin n)} {z : Fin n}

open E151Next.Outside.JointColumns
lemma small_live74 (D : Frontier14.Data G U) (hz : z ∉ U) (hd : (N G z).card = 12)
    (one : (active G U z).Nonempty) : (freeSet G z).card ≤ 2 := by
  obtain ⟨u,hu⟩ := one
  obtain ⟨m,h,ht,_,e⟩ := active_in G hu
  have fr := Labels.slot_free_local G hz (active_sub G)
    (fun _ h => active_clean G h) ht
    (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,(mem_sdiff.mp m).2⟩,e⟩)
  have sp := free_sperner G (d := 12) D.fail hd fr
  have hc : c G z u = 1 := by unfold c; rw [e,card_singleton]
  rw [hc] at sp
  simpa using sp

lemma free_rows74 (D : Frontier14.Data G U) (hd : (N G z).card = 12) :
    2*(sites G U z ∩ freeSet G z).card ≤ 6 + spill G U z := by
  let F := sites G U z ∩ freeSet G z
  have bound : (∑ u ∈ F, (4 - c G z u)) ≤ 6 :=
    (sum_le_sum_of_subset inter_subset_right).trans (free_loss G (d := 12) D.fail D.diam hd)
  have e : (∑ u ∈ F, (c G u z - 2)) ≤ spill G U z :=
    sum_le_sum_of_subset (inter_subset_left.trans sdiff_subset)
  have range := sum_le_sum (s := F) (f := fun _ => (2 : ℕ))
    (g := fun u => (4 - c G z u) + (c G u z - 2)) (fun u _ => by rw [cc G u z]; omega)
  rw [sum_const,smul_eq_mul,sum_add_distrib,Nat.mul_comm _ 2] at range
  exact range.trans (add_le_add bound e)





theorem slack74 (D : Frontier14.Data G U) (hz : z ∉ U) (hd : (N G z).card = 12) :
    10*(bareLabels G U z).card + (received G U z).card ≤
      24 + 2*(sites G U z ∩ freeSet G z).card + spill G U z +
        (∑ x ∈ bareLabels G U z, bareCore G U x) := by
  have rev := Outside.live_bound G (d := 13) D.fail (U := sites G U z)
    (fun h => hz (site_core G h)) (S := columns G U z) sdiff_subset (discardable G U z)
  have eq : sites G U z \ N G z = sites G U z := by
    ext x
    exact mem_sdiff.trans ⟨fun h => h.1,fun h => ⟨h,site_out G h⟩⟩
  rw [eq,hd] at rev
  have sc := columns_card G U z
  have cost := card_sdiff_add_card_inter (sites G U z) (freeSet G z)
  have h := NearFlow.active_pressure G (z := z) D.core
    (allowance := 2*(columns G U z).card + 2*(sites G U z ∩ freeSet G z).card) (by omega)

  have inc : received G U z ⊆ NearFlow.active G U z := by
    intro x hx
    obtain ⟨m,d,p⟩ := mem_filter.mp (mem_filter.mp hx).1
    exact mem_filter.mpr ⟨m,by omega,p⟩
  have := card_le_card inc
  omega

lemma rate_labels74 (U : Finset (Fin n)) (z : Fin n) :
    9*(∑ x ∈ bareLabels G U z, bareCore G U x) ≤
      6*(bareLabels G U z).card + ∑ x ∈ N G z ∩ U, tax74 (bareCore G U x) := by
  have f (h : ℕ) : 9*h ≤ 6+tax74 h := by unfold tax74; split <;> omega
  have r := sum_le_sum (s := bareLabels G U z) (fun x _ => f (bareCore G U x))
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm _ 6] at r
  exact r.trans (Nat.add_le_add_left (sum_le_sum_of_subset (filter_subset _ _)) _)

theorem near74_pre (D : Frontier14.Data G U) (hz : z ∉ U) (hd : (N G z).card = 12) :
    12*(received G U z).card + 6*(N G z ∩ U).card ≤ 36 + extra74 G U z ∧
    (3 ≤ (N G z ∩ U).card →
      12*(received G U z).card + 18*(N G z ∩ U).card ≤ 60 + extra74 G U z) ∧
    (4 ≤ (N G z ∩ U).card →
      12*(received G U z).card + 24*(N G z ∩ U).card ≤ 60 + extra74 G U z) := by
  have h := slack74 G D hz hd
  have lc : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card := labels_card G U z
  have le := rate_labels74 G U z
  have hi := active_one G D hd
  have rel := card_le_card (received_sub G U z)
  unfold extra74
  by_cases small : (N G z ∩ U).card ≤ 2
  · omega
  by_cases empty : (received G U z).card = 0
  · have f := free_rows74 G D hd
    by_cases e : (bareLabels G U z).card ≤ 3 <;> omega
  have fr := (show (sites G U z ∩ freeSet G z).card ≤ (freeSet G z).card
    from card_le_card inter_subset_right).trans
      (small_live74 G D hz hd (card_pos.mp (by omega)))
  by_cases e : (bareLabels G U z).card ≤ 2 <;> omega

end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.near74_pre
