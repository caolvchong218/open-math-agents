import High14Upper74Peel
import High14Upper74Interval
import High14BranchTight
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Labels E151Next.Outside.Global E151Next.Outside.Joint
open E151Next.Outside.JointColumns
namespace Slope26
variable {z : Fin n}

lemma full (D : Frontier14.Data G U) (hz : z ∉ U) (hd : (N G z).card = 13) :
    51 * (received G U z).card + 192 * (N G z ∩ U).card ≤ 246 + 4 * weight74 G U z + 24 * cross G U z := by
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
  have pay (v : Fin n) (_ : v ∈ bareLabels G U z) :
      12*bareCore G U v ≤ 12 + tax74 (bareCore G U v) := by
    unfold tax74
    split <;> omega
  have b := sum_le_sum pay
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at b
  have le := sum_le_sum_of_subset (f := fun x => tax74 (bareCore G U x))
    (show bareLabels G U z ⊆ N G z ∩ U from filter_subset _ _)
  unfold weight74 extra74
  by_cases two : 2 ≤ (bareLabels G U z).card <;> omega


lemma walk (D : Frontier14.Data G U) (hz : z ∉ U) (hm : U.card ≤ 26) :
    10 * (N G z ∩ U).card + (received G U z).card ≤ spill G U z + contacts G U z + 52 := by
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



lemma near (D : Frontier14.Data G U) (W : NearFlow.Witness22 G U)
    (hz : z ∉ U) (hd : (N G z).card = 12)
    (zero : (N G z ∩ U).card = 3 → (received G U z).card = 0 → 11 ≤ extra74 G U z) :
    51 * (received G U z).card + 192 * (N G z ∩ U).card ≤
      246 + 4*weight74 G U z + 24 * cross G U z := by
  have lim := (card_le_card (received_sub G U z)).trans (active_one G D hd)
  unfold weight74
  rw [hd]
  by_cases small : (N G z ∩ U).card ≤ 2
  · have p := pair74 G D hz hd
    omega
  by_cases three : (N G z ∩ U).card = 3
  · have t := triple74_strong G D W hz hd three
    have s := zero three
    omega
  have h := slack74 G D hz hd
  have lc : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card := labels_card G U z
  have le := rate_labels74 G U z
  unfold extra74
  by_cases empty : (received G U z).card = 0
  · have f := free_rows74 G D hd
    by_cases w : (bareLabels G U z).card ≤ 3 <;> omega
  have fr := (show (sites G U z ∩ freeSet G z).card ≤ (freeSet G z).card
    from card_le_card inter_subset_right).trans
      (small_live74 G D hz hd (card_pos.mp ((Nat.pos_of_ne_zero empty).trans_le
        (card_le_card (received_sub G U z)))))
  by_cases w : (bareLabels G U z).card ≤ 2 <;> omega

lemma low (D : Frontier14.Data G U) (hz : z ∉ U) (hm : U.card ≤ 26)
    (hd : (N G z).card ≤ 11) :
    51 * (received G U z).card + 192 * (N G z ∩ U).card ≤
      246 + 4*weight74 G U z + 24 * cross G U z := by
  have cap := (card_le_card (received_sub G U z)).trans (active_cap G D z)
  have w := walk G D hz hm
  unfold weight74 extra74
  by_cases eleven : (N G z).card = 11
  · have e := BarePaths.eleven G D eleven
    rw [eleven] at cap ⊢
    by_cases sm : (N G z ∩ U).card ≤ 4 <;> omega
  by_cases ten : (N G z).card = 10
  · have h := three74 G D hz ten
    rw [ten] at cap ⊢
    by_cases sm : (N G z ∩ U).card ≤ 3
    · omega
    by_cases four : (N G z ∩ U).card = 4
    · by_cases t : (received G U z).card ≤ 12 <;> omega
    omega
  have gap : 14 - (N G z).card = (13 - (N G z).card) + 1 := by omega
  rw [gap,Nat.add_mul,one_mul,Nat.mul_comm (13 - (N G z).card)] at cap
  have m := Nat.mul_le_mul_left (N G z ∩ U).card
    (show 4 ≤ 13 - (N G z).card by omega)
  by_cases sm : (N G z ∩ U).card ≤ 4 <;> omega

theorem column (D : Frontier14.Data G U) (W : NearFlow.Witness22 G U)
    (hz : z ∉ U) (hm : U.card ≤ 26)
    (zero : (N G z).card = 12 → (N G z ∩ U).card = 3 →
      (received G U z).card = 0 → 11 ≤ extra74 G U z) :
    51 * (received G U z).card + 192 * (N G z ∩ U).card ≤
      246 + 4*weight74 G U z + 24 * cross G U z := by
  have h := D.degree z
  by_cases a : (N G z).card = 13
  · exact full G D hz a
  by_cases b : (N G z).card = 12
  · exact near G D W hz b (zero b)
  exact low G D hz hm (by omega)

end Slope26
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.Slope26.column
