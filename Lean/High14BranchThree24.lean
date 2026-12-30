import High14BranchScarce
import High14Upper74Rate24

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

open Slope26
namespace Corners24
variable {a b : Fin n}

lemma need (D : Frontier14.Data G U) (hz : z ∉ U) (hd : (N G z).card = 12)
    (ht : (N G z ∩ U).card = 3) (p : cross G U z = 0)
    (fr : (freed G U z).card = 2) (af : a ∈ freed G U z) :
    11 ≤ (supporters G U z a).card + rough26 G U z + spill G U z := by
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

lemma degree (D : Frontier14.Data G U) (hz : z ∉ U) (hd : (N G z).card = 12)
    (ht : (N G z ∩ U).card = 3) (p : cross G U z = 0)
    (fr : (freed G U z).card = 2) (af : a ∈ freed G U z) :
    12 + (touched G U z a).card ≤ (N G a ∩ U).card + rough26 G U z + spill G U z := by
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
  have := need G D hz hd ht p fr af
  omega

private lemma remove_high (D : Frontier14.Data G U) (hz : z ∉ U) (hd : (N G z).card = 12)
    (fr : 3 ≤ (sites G U z ∩ freeSet G z).card) :
    9 * (bareLabels G U z).card ≤ 18 + 4*spill G U z + rough26 G U z := by
  let A := sites G U z
  let T := A.filter (fun x => c G z x ≤ 2)
  have ta : T ⊆ A := filter_subset _ _
  have missing : (A \ T).card ≤ spill G U z := by
    have inc : A \ T ⊆ U \ N G z := sdiff_subset.trans sdiff_subset
    have step (x : Fin n) (hx : x ∈ A \ T) : 1 ≤ c G x z - 2 := by
      have ne : ¬ c G z x ≤ 2 := fun e =>
        (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,e⟩)
      rw [cc G x z]
      omega
    have tot := sum_le_sum step
    rw [sum_const,smul_eq_mul,mul_one] at tot
    exact tot.trans (sum_le_sum_of_subset inc)
  have bound := FreeTriple.live_bound3 G D hd (fr.trans (card_le_card inter_subset_right))
    (T := T) (fun _ hx => (mem_filter.mp (mem_sdiff.mp hx).1).2)
    (fun h => hz (site_core G (ta h))) (S := columns G U z) sdiff_subset
    (fun w hw no => ⟨(discardable G U z w hw no).1,fun x hx =>
      (discardable G U z w hw no).2 x (ta hx)⟩)
  have eq : T \ N G z = T := by
    ext x
    exact mem_sdiff.trans ⟨fun h => h.1,fun h => ⟨h,site_out G (ta h)⟩⟩
  rw [eq] at bound
  have cols := sum_le_sum (s := columns G U z)
    (f := fun w => (N G w ∩ T).card) (g := fun w => (N G w ∩ A).card)
    (fun _ _ => card_le_card (inter_subset_inter (Subset.refl _) ta))
  have sc := columns_card G U z
  have f := free_rows74 G D hd
  have cost := card_sdiff_add_card_inter T (freeSet G z)
  have fe : (T ∩ freeSet G z).card ≤ (A ∩ freeSet G z).card :=
    card_le_card (inter_subset_inter ta (Subset.refl _))
  have sz := card_sdiff_of_subset ta
  have h := NearFlow.active_pressure G (z := z) D.core
    (allowance := (columns G U z).card + 6 + 3*spill G U z)
    (by change 2*A.card ≤ (∑ w ∈ columns G U z, (N G w ∩ A).card) + _
        change 2*(A ∩ freeSet G z).card ≤ _ at f
        omega)
  unfold rough26
  omega

theorem vacant (D : Data G U) (hn : n = 74) (hm : U.card ≤ 24)
    (hz : z ∉ U) (hd : (N G z).card = 12) (ht : (N G z ∩ U).card = 3)
    (p : cross G U z = 0) : 4 ≤ 2 * spill G U z + rough26 G U z := by
  by_contra! bad
  have lc : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card := labels_card G U z
  have f : (freed G U z).card ≤ 2 := by
    by_contra! big
    have := remove_high G D hz hd big
    omega
  have cnt := scarce G D hz ht p
  have fr : (freed G U z).card = 2 := by omega
  have part : ((freed G U z).filter (relay G U z)).card +
      ((freed G U z).filter (fun x => ¬ relay G U z x)).card = (freed G U z).card :=
    card_filter_add_card_filter_not (relay G U z)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((freed G U z).filter (relay G U z)).card by omega)
  obtain ⟨xf,r⟩ := mem_filter.mp hx
  have deg := degree G D hz hd ht p fr xf
  change 2 ≤ (touched G U z x).card at r
  have cap := ten G D hn (by omega) (site_core G (mem_inter.mp xf).1)
  omega

end Corners24

lemma levy24 (D : Data G U) (hn : n = 74) (hm : U.card ≤ 24) (z : Fin n) :
    6 * (∑ x ∈ bareLabels G U z, bareCore G U x) ≤
      ∑ h ∈ N G z ∩ U, tax24 (bareCore G U h) := by
  have row (x : Fin n) (hx : x ∈ bareLabels G U z) :
      6 * bareCore G U x ≤ tax24 (bareCore G U x) := by
    have := betaCap25 G D hn (by omega) (mem_inter.mp (mem_filter.mp hx).1).2
    unfold tax24
    split_ifs <;> omega
  rw [mul_sum]
  exact (sum_le_sum (s := bareLabels G U z) row).trans (sum_le_sum_of_subset (filter_subset _ _))

theorem three24 (D : Data G U) (W : NearFlow.Witness22 G U) (hn : n = 74) (hm : U.card ≤ 24)
    (hz : z ∉ U) (hd : (N G z).card = 12) (gt : 3 ≤ (N G z ∩ U).card) :
    12*(received G U z).card + 24*(N G z ∩ U).card ≤ 48 + extra24 G U z := by
  have cap := active_one G D hd
  have sub := card_le_card (received_sub G U z)
  have pay := levy24 G D hn hm z
  have lc : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card := labels_card G U z
  have slack := slack74 G D hz hd
  have pre := free_rows74 G D hd
  unfold extra24
  by_contra! bad
  by_cases zero : (received G U z).card = 0
  · have three : (N G z ∩ U).card = 3 := by omega
    have p : cross G U z = 0 := by omega
    have v := Corners24.vacant G D hn hm hz hd three p
    unfold rough26 at v
    omega
  obtain ⟨a,ar⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
  have aa := received_sub G U z ar
  have fr : (sites G U z ∩ freeSet G z).card ≤ 2 :=
    (card_le_card inter_subset_right).trans (small_live74 G D hz hd ⟨a,aa⟩)
  have ht : (N G z ∩ U).card = 3 := by omega
  have p : cross G U z = 0 := by omega
  have boost := tight74 G D W hz hd ht p aa
  have low := betaCap25 G D hn (by omega) (active_sub G aa)
  omega

end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.three24
