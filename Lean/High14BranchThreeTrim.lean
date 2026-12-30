import High14BranchSpecial
import High14Upper74Trim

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
namespace TwoHub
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


lemma clash (D : Data G U) (W : NearFlow.Witness22 G U)
    (hn : n = 74) (hm : U.card ≤ 24) (hz : z ∉ U)
    (hd : (N G z).card = 12) (ht : (N G z ∩ U).card = 3) (p : cross G U z = 0)
    (fr : (freed G U z).card = 2) (bill : rough26 G U z + spill G U z ≤ 4)
    (e : spill G U z ≤ 1)
    (rel : ∀ x ∈ freed G U z, 2 ≤ (touched G U z x).card) : False := by
  obtain ⟨a,af⟩ := card_pos.mp (show 0 < (freed G U z).card by omega)
  obtain ⟨b,bf,ab⟩ := distinct_two G fr af
  have run {v w : Fin n} (vf : v ∈ freed G U z) (wf : w ∈ freed G U z) (vw : v ≠ w)
      (cheap : c G z v ≤ 2) : False := by
    obtain ⟨x,xL,cx,vx,nwx⟩ := special G D W hn hm hz hd ht p fr vf wf vw bill (rel v vf) cheap e
    have low : c G z w ≤ 2 := by
      by_contra! many
      have xw := unique_spill G e (mem_sdiff.mp xL).1 (mem_inter.mp wf).1 cx many
      exact (mem_sdiff.mp xL).2 (xw.symm ▸ (mem_inter.mp wf).2)
    obtain ⟨y,yL,cy,wy,nvy⟩ := special G D W hn hm hz hd ht p fr wf vf vw.symm bill (rel w wf) low e
    have xy := unique_spill G e (mem_sdiff.mp xL).1 (mem_sdiff.mp yL).1 cx cy
    exact nvy (xy ▸ vx)
  by_cases ca : c G z a ≤ 2
  · exact run af bf ab ca
  apply run bf af ab.symm
  by_contra! cb
  exact ab (unique_spill G e (mem_inter.mp af).1 (mem_inter.mp bf).1 (by omega) cb)

theorem vacant (D : Data G U) (W : NearFlow.Witness22 G U) (hn : n = 74) (hm : U.card ≤ 24)
    (hz : z ∉ U) (hd : (N G z).card = 12) (ht : (N G z ∩ U).card = 3)
    (p : cross G U z = 0) (e : spill G U z ≤ 1) : 5 ≤ spill G U z + rough26 G U z := by
  by_contra! bad
  have lc : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card := labels_card G U z
  have f : (freed G U z).card ≤ 2 := by
    by_contra! big
    have := remove_high G D hz hd big
    omega
  have cnt := Corners24.scarce G D hz ht p
  have fr : (freed G U z).card = 2 := by omega
  apply clash G D W hn hm hz hd ht p fr (by omega) e
  intro x xf
  by_contra no
  have pos : 0 < ((freed G U z).filter (fun x => ¬ relay G U z x)).card :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨xf,no⟩⟩
  omega

end TwoHub

lemma levyTrim (D : Data G U) (hn : n = 74) (hm : U.card ≤ 24) (z : Fin n) :
    12 * (∑ x ∈ bareLabels G U z, bareCore G U x) ≤
      12*(bareLabels G U z).card + ∑ h ∈ N G z ∩ U, taxTrim (bareCore G U h) := by
  have row (x : Fin n) (hx : x ∈ bareLabels G U z) :
      12 * bareCore G U x ≤ 12 + taxTrim (bareCore G U x) := by
    have := betaCap25 G D hn (by omega) (mem_inter.mp (mem_filter.mp hx).1).2
    unfold taxTrim
    split <;> omega
  have tot := sum_le_sum (s := bareLabels G U z) row
  rw [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm _ 12] at tot
  exact tot.trans (Nat.add_le_add_left (sum_le_sum_of_subset (filter_subset _ _)) _)

theorem threeTrim (D : Data G U) (W : NearFlow.Witness22 G U) (hn : n = 74) (hm : U.card ≤ 24)
    (hz : z ∉ U) (hd : (N G z).card = 12) (gt : 3 ≤ (N G z ∩ U).card) :
    12*(received G U z).card + 36*(N G z ∩ U).card ≤ 84 + extraTrim G U z := by
  have cap := active_one G D hd
  have sub := card_le_card (received_sub G U z)
  have pay := levyTrim G D hn hm z
  have lc : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card := labels_card G U z
  have wide := Width.width_bound G hz
  have eight := sum_le_sum (s := bareLabels G U z) (f := fun _ => (8 : ℕ))
    (g := fun u => (links G U u).card)
    (fun x hx => D.core.eight x (mem_inter.mp (mem_filter.mp hx).1).2)
  rw [sum_const,smul_eq_mul] at eight
  have pre := free_rows74 G D hd
  unfold extraTrim
  by_contra! bad
  by_cases zero : (received G U z).card = 0
  · have three : (N G z ∩ U).card = 3 := by omega
    have p : cross G U z = 0 := by omega
    have v := TwoHub.vacant G D W hn hm hz hd three p (by omega)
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
#print axioms E151Next.Frontier14.Slope.threeTrim
