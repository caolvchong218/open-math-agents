import High14Upper74Ten
import High14Upper74Defs25
import High14BranchDegree
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Global E151Next.Outside.Joint E151Next.Outside.JointColumns
open E151Next.Outside.Counting Slope26
variable {z : Fin n}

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

theorem vacant25 (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card ≤ 25)
    (hz : z ∉ U) (hd : (N G z).card = 12) (ht : (N G z ∩ U).card = 3) :
    14 ≤ extra25 G U z := by
  by_contra! cheap
  unfold extra25 at cheap
  have p : cross G U z = 0 := by omega
  have lc : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card := labels_card G U z
  have b : 9*rough26 G U z ≤ 6*(bareLabels G U z).card +
      ∑ h ∈ N G z ∩ U, tax74 (bareCore G U h) := rate_labels74 G U z
  have low : 3*rough26 G U z ≤ ∑ h ∈ N G z ∩ U, tax74 (bareCore G U h) := by
    have a := sum_le_sum (s := bareLabels G U z)
      (f := fun h => 3*bareCore G U h) (g := fun h => tax74 (bareCore G U h))
      (by intro h _; unfold tax74; split <;> omega)
    rw [← mul_sum] at a
    exact a.trans (sum_le_sum_of_subset (filter_subset _ _))
  have f : (freed G U z).card ≤ 2 := by
    by_contra! big
    have := remove_high G D hz hd big
    omega
  have e : spill G U z = 0 := by
    have sl := slack74 G D hz hd
    unfold freed at f
    unfold rough26 at low
    omega
  have cnt := count26 G D hz hd ht e p
  have fr : (freed G U z).card = 2 := by omega
  have part : ((freed G U z).filter (relay G U z)).card +
      ((freed G U z).filter (fun x => ¬ relay G U z x)).card = (freed G U z).card :=
    card_filter_add_card_filter_not (relay G U z)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((freed G U z).filter (relay G U z)).card by omega)
  obtain ⟨xf,r⟩ := mem_filter.mp hx
  have deg := degree26 G D hz hd ht e p fr xf
  change 2 ≤ (touched G U z x).card at r
  have cap := ten G D hn hm (site_core G (mem_inter.mp xf).1)
  omega

end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.vacant25
