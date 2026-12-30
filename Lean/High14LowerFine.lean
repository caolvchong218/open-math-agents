import High14LowerMatch
namespace E151Next.Frontier14.Slope.Patch
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside E151Next.Outside.Joint
open E151Next.Outside.Counting E151Next.Outside.Labels
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

noncomputable def veil (U : Finset (Fin n)) (u : Fin n) :=
  Clear.shadow G U u * (14 - (N G u).card)

lemma shadow_fine (D : Frontier14.Data G U) :
    (∑ z ∈ Uᶜ, singlesAt G U U z) ≤
      (∑ z ∈ Uᶜ, (active G U z).card) + ∑ u ∈ U, veil G U u := by
  let T (u : Fin n) := (Uᶜ).filter (fun z => u ∈ active G U z)
  have inc (u : Fin n) (hu : u ∈ U) :
      (∑ h ∈ N G u ∩ U, (slot G Uᶜ u h).card) ≤ (T u).card + veil G U u := by
    let L := if 11 ≤ (N G u).card then links G U u else ∅
    have sub : L ⊆ N G u ∩ U := by
      unfold L
      split
      · exact fun _ hx => mem_inter.mpr ⟨links_sub G U u hx,links_core G U u hx⟩
      exact empty_subset _
    have eq : ((N G u ∩ U) \ L).card = Clear.shadow G U u := by
      unfold L Clear.shadow
      split <;> simp [gap]
    have cap := sum_le_sum (s := (N G u ∩ U) \ L)
      (f := fun h => (slot G Uᶜ u h).card) (g := fun _ => 14 - (N G u).card)
      (fun _ h => slot_cap14 G D.fail (mem_inter.mp (mem_sdiff.mp h).1).1)
    rw [sum_const,smul_eq_mul,eq] at cap
    have dis : (L : Set (Fin n)).PairwiseDisjoint (slot G Uᶜ u) :=
      fun _ _ _ _ ne => slots_apart G _ _ ne
    have range : L.biUnion (slot G Uᶜ u) ⊆ T u := by
      intro z zm
      obtain ⟨h,hl,zs⟩ := mem_biUnion.mp zm
      obtain ⟨zo,e⟩ := mem_filter.mp zs
      have hi : 11 ≤ (N G u).card := by
        by_contra miss
        simp [L,miss] at hl
      have hl' : h ∈ links G U u := by simpa [L,hi] using hl
      refine mem_filter.mpr ⟨(mem_sdiff.mp zo).1,mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨hu,?_⟩,hi,h,hl',?_⟩⟩
      · intro zn
        exact (mem_sdiff.mp zo).2 ((memN G).mpr ((memN G).mp zn).symm)
      rw [shared_eq G z u]
      exact e
    have hi := card_le_card range
    rw [card_biUnion dis] at hi
    have full := sum_sdiff (f := fun h => (slot G Uᶜ u h).card) sub
    unfold veil
    omega
  have total := sum_le_sum inc
  rw [sum_add_distrib] at total
  have flip : (∑ u ∈ U, (T u).card) = ∑ z ∈ Uᶜ, (active G U z).card := by
    have eq (z : Fin n) : U.filter (fun u => u ∈ active G U z) = active G U z := by
      ext u
      exact mem_filter.trans ⟨fun m => m.2,fun h => ⟨active_sub G h,h⟩⟩
    unfold T
    simp only [card_filter]
    rw [sum_comm]
    simp only [← card_filter,eq]
  rw [flip] at total
  unfold singlesAt slot
  rw [slot_swap]
  exact total

private lemma old_payment (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card ≤ 22)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) {u : Fin n} (hu : u ∈ U) (b0 : bareCore G U u = 0) :
    2 * gross G U u + 2 * (received G U u).card + 5 * cross G Uᶜ u + bonus G U u +
      5 * Clear.shadow G U u ≤
      68 + 4 * ((N G u ∩ U).card * (13 - (N G u).card)) + 2 * (sends G U u).card + revenue G U u := by
  have rin := Slope.received_le G D u
  rw [b0,zero_mul] at rin
  rw [Nat.eq_zero_of_le_zero rin]
  have rev := Clear.six_revenue G D hn hm hu
  unfold Clear.shadow
  by_cases hi : 12 ≤ (N G u).card
  · have h := high_budget75 G D hu hi
    rw [if_pos (by omega : 11 ≤ (N G u).card)]
    omega
  have b : bonus G U u = 0 := by unfold bonus; rw [if_neg hi]
  have h := low_budget G D point hu
  have k := inner_eight G D.core hu
  have l := D.core.eight u hu
  have g := gap_card G U u
  have sub := card_le_card (show N G u ∩ U ⊆ N G u from inter_subset_left)
  have dlow : 8 ≤ (N G u).card := k.trans sub
  have dup : (N G u).card ≤ 11 := by omega
  interval_cases (N G u).card <;> norm_num at * <;> omega


lemma fine_payment (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 21)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) {u : Fin n} (hu : u ∈ U) :
    2 * gross G U u + 2 * (received G U u).card + 5 * cross G Uᶜ u + bonus G U u +
      veil G U u + invoice G U u ≤
      68 + 4 * ((N G u ∩ U).card * (13 - (N G u).card)) + 2 * (sends G U u).card +
      revenue G U u + 6 * short14 G U u + 2 * bareCore G U u := by
  by_cases z : bareCore G U u = 0
  · have h := old_payment G D hn (by omega) point hu z
    have : invoice G U u = 0 := by simp [invoice,z]
    have p := (nine_profile G D hn hm.le hu).2.1
    have le : veil G U u ≤ 5*Clear.shadow G U u := by
      rw [Nat.mul_comm 5]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  have b1 : bareCore G U u = 1 := by
    have := match_cap G D hn hm.le hu
    omega
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < bareCore G U u by omega)
  obtain ⟨vm,br⟩ := mem_filter.mp hv
  have vu := (mem_inter.mp vm).2
  obtain ⟨ku,lu,pu⟩ := partner_inner G D hn hm.le hu vu br
  obtain ⟨hi,side⟩ := partner_cost G D hn hm hu vu br
  have pv := (partner_inner G D hn hm.le vu hu (bare_reverse G br)).2.2
  have deposit : 1 ≤ ∑ x ∈ N G u ∩ U, short14 G U x :=
    pv.trans (single_le_sum (f := short14 G U) (fun _ _ => Nat.zero_le _) vm)
  have rin := Slope.received_le G D u
  have rev := Clear.six_revenue G D hn (by omega) hu
  have h := high_budget75 G D hu hi
  have g := gap_card G U u
  have st := starts_le G D u
  have d := D.degree u
  rw [lu] at st
  rw [b1] at rin
  unfold veil Clear.shadow invoice
  rw [if_pos (by omega : 11 ≤ (N G u).card),ku,b1]
  simp only [mul_one]
  have ge : gap G U u = 1 := by omega
  rw [ge]
  by_cases full : (N G u).card = 13
  · have a := card_le_card (received_sub G U u)
    have f := active_empty (U := U) G D full
    rw [if_pos full] at side
    omega
  rw [if_neg full] at side
  omega

theorem fine_cash (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 21)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) :
    2 * (∑ z ∈ Uᶜ, (2*((13 - (N G z).card)*(N G z ∩ U).card) +
      spill G U z + contacts G U z)) + 7 * (∑ z ∈ Uᶜ, cross G U z) +
      (∑ u ∈ U, veil G U u) +
      (∑ z ∈ Uᶜ, (2*duty G U z + sideCost G U z * rough G U z)) ≤
      20 * U.card + 2 * (∑ z ∈ Uᶜ, (received G U z).card) +
      6 * (∑ u ∈ U, short14 G U u) + 2 * (∑ u ∈ U, bareCore G U u) := by
  have hi := sum_le_sum (s := U) fun _ hu => fine_payment G D hn hm point hu
  unfold gross at hi
  have inv := flip_invoice G U
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at hi inv ⊢
  have sf := sf_flip14 G U
  have rev := bonus_sum G U
  have cross := cross_flip14 G U
  have spill := spill_eq G U
  have inc := income_balance75 G U
  have eq : (∑ z ∈ Uᶜ, (13 - (N G z).card)*(N G z ∩ U).card) =
      ∑ z ∈ Uᶜ, (N G z ∩ U).card*(13 - (N G z).card) :=
    sum_congr rfl (fun z _ => Nat.mul_comm _ _)
  omega





end E151Next.Frontier14.Slope.Patch
#print axioms E151Next.Frontier14.Slope.Patch.shadow_fine
#print axioms E151Next.Frontier14.Slope.Patch.fine_cash
