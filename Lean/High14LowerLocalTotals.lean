import High14LowerToll
namespace E151Next.Frontier14.Slope.Patch.Narrow
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside E151Next.Outside.Joint
open E151Next.Outside.Counting E151Next.Outside.Labels
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


lemma product_bound (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 21) :
    (∑ x ∈ U, bareCore G U x) * (∑ x ∈ U, bareCore G U x) ≤
      3 * (∑ x ∈ U, bareCore G U x) + 2 * (∑ x ∈ U, bareCore G U x * rough G U x) := by
  let T (x : Fin n) := (N G x ∩ U).filter (Bare G x)
  let B := ∑ x ∈ U, bareCore G U x
  have eq (x : Fin n) : (T x).card = bareCore G U x := rfl
  have both (x : Fin n) (hx : x ∈ U) :
      bareCore G U x * B ≤ 3 * bareCore G U x + bareCore G U x * rough G U x +
        ∑ y ∈ T x, rough G U y := by
    have total := sum_le_sum (s := T x) (f := fun _ => B)
      (g := fun y => 3 + rough G U x + rough G U y) fun _ m =>
      deposit_pair G D hn hm hx (mem_inter.mp (mem_filter.mp m).1).2 (mem_filter.mp m).2
    rw [sum_const,smul_eq_mul,sum_add_distrib,sum_const,smul_eq_mul,eq,
      Nat.mul_add,Nat.mul_comm _ 3] at total
    exact total
  have flip : (∑ x ∈ U, ∑ y ∈ T x, rough G U y) =
      ∑ x ∈ U, bareCore G U x * rough G U x := by
    unfold T
    simp only [sum_filter]
    rw [reverse_edges G U U (fun x y => if Bare G x y then rough G U y else 0)]
    apply sum_congr rfl
    intro x _
    have sy (y : Fin n) : Bare G y x ↔ Bare G x y :=
      ⟨fun b => bare_reverse G b,fun b => bare_reverse G b⟩
    simp only [sy,← sum_filter,sum_const,smul_eq_mul,bareCore]
  have total := sum_le_sum both
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← mul_sum,flip] at total
  change B * B ≤ 3 * B + _ + _ at total
  change B * B ≤ 3 * B + _
  omega

private lemma pointwise (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 21)
    (u : Fin n) (hu : u ∈ U) :
    40 * veil G U u + 12 * (starts G U u).card +
      2 * ((starts G U u).card * bareCore G U u) +
      21 * (∑ z ∈ N G u ∩ Uᶜ, sideCost G U z * bareCore G U u) +
      520 * bareCore G U u + 21 * (bareCore G U u * rough G U u) ≤
    96 + 624 * short14 G U u + 30 * ((N G u ∩ Uᶜ).card * bareCore G U u) := by
  have bound := starts_le G D u
  have dl := D.degree u
  have profile := nine_profile G D hn hm.le hu
  have k := inner_eight G D.core hu
  have ls := D.core.eight u hu
  have gap := gap_card G U u
  have split := split_degree G U u
  by_cases b : bareCore G U u = 0
  · simp only [b,mul_zero,sum_const_zero,zero_mul,add_zero]
    unfold veil Clear.shadow short14
    by_cases low : (N G u).card < 11
    · rw [if_neg (by omega)]
      have z := starts_empty G (U := U) u low
      have de : (N G u).card = 10 := by omega
      rw [de]; omega
    rw [if_pos (by omega)]
    have lo : 11 ≤ (N G u).card := by omega
    interval_cases (N G u).card <;> norm_num at bound ⊢ <;> omega
  have cap := match_cap G D hn hm.le hu
  obtain ⟨v,vm⟩ := card_pos.mp (show 0 < bareCore G U u by omega)
  obtain ⟨vx,br⟩ := mem_filter.mp vm
  have vu := (mem_inter.mp vx).2
  obtain ⟨ki,li,pu⟩ := partner_inner G D hn hm.le hu vu br
  obtain ⟨hi,side⟩ := partner_cost G D hn hm hu vu br
  have rebate : rough G U u ≤ ∑ x ∈ N G u ∩ U, short14 G U x := by
    apply sum_le_sum
    intro x xm
    have xu := (mem_inter.mp xm).2
    by_cases x0 : bareCore G U x = 0
    · omega
    obtain ⟨y,ym⟩ := card_pos.mp (show 0 < bareCore G U x by omega)
    have cap := match_cap G D hn hm.le xu
    have small := (partner_inner G D hn hm.le xu (mem_inter.mp (mem_filter.mp ym).1).2
      (mem_filter.mp ym).2).2.2
    omega
  unfold veil Clear.shadow short14
  rw [if_pos (by omega),show NearFlow.gap G U u = 1 by omega]
  simp only [show bareCore G U u = 1 by omega,mul_one,one_mul]
  rw [li] at bound
  split at side <;> omega

theorem narrow_cash (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 21)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) :
    2 * (∑ z ∈ Uᶜ, (2*((13 - (N G z).card)*(N G z ∩ U).card) +
      spill G U z + contacts G U z)) + 7 * (∑ z ∈ Uᶜ, cross G U z) +
      (∑ u ∈ U, veil G U u) +
      (∑ z ∈ Uᶜ, (2*duty G U z + sideCost G U z * rough G U z)) +
      (∑ u ∈ U, ∑ z ∈ Uᶜ, toll G U u z) + (∑ u ∈ U, bareCore G U u * rough G U u) ≤
      20 * U.card + 2 * (∑ z ∈ Uᶜ, (received G U z).card) +
      6 * (∑ u ∈ U, short14 G U u) + 3 * (∑ u ∈ U, bareCore G U u) := by
  have hi := sum_le_sum (s := U) fun _ hu => toll_payment G D hn hm point hu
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






private lemma active_eq (U : Finset (Fin n)) :
    (∑ z, (active G U z).card) = ∑ u ∈ U, (starts G U u).card := by
  have eq (z : Fin n) : U.filter (fun u => u ∈ active G U z) = active G U z := by
    ext u
    exact mem_filter.trans ⟨fun p => p.2,fun h => ⟨active_sub G h,h⟩⟩
  unfold starts
  simp only [card_filter]
  rw [sum_comm]
  simp only [← card_filter,eq]

private lemma total_paid (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 21) :
    40 * (∑ u ∈ U, veil G U u) + 12 * (∑ z ∈ Uᶜ, (active G U z).card) +
      2 * (∑ z ∈ Uᶜ, duty G U z) + 21 * (∑ z ∈ Uᶜ, sideCost G U z * rough G U z) +
      520 * (∑ u ∈ U, bareCore G U u) + 21 * (∑ u ∈ U, bareCore G U u * rough G U u) ≤
    96 * U.card + 624 * (∑ u ∈ U, short14 G U u) + 30 * (∑ z ∈ Uᶜ, rough G U z) := by
  have tot := sum_le_sum (s := U) (pointwise G D hn hm)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at tot
  have a : (∑ z ∈ Uᶜ, (active G U z).card) ≤ ∑ z, (active G U z).card :=
    sum_le_sum_of_subset (subset_univ _)
  rw [active_eq] at a
  have b : (∑ z ∈ Uᶜ, duty G U z) ≤ ∑ z, duty G U z :=
    sum_le_sum_of_subset (subset_univ _)
  rw [duty_eq] at b
  have rev : (∑ z ∈ Uᶜ, sideCost G U z * rough G U z) =
      ∑ u ∈ U, ∑ z ∈ N G u ∩ Uᶜ, sideCost G U z * bareCore G U u := by
    unfold rough
    simp only [mul_sum]
    rw [reverse_edges G Uᶜ U (fun z u => sideCost G U z * bareCore G U u)]
  have r : (∑ z ∈ Uᶜ, rough G U z) = ∑ u ∈ U, (N G u ∩ Uᶜ).card * bareCore G U u := by
    unfold rough
    rw [reverse_edges G Uᶜ U (fun _ u => bareCore G U u)]
    simp only [sum_const,smul_eq_mul]
  rw [rev,r]
  omega

set_option maxHeartbeats 800000 in
theorem five_conditional (D : Frontier14.Data G U) (hn : n = 74)
    (hm : U.card = 21)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u)
    (bound : ∀ z ∈ Uᶜ,
    210*(N G z ∩ U).card + 30*rough G U z + 70*(active G U z).card ≤
      240 + 110*((13-(N G z).card)*(N G z ∩ U).card) + 82*spill G U z +
      82*contacts G U z + 98*cross G U z + 54*Q (N G z ∩ U).card +
      30*duty G U z + 35*(sideCost G U z * rough G U z) +
      14*(∑ u ∈ U, toll G U u z)) :
    (∑ u ∈ U, bareCore G U u) ≤ 5 := by
  have budget := narrow_cash G D hn hm lower point
  have walk := walk14 G D
  have cut := cut_short14 G D
  have size : (Uᶜ).card = 53 := by
    have h : (Uᶜ).card + U.card = n := by simp
    omega
  have loss := shadow_fine G D
  have inc := sum_le_sum (s := Uᶜ) (fun z _ => card_le_card (received_sub G U z))
  have cols := sum_le_sum (s := Uᶜ) bound
  have pay := total_paid G D hn hm
  have eq : (∑ z ∈ Uᶜ, ∑ u ∈ U, toll G U u z) = ∑ u ∈ U, ∑ z ∈ Uᶜ, toll G U u z := sum_comm
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,eq,hm,size] at cols budget pay cut
  simp only [hm,size] at walk
  have mid : 478 * (∑ u ∈ U, bareCore G U u) + 35 * (∑ u ∈ U, bareCore G U u * rough G U u) ≤ 3156 := by
    omega
  have prod := product_bound G D hn hm
  by_contra! large
  have forced : 9 ≤ (∑ u ∈ U, bareCore G U u * rough G U u) := by
    nlinarith only [prod,large]
  omega

end E151Next.Frontier14.Slope.Patch.Narrow
#print axioms E151Next.Frontier14.Slope.Patch.Narrow.five_conditional
