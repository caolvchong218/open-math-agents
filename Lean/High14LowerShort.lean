import High14LowerNarrow
namespace E151Next.Frontier14.Slope.Patch.Narrow
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside E151Next.Outside.Joint
open E151Next.Outside.Counting E151Next.Outside.Labels
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


noncomputable def extra21 (U : Finset (Fin n)) (u : Fin n) :=
  if (N G u).card = 10 then 50
  else if (N G u).card = 12 ∧ (N G u ∩ U).card = 8 then 4 else 0

lemma more (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 21)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) {u : Fin n} (hu : u ∈ U) :
    2 * gross G U u + 2 * (received G U u).card + 5 * cross G Uᶜ u + bonus G U u +
      veil G U u + invoice G U u + bareCore G U u * rough G U u +
      (∑ z ∈ Uᶜ, toll G U u z) + extra21 G U u ≤
      68 + 4 * ((N G u ∩ U).card * (13 - (N G u).card)) + 2 * (sends G U u).card +
      revenue G U u + 6 * short14 G U u + 3 * bareCore G U u := by
  by_cases special : (N G u).card = 10 ∨ ((N G u).card = 12 ∧ (N G u ∩ U).card = 8)
  · have cap := nine_profile G D hn hm.le hu
    have k := inner_eight G D.core hu
    have le := D.core.eight u hu
    have gc := gap_card G U u
    have ku : (N G u ∩ U).card = 8 := by omega
    have cl : (links G U u).card = 8 := by omega
    have b0 : bareCore G U u = 0 := by
      by_contra pos
      obtain ⟨v,vm⟩ := card_pos.mp (Nat.pos_of_ne_zero pos)
      obtain ⟨vc,br⟩ := mem_filter.mp vm
      have := (partner_inner G D hn hm.le hu (mem_inter.mp vc).2 br).1
      omega
    have rin := Slope.received_le G D u
    have rev := Clear.six_revenue G D hn (by omega) (u := u) hu
    simp only [b0,zero_mul,mul_zero] at rin
    have div := split_degree G U u
    have zero : (∑ z ∈ Uᶜ, toll G U u z) = 0 := by simp [toll,cl]
    have zinv : invoice G U u = 0 := by simp [invoice,b0]
    unfold veil Clear.shadow extra21 short14
    rw [b0,zero_mul,show gap G U u = 0 by omega,ku]
    rcases special with ten|twelve
    · have h := low_budget G D point hu
      have b : bonus G U u = 0 := by simp [bonus,ten]
      rw [ten] at h ⊢
      norm_num at h ⊢
      omega
    have h := high_budget75 G D hu twelve.1.ge
    rw [twelve.1]
    norm_num
    omega
  have lim := toll_payment G D hn hm point hu
  unfold extra21
  split_ifs <;> omega

private lemma better (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 21)
    (u : Fin n) (hu : u ∈ U) :
    40 * veil G U u + 12 * (starts G U u).card +
      2 * ((starts G U u).card * bareCore G U u) +
      21 * (∑ z ∈ N G u ∩ Uᶜ, sideCost G U z * bareCore G U u) +
      520 * bareCore G U u + 21 * (bareCore G U u * rough G U u) + 560 * short14 G U u ≤
    96 + 624 * short14 G U u + 560 * bareCore G U u + 54 * square14 G U u + 14 * extra21 G U u + 30 * ((N G u ∩ Uᶜ).card * bareCore G U u) := by
  have bound := starts_le G D u
  have dl := D.degree u
  have profile := nine_profile G D hn hm.le hu
  have k := inner_eight G D.core hu
  have ls := D.core.eight u hu
  have gap := gap_card G U u
  have split := split_degree G U u
  by_cases b : bareCore G U u = 0
  · simp only [b,mul_zero,sum_const_zero,zero_mul,add_zero]
    unfold veil Clear.shadow square14 short14 extra21
    by_cases low : (N G u).card < 11
    · rw [if_neg (by omega)]
      have z := starts_empty G (U := U) u low
      have de : (N G u).card = 10 := by omega
      have eq : (N G u ∩ U).card = 8 := by omega
      have out : (N G u ∩ Uᶜ).card = 2 := by omega
      rw [de,eq,out];norm_num;omega
    rw [if_pos (by omega)]
    have lo : 11 ≤ (N G u).card := by omega
    have sumsq : (N G u ∩ Uᶜ).card ≤ 5 := by omega
    have low2 : 2 ≤ (N G u ∩ Uᶜ).card := by omega
    interval_cases (N G u).card <;> interval_cases (N G u ∩ Uᶜ).card <;>
      norm_num at bound ⊢ <;> first | omega | (split <;> omega)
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
  unfold veil Clear.shadow square14 short14 extra21
  rw [if_pos (by omega),show NearFlow.gap G U u = 1 by omega]
  simp only [show bareCore G U u = 1 by omega,mul_one,one_mul]
  rw [li] at bound
  by_cases full : (N G u).card = 13
  · have len : (N G u ∩ Uᶜ).card = 4 := by omega
    rw [if_pos full] at side
    rw [full,len]
    norm_num
    omega
  have len : (N G u ∩ Uᶜ).card = 3 := by omega
  rw [if_neg full] at side
  rw [show (N G u).card = 12 by omega,len,ki]
  norm_num
  omega

theorem more_cash (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 21)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) :
    2 * (∑ z ∈ Uᶜ, (2*((13 - (N G z).card)*(N G z ∩ U).card) +
      spill G U z + contacts G U z)) + 7 * (∑ z ∈ Uᶜ, cross G U z) +
      (∑ u ∈ U, veil G U u) +
      (∑ z ∈ Uᶜ, (2*duty G U z + sideCost G U z * rough G U z)) +
      (∑ u ∈ U, ∑ z ∈ Uᶜ, toll G U u z) + (∑ u ∈ U, bareCore G U u * rough G U u) + (∑ u ∈ U, extra21 G U u) ≤
      20 * U.card + 2 * (∑ z ∈ Uᶜ, (received G U z).card) +
      6 * (∑ u ∈ U, short14 G U u) + 3 * (∑ u ∈ U, bareCore G U u) := by
  have hi := sum_le_sum (s := U) fun _ hu => more G D hn hm point hu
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






private lemma active_sum (U : Finset (Fin n)) :
    (∑ z, (active G U z).card) = ∑ u ∈ U, (starts G U u).card := by
  have eq (z : Fin n) : U.filter (fun u => u ∈ active G U z) = active G U z := by
    ext u
    exact mem_filter.trans ⟨fun p => p.2,fun h => ⟨active_sub G h,h⟩⟩
  unfold starts
  simp only [card_filter]
  rw [sum_comm]
  simp only [← card_filter,eq]

private lemma better_total (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 21) :
    40 * (∑ u ∈ U, veil G U u) + 12 * (∑ z ∈ Uᶜ, (active G U z).card) +
      2 * (∑ z ∈ Uᶜ, duty G U z) + 21 * (∑ z ∈ Uᶜ, sideCost G U z * rough G U z) +
      520 * (∑ u ∈ U, bareCore G U u) + 21 * (∑ u ∈ U, bareCore G U u * rough G U u) + 560 * (∑ u ∈ U, short14 G U u) ≤
    96 * U.card + 624 * (∑ u ∈ U, short14 G U u) + 560 * (∑ u ∈ U, bareCore G U u) + 54 * (∑ u ∈ U, square14 G U u) + 14 * (∑ u ∈ U, extra21 G U u) + 30 * (∑ z ∈ Uᶜ, rough G U z) := by
  have tot := sum_le_sum (s := U) (better G D hn hm)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at tot
  have a : (∑ z ∈ Uᶜ, (active G U z).card) ≤ ∑ z, (active G U z).card :=
    sum_le_sum_of_subset (subset_univ _)
  rw [active_sum] at a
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
theorem short_five (D : Frontier14.Data G U) (hn : n = 74)
    (hm : U.card = 21)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u)
    (W : NearFlow.Witness22 G U) (four : (∑ u ∈ U, bareCore G U u) = 4) :
    (∑ u ∈ U, short14 G U u) ≤ 5 := by
  have budget := more_cash G D hn hm lower point
  have walk := walk14 G D
  have cut := cut_short14 G D
  have size : (Uᶜ).card = 53 := by
    have h : (Uᶜ).card + U.card = n := by simp
    omega
  have loss := shadow_fine G D
  have inc := sum_le_sum (s := Uᶜ) (fun z _ => card_le_card (received_sub G U z))
  have cols := sum_le_sum (s := Uᶜ) (fun z hz => narrow G D hn hm W (mem_compl.mp hz))
  have pay := better_total G D hn hm
  have eq : (∑ z ∈ Uᶜ, ∑ u ∈ U, toll G U u z) = ∑ u ∈ U, ∑ z ∈ Uᶜ, toll G U u z := sum_comm
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,eq,hm,size] at cols budget pay cut
  simp only [hm,size] at walk
  have mid : 478 * (∑ u ∈ U, bareCore G U u) + 35 * (∑ u ∈ U, bareCore G U u * rough G U u) +
      560 * (∑ u ∈ U, short14 G U u) ≤ 3156 + 560 * (∑ u ∈ U, bareCore G U u) := by
    omega
  have dep : (∑ u ∈ U, bareCore G U u) ≤ ∑ u ∈ U, bareCore G U u * rough G U u := by
    apply sum_le_sum
    intro u hu
    by_cases zero : bareCore G U u = 0
    · omega
    obtain ⟨v,vm⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
    obtain ⟨mv,br⟩ := mem_filter.mp vm
    have vv : 1 ≤ bareCore G U v := card_pos.mpr ⟨u,mem_filter.mpr
      ⟨mem_inter.mpr ⟨(memN G).mpr br.1.symm,hu⟩,bare_reverse G br⟩⟩
    have bound : bareCore G U v ≤ rough G U u := single_le_sum (f := bareCore G U)
      (fun _ _ => Nat.zero_le _) mv
    exact Nat.le_mul_of_pos_right _ (by omega)
  omega

end E151Next.Frontier14.Slope.Patch.Narrow
#print axioms E151Next.Frontier14.Slope.Patch.Narrow.short_five
