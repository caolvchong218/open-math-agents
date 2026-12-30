import High14LowerExpand
namespace E151Next.Frontier14.Slope.Patch
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside E151Next.Outside.Joint
open E151Next.Outside.Counting E151Next.Outside.Labels
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


noncomputable def toll (U : Finset (Fin n)) (u z : Fin n) :=
  if 9 ≤ (links G U u).card then 3 * repeats G (N G u ∩ U) z else 0

lemma toll_payment (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 21)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) {u : Fin n} (hu : u ∈ U) :
    2 * gross G U u + 2 * (received G U u).card + 5 * cross G Uᶜ u + bonus G U u +
      veil G U u + invoice G U u + bareCore G U u * rough G U u +
      (∑ z ∈ Uᶜ, toll G U u z) ≤
      68 + 4 * ((N G u ∩ U).card * (13 - (N G u).card)) + 2 * (sends G U u).card +
      revenue G U u + 6 * short14 G U u + 3 * bareCore G U u := by
  by_cases big : 9 ≤ (links G U u).card
  · have cap := nine_profile G D hn hm.le hu
    have gg := gap_card G U u
    have size : (N G u ∩ U).card = 9 := by omega
    have zero : gap G U u = 0 := by omega
    have b0 : bareCore G U u = 0 := by
      by_contra pos
      obtain ⟨v,vm⟩ := card_pos.mp (Nat.pos_of_ne_zero pos)
      obtain ⟨vc,br⟩ := mem_filter.mp vm
      have := (partner_inner G D hn hm.le hu (mem_inter.mp vc).2 br).2.1
      omega
    have limit : (∑ z ∈ Uᶜ, toll G U u z) ≤ 15 := by
      have safe : Safe G (N G u ∩ U) := neighbourhood G inter_subset_left
      have bound := clear_small14 G D.fail (ramsey_five G) inter_subset_right safe (by omega)
      have eq := burden14_identity G (fun v => Nat.le_of_lt_succ (D.degree v)) D.core
        (show N G u ∩ U ⊆ U from inter_subset_right)
      unfold burden14 at eq
      simp only [toll,if_pos big,← mul_sum]
      omega
    have hi := cap.2.2 size
    have rin := Slope.received_le G D u
    have zinv : invoice G U u = 0 := by simp [invoice,b0]
    have rev := Clear.six_revenue G D hn (by omega) hu
    simp only [b0,zero_mul,mul_zero] at rin ⊢
    unfold veil Clear.shadow
    rw [if_pos hi,zero]
    by_cases high : 12 ≤ (N G u).card
    · have := high_budget75 G D hu high
      omega
    have b : bonus G U u = 0 := by unfold bonus; rw [if_neg high]
    have h := low_budget G D point hu
    have dd : (N G u).card = 11 := by omega
    rw [dd] at h
    norm_num at h
    rw [size,dd]
    omega
  simp only [toll,if_neg big,sum_const_zero,add_zero]
  exact covered_payment G D hn hm point hu

theorem toll_cash (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 21)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) :
    2 * (∑ z ∈ Uᶜ, (2*((13 - (N G z).card)*(N G z ∩ U).card) +
      spill G U z + contacts G U z)) + 7 * (∑ z ∈ Uᶜ, cross G U z) +
      (∑ u ∈ U, veil G U u) +
      (∑ z ∈ Uᶜ, (2*duty G U z + sideCost G U z * rough G U z)) +
      (∑ u ∈ U, ∑ z ∈ Uᶜ, toll G U u z) ≤
      20 * U.card + 2 * (∑ z ∈ Uᶜ, (received G U z).card) +
      6 * (∑ u ∈ U, short14 G U u) + 10 := by
  have hi := sum_le_sum (s := U) fun _ hu => toll_payment G D hn hm point hu
  unfold gross at hi
  have inv := flip_invoice G U
  have dep := deposits G D hn hm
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





theorem toll_total (D : Frontier14.Data G U) (hn : n = 74)
    (hm : U.card = 21)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) :
    4 + (∑ u ∈ U, ∑ z ∈ Uᶜ, toll G U u z) ≤ ∑ z ∈ Uᶜ, demand G U z := by
  have budget := toll_cash G D hn hm lower point
  have walk := walk14 G D
  have cut := cut_short14 G D
  have size : (Uᶜ).card + U.card = 74 := by simp [hn]
  have loss := shadow_fine G D
  have inc := sum_le_sum (s := Uᶜ) (fun z _ => card_le_card (received_sub G U z))
  have cols := sum_le_sum (s := Uᶜ) (fun z hz =>
    charge_all G D hn hm.le (mem_compl.mp hz))
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at cols budget
  rw [hm] at walk
  omega



theorem critical_four (D : Frontier14.Data G U) (hn : n = 74)
    (hm : U.card = 21)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u)
    (W : NearFlow.Witness22 G U) :
    4 ≤ ((Uᶜ).filter fun z => (N G z).card = 12 ∧ (N G z ∩ U).card = 2 ∧
      (active G U z).card = 1 ∧ cross G U z = 0 ∧ spill G U z = 0 ∧
      duty G U z + rough G U z = 1).card := by
  have tot := toll_total G D hn hm lower point
  rw [sum_comm] at tot
  let crit (z : Fin n) := (N G z).card = 12 ∧ (N G z ∩ U).card = 2 ∧
      (active G U z).card = 1 ∧ cross G U z = 0 ∧ spill G U z = 0 ∧
      duty G U z + rough G U z = 1
  have each (z : Fin n) (hz : z ∈ Uᶜ) : demand G U z ≤
      (∑ u ∈ U, toll G U u z) + if crit z then 1 else 0 := by
    unfold demand
    split
    next cond =>
      obtain ⟨hd,ht,hs,p,e⟩ := cond
      by_cases zer : duty G U z + rough G U z = 0
      · obtain ⟨a,am⟩ := card_pos.mp (show 0 < (active G U z).card by omega)
        have a0 : bareCore G U a ≤ duty G U z := single_le_sum (f := bareCore G U)
          (fun _ _ => Nat.zero_le _) am
        obtain ⟨_,h,_,_,ax⟩ := active_in G am
        obtain ⟨b,bm,large,rep⟩ := Trellis.expand G D (mem_compl.mp hz) hd ht e p am ax
          (by omega) (by omega) (fun _ u => match_cap G D hn hm.le u) W
        have fee : toll G U b z ≤ ∑ u ∈ U, toll G U u z :=
          single_le_sum (f := fun u => toll G U u z) (fun _ _ => Nat.zero_le _) bm
        unfold toll at fee
        rw [if_pos large] at fee
        change 3*repeats G (N G b ∩ U) z ≤ ∑ u ∈ U, toll G U u z at fee
        omega
      unfold crit
      split_ifs <;> omega
    exact Nat.zero_le _
  have bd := sum_le_sum each
  rw [sum_add_distrib,← card_filter] at bd
  rw [add_comm 4] at tot
  exact Nat.le_of_add_le_add_left (tot.trans bd)

end E151Next.Frontier14.Slope.Patch
#print axioms E151Next.Frontier14.Slope.Patch.critical_four
