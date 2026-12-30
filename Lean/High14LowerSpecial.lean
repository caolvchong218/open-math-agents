import High14LowerRegular
import High14Upper74BendLabel
namespace E151Next.Frontier14.Slope.Patch.Narrow
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside E151Next.Outside.Joint
open E151Next.Outside.Counting E151Next.Outside.Labels
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}



open E151Next.NearFlow.Press22 (spokes)

noncomputable def special21 (U : Finset (Fin n)) :=
  (Uᶜ).filter fun z => (N G z).card = 12 ∧ (N G z ∩ U).card = 2 ∧
    (active G U z).card = 1 ∧ cross G U z = 0 ∧ spill G U z = 0 ∧
    duty G U z + rough G U z = 1

theorem six_special (D : Frontier14.Data G U) (hn : n = 74)
    (hm : U.card = 21)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u)
    (W : NearFlow.Witness22 G U) :
    6 ≤ (special21 G U).card := by
  have four := Single.four G D hn hm lower point W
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
  have tot : 6 + (∑ u ∈ U, ∑ z ∈ Uᶜ, toll G U u z) ≤ ∑ z ∈ Uᶜ, demand G U z := by
    have budget := narrow_cash G D hn hm lower point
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
  rw [add_comm 6] at tot
  exact Nat.le_of_add_le_add_left (tot.trans bd)


theorem special_label (D : Frontier14.Data G U) (hn : n = 74)
    (hm : U.card = 21)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u)
    (W : NearFlow.Witness22 G U) {z : Fin n} (w : z ∈ special21 G U) :
    ∃ a h k, active G U z = {a} ∧ N G z ∩ U = {h,k} ∧ h ≠ k ∧
      (N G z).filter (G.Adj a) = {h} ∧ bareCore G U h = 0 ∧
      bareCore G U a + bareCore G U k = 1 ∧ 3 ≤ (spokes G U a h).card := by
  obtain ⟨zm,hd,ht,hs,p,e,b⟩ := mem_filter.mp w
  obtain ⟨a,ae⟩ := card_eq_one.mp hs
  have aa : a ∈ active G U z := by simp [ae]
  obtain ⟨_,h,hh,_,lab⟩ := Slope.active_in G aa
  have pos : 0 < ((N G z ∩ U).erase h).card := by rw [card_erase_of_mem hh]; omega
  obtain ⟨k,ke⟩ := card_pos.mp pos
  obtain ⟨kh,kt⟩ := mem_erase.mp ke
  have pair : N G z ∩ U = {h,k} := by
    symm
    exact eq_of_subset_of_card_le (insert_subset hh (singleton_subset_iff.mpr kt))
      (by rw [ht,card_pair kh.symm])
  unfold duty at b
  rw [ae,sum_singleton] at b
  have five := five_vertices G D hn hm lower point W
  have hz := mem_compl.mp zm
  have h0 := (Bend.no_label G D hz hd ht e p aa lab b.le W five).1
  have three := (Single.cut G D hz hd ht e p aa lab b.le W).1
  have r : rough G U z = bareCore G U h + bareCore G U k := by simp [rough,pair,kh.symm]
  exact ⟨a,h,k,ae,pair,kh.symm,lab,h0,by omega,three⟩

end E151Next.Frontier14.Slope.Patch.Narrow
#print axioms E151Next.Frontier14.Slope.Patch.Narrow.six_special
#print axioms E151Next.Frontier14.Slope.Patch.Narrow.special_label
