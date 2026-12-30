import High14BranchThreeTrim

namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow (bareCore spill cross)
open E151Next.Outside E151Next.Outside.Joint E151Next.Outside.Counting E151Next.Outside.Global
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z : Fin n}

theorem every12pair (D : Data G U) (hn : n = 74) (hm : U.card ≤ 24)
    (hz : z ∉ U) (hd : (N G z).card = 12) (ht : (N G z ∩ U).card = 2) :
    12*(received G U z).card ≤
      16 + 12*spill G U z + 60*cross G U z +
        ∑ u ∈ received G U z, (if bareCore G U u = 0 then 0 else 4) := by
  have inc := received_sub G U z
  have hi := active_one G D hd
  have r := card_le_card inc
  by_contra! bad
  have sz : (received G U z).card = 2 := by omega
  have p : cross G U z = 0 := by omega
  have e : spill G U z = 0 := by omega
  obtain ⟨a,b,ab,pair⟩ := card_eq_two.mp sz
  have aa := inc (show a ∈ received G U z by simp [pair])
  have bb := inc (show b ∈ received G U z by simp [pair])
  have alt := HardPair.block G D hz hd ht p aa bb ab
  have both : 1 ≤ bareCore G U a ∧ 1 ≤ bareCore G U b := by
    rcases alt with bare|big
    · exact ⟨card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr bare.1,
        active_sub G bb⟩,bare⟩⟩,card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_inter.mpr
        ⟨(memN G).mpr bare.1.symm,active_sub G aa⟩,bare_reverse G bare⟩⟩⟩
    have la := betaCap25 G D hn (by omega) (active_sub G aa)
    have lb := betaCap25 G D hn (by omega) (active_sub G bb)
    omega
  have cost : 8 ≤ (∑ u ∈ received G U z, (if bareCore G U u = 0 then 0 else 4 : ℕ)) := by
    rw [pair,sum_pair ab]
    split_ifs <;> omega
  omega

theorem every12 (D : Data G U) (W : NearFlow.Witness22 G U) (hn : n = 74) (hm : U.card ≤ 24)
    (hz : z ∉ U) (hd : (N G z).card = 12) :
    12*(received G U z).card + 40*(N G z ∩ U).card ≤
      96 + 12*spill G U z + 60*cross G U z + 12*(contacts G U z - cross G U z) +
      (∑ u ∈ received G U z, (if bareCore G U u = 0 then 0 else 4)) +
      ∑ h ∈ N G z ∩ U, taxTrim (bareCore G U h) := by
  have cap := active_one G D hd
  have sub := card_le_card (received_sub G U z)
  by_cases two : (N G z ∩ U).card = 2
  · have := every12pair G D hn hm hz hd two
    omega
  by_cases low : (N G z ∩ U).card ≤ 1
  · omega
  have pay := levyTrim G D hn hm z
  have lc : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card := labels_card G U z
  have wide := Width.width_bound G hz
  have eight := sum_le_sum (s := bareLabels G U z) (f := fun _ => (8 : ℕ))
    (g := fun u => (links G U u).card)
    (fun x hx => D.core.eight x (mem_inter.mp (mem_filter.mp hx).1).2)
  rw [sum_const,smul_eq_mul] at eight
  have pre := free_rows74 G D hd
  by_contra! bad
  by_cases zero : (received G U z).card = 0
  · have three : (N G z ∩ U).card = 3 := by omega
    have p : cross G U z = 0 := by omega
    have v := TwoHub.vacant G D W hn hm hz hd three p (by omega)
    unfold Slope26.rough26 at v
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

theorem every12eq (D : Data G U) (W : NearFlow.Witness22 G U) (hn : n = 74) (hm : U.card ≤ 24)
    (hz : z ∉ U) (hd : (N G z).card = 12)
    (beta : ∀ u ∈ U, bareCore G U u ≤ 1) (p : cross G U z = 0)
    (eq :
    12*(received G U z).card + 40*(N G z ∩ U).card =
      96 + 12*spill G U z + 60*cross G U z + 12*(contacts G U z - cross G U z) +
      (∑ u ∈ received G U z, (if bareCore G U u = 0 then 0 else 4)) +
      ∑ h ∈ N G z ∩ U, taxTrim (bareCore G U h)) :
    ((N G z ∩ U).card = 2 ∧ (received G U z).card = 2 ∧ spill G U z = 0) ∨
    ((N G z ∩ U).card = 3 ∧ (received G U z).card = 0) := by
  have cap := active_one G D hd
  have sub := card_le_card (received_sub G U z)
  have lc : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card := labels_card G U z
  have wide := Width.width_bound G hz
  have eight := sum_le_sum (s := bareLabels G U z) (f := fun _ => (8 : ℕ))
    (g := fun u => (links G U u).card)
    (fun x hx => D.core.eight x (mem_inter.mp (mem_filter.mp hx).1).2)
  rw [sum_const,smul_eq_mul] at eight
  have pre := free_rows74 G D hd
  by_cases two : (N G z ∩ U).card = 2
  · left
    omega
  right
  by_cases zero : (received G U z).card = 0
  · omega
  obtain ⟨a,ar⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
  have aa := received_sub G U z ar
  have fr : (sites G U z ∩ freeSet G z).card ≤ 2 :=
    (card_le_card inter_subset_right).trans (small_live74 G D hz hd ⟨a,aa⟩)
  have ht : (N G z ∩ U).card = 3 := by omega
  have boost := tight74 G D W hz hd ht p aa
  have low := beta a (active_sub G aa)
  have small := sum_le_sum (s := bareLabels G U z)
    (f := fun x => bareCore G U x) (g := fun _ => (1 : ℕ))
    (fun x hx => beta x (mem_inter.mp (mem_filter.mp hx).1).2)
  rw [sum_const,smul_eq_mul,mul_one] at small
  omega

end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.every12

#print axioms E151Next.Frontier14.Slope.every12eq
