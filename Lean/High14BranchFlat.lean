import High14BranchHardPair
import High14BranchTight
import High14Upper74Flat

namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow (bareCore spill cross)
open E151Next.Outside E151Next.Outside.Joint E151Next.Outside.Counting E151Next.Outside.Global
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z : Fin n}

lemma betaCap25 (D : Data G U) (hn : n = 74) (hm : U.card ≤ 25)
    {u : Fin n} (hu : u ∈ U) : bareCore G U u ≤ 2 := by
  have mx := ten G D hn hm hu
  have h8 := D.core.eight u hu
  have dis : Disjoint (links G U u) ((N G u ∩ U).filter (Bare G u)) := by
    apply Finset.disjoint_left.mpr
    intro v vl vb
    obtain ⟨w,hw,vw⟩ := (mem_filter.mp vl).2
    exact (mem_filter.mp vb).2.2 w (mem_filter.mp hw).2 vw
  have sub : links G U u ⊆ N G u ∩ U :=
    fun _ t => mem_inter.mpr ⟨links_sub G U u t,links_core G U u t⟩
  have v := card_le_card (union_subset sub (filter_subset (Bare G u) _))
  rw [card_union_of_disjoint dis] at v
  unfold bareCore
  omega

lemma levyFlat (U : Finset (Fin n)) (z : Fin n) :
    (N G z ∩ U).card ≤ ∑ h ∈ N G z ∩ U, taxFlat (bareCore G U h) := by
  have one (h : Fin n) (_ : h ∈ N G z ∩ U) : 1 ≤ taxFlat (bareCore G U h) := by
    unfold taxFlat
    split <;> decide
  simpa using (sum_le_sum (s := N G z ∩ U) one)

lemma payFlat (D : Data G U) (hn : n = 74) (hm : U.card ≤ 25) (z : Fin n) :
    12 * (∑ x ∈ bareLabels G U z, bareCore G U x) ≤
      11 * (bareLabels G U z).card + ∑ h ∈ N G z ∩ U, taxFlat (bareCore G U h) := by
  have row (x : Fin n) (hx : x ∈ bareLabels G U z) :
      12 * bareCore G U x ≤ 11 + taxFlat (bareCore G U x) := by
    have := betaCap25 G D hn hm (mem_inter.mp (mem_filter.mp hx).1).2
    unfold taxFlat
    split <;> omega
  have tot := sum_le_sum (s := bareLabels G U z) row
  rw [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm _ 11] at tot
  exact tot.trans (Nat.add_le_add_left (sum_le_sum_of_subset (filter_subset _ _)) _)

theorem pairFlat (D : Data G U) (hn : n = 74) (hm : U.card ≤ 25)
    (hz : z ∉ U) (hd : (N G z).card = 12) (ht : (N G z ∩ U).card = 2) :
    12*(received G U z).card + 48 ≤ 58 + extraFlat G U z := by
  have inc := received_sub G U z
  have hi := active_one G D hd
  have r := card_le_card inc
  have tax := levyFlat G U z
  by_contra! bad
  unfold extraFlat at bad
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
    have la := betaCap25 G D hn hm (active_sub G aa)
    have lb := betaCap25 G D hn hm (active_sub G bb)
    omega
  have cost : (∑ u ∈ received G U z, feeFlat G U u) = 12 := by
    rw [pair,sum_pair ab]
    unfold feeFlat
    split_ifs <;> omega
  omega

theorem nearFlat (D : Data G U) (W : NearFlow.Witness22 G U) (hn : n = 74) (hm : U.card ≤ 25)
    (hz : z ∉ U) (hd : (N G z).card = 12)
    (empty : (N G z ∩ U).card = 3 → (received G U z).card = 0 → 14 ≤ extraFlat G U z) :
    12*(received G U z).card + 24*(N G z ∩ U).card ≤ 58 + extraFlat G U z := by
  by_cases two : (N G z ∩ U).card = 2
  · have := pairFlat G D hn hm hz hd two
    omega
  have cap := active_one G D hd
  have sub := card_le_card (received_sub G U z)
  by_cases small : (N G z ∩ U).card ≤ 1
  · omega
  have tax := levyFlat G U z
  have pay := payFlat G D hn hm z
  have lc : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card := labels_card G U z
  have slack := slack74 G D hz hd
  have pre := free_rows74 G D hd
  by_contra! bad
  have raw := bad
  unfold extraFlat at raw
  by_cases zero : (received G U z).card = 0
  · by_cases three : (N G z ∩ U).card = 3
    · have := empty three zero
      omega
    have cheap : 6*(∑ x ∈ bareLabels G U z, bareCore G U x) ≤
        5*(bareLabels G U z).card + ∑ h ∈ N G z ∩ U, taxFlat (bareCore G U h) := by omega
    omega
  obtain ⟨a,ar⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
  have aa := received_sub G U z ar
  have fr : (sites G U z ∩ freeSet G z).card ≤ 2 :=
    (card_le_card inter_subset_right).trans (small_live74 G D hz hd ⟨a,aa⟩)
  have ht : (N G z ∩ U).card = 3 := by omega
  have p : cross G U z = 0 := by omega
  have boost := tight74 G D W hz hd ht p aa
  have low := betaCap25 G D hn hm (active_sub G aa)
  omega

end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.nearFlat
