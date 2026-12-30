import High13Fibre21
import High13Hot21

namespace E151Next.NearFlow.Fibre21
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z h k : Fin n}


private lemma pay_dual (ht : (N G z ∩ U).card = 2) (kk : k ∈ N G z ∩ U) :
    (∑ h ∈ (N G z ∩ U).erase k, pay G U z h k) ≤
    ∑ x ∈ slot G (active G U z) z k, price22 G U z x := by
  let J := (N G z ∩ U).erase k
  let F := slot G (active G U z) z
  unfold pay
  simp only [card_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro x hx
  rw [← card_filter]
  let M := J.filter fun h => hit G U z h x
  have lim : M.card ≤ 2 :=
    (card_le_card (show M ⊆ J from filter_subset _ _)).trans (by
      unfold J
      rw [card_erase_of_mem kk,ht]; decide)
  have toB (h : Fin n) (hh : h ∈ M) : ∃ y ∈ F h, Bare G x y := (mem_filter.mp hh).2
  let _ : Nonempty (Fin n) := ⟨x⟩
  choose! f fm fe using toB
  have inj : Set.InjOn f (↑M : Set (Fin n)) := by
    intro i ii j jj eq
    by_contra ne
    exact Finset.disjoint_left.mp (slots_apart G (active G U z) z ne) (fm i ii) (eq.symm ▸ fm j jj)
  have sub : M.image f ⊆ (N G x ∩ U).filter (Bare G x) := by
    apply image_subset_iff.mpr
    intro h hh
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr (fe h hh).1,
      active_sub G (mem_sdiff.mp (mem_filter.mp (fm h hh)).1).1⟩,fe h hh⟩
  have cap : M.card ≤ bareCore G U x := by
    have := card_le_card sub
    rw [card_image_of_injOn inj] at this
    exact this
  change M.card ≤ _
  have := price_pos22 G U z x
  omega

theorem double21 (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 9)
    (ht : (N G z ∩ U).card = 2) :
    2 * (active G U z).card ≤ 12 + ∑ x ∈ active G U z, price22 G U z x := by
  let T := N G z ∩ U
  let A := active G U z
  let F := slot G A z
  have poolEq : A = T.biUnion F := by
    apply Subset.antisymm (into_pool G (Subset.refl A))
    intro u hu
    obtain ⟨k,_,uk⟩ := mem_biUnion.mp hu
    exact (mem_sdiff.mp (mem_filter.mp uk).1).1
  have apart : (T : Set (Fin n)).PairwiseDisjoint F := by
    intro h _ k _ hk
    exact slots_apart G A z hk
  change T.card = 2 at ht
  have ac : A.card = ∑ k ∈ T, (F k).card := by rw [poolEq,card_biUnion apart]
  have sumEq : (∑ u ∈ A, price22 G U z u) = ∑ k ∈ T, ∑ u ∈ F k, price22 G U z u := by
    rw [poolEq,sum_biUnion apart]
  change 2 * A.card ≤ 12 + ∑ x ∈ A, price22 G U z x
  rw [sumEq]
  have point (k : Fin n) (kk : k ∈ T) : A.card ≤
      6 + ∑ x ∈ F k, price22 G U z x := by
    have p := sum_le_sum (s := T.erase k) fun h hh =>
      pair21 G D hz hd (mem_of_mem_erase hh) kk (mem_erase.mp hh).1
    simp only [sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem kk,ht] at p
    have t := pay_dual G ht kk
    have h := ac
    rw [← add_sum_erase T _ kk] at h
    unfold T at h p
    unfold F A at h ⊢
    omega
  have counts := sum_le_sum point
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,ht] at counts
  omega

set_option maxHeartbeats 1200000 in
theorem low21 (D : Data G U) (hm : U.card = 21) (hz : z ∉ U)
    (hd : (N G z).card ≤ 9) : Column21 G U z ∧ Clean21 G U z := by
  unfold Column21 Clean21 weight21
  simp only [if_neg (show (N G z).card ≠ 12 by omega),Nat.sub_zero]
  have cap := active_cap G D z
  by_cases high : 4 ≤ (N G z ∩ U).card
  · have rate := Nat.mul_le_mul_right (N G z ∩ U).card
      (show 24 ≤ rate61 G z by unfold rate61; split <;> omega)
    have rows := Outside.Next.walk_strength G D.diam D.core hz
    have inc : (active G U z).card ≤ singlesAt G U U z := by
      have b := card_le_card (into_pool G (Subset.refl (active G U z)))
      rw [pool_card] at b
      refine b.trans (sum_le_sum ?_)
      intro h hh
      apply card_le_card
      intro u hu
      obtain ⟨um,e⟩ := mem_filter.mp hu
      obtain ⟨au,un⟩ := mem_sdiff.mp um
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨active_sub G au,un⟩,e⟩
    have id : over G U z = spill G U z := rfl
    omega
  by_cases nine : (N G z).card = 9
  · have rr : rate61 G z = 24 := by unfold rate61; rw [nine]; decide
    rw [rr,nine]
    rw [nine] at cap
    by_cases three : (N G z ∩ U).card = 3
    · have v : Q (N G z ∩ U).card = 2 := by rw [three]; decide
      have := triple21 G D hz nine three
      omega
    by_cases two : (N G z ∩ U).card = 2
    · have := double21 G D hz nine two
      omega
    omega
  have cost : 5 * (13 - (N G z).card) + 18 ≤ rate61 G z + (12 - (N G z).card) + 7 := by
    unfold rate61
    split <;> omega
  have base : 4 * (13 - (N G z).card) + 16 ≤ rate61 G z + 4 := by
    unfold rate61
    split <;> omega
  have lim := Nat.mul_le_mul_right (N G z ∩ U).card cost
  have val := Nat.mul_le_mul_right (N G z ∩ U).card base
  rw [Nat.add_mul,Nat.mul_assoc,Nat.add_mul,Nat.add_mul] at lim
  rw [Nat.add_mul,Nat.mul_assoc,Nat.add_mul] at val
  have poly : 7*(N G z ∩ U).card ≤ 19 + Q (N G z ∩ U).card := by
    by_cases t : (N G z ∩ U).card = 3
    · rw [t]; decide
    omega
  omega

end E151Next.NearFlow.Fibre21
#print axioms E151Next.NearFlow.Fibre21.low21
