import High13WideHot21
import High13One22

namespace E151Next.NearFlow.Cost21
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Wide21
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U W : Finset (Fin n)}
    {z h k a b : Fin n}


lemma row21 (D : Data G U) (W : Witness22 G U)
    (hz : z ∉ U) (hd : (N G z).card = 11) (ht : (N G z ∩ U).card = 2)
    (p : cross G U z = 0) (aa : a ∈ active G U z) :
    (1 ≤ bareCore G U a → 3 ≤ 2 * price22 G U z a + add21 G U z a) ∧
    (2 ≤ bareCore G U a → 8 ≤ 2 * price22 G U z a + add21 G U z a) ∧
    (spill G U z = 0 → rough G U z < (active G U z).card →
      8 ≤ 2 * price22 G U z a + add21 G U z a ∧
      ((active G U z).card = 2 → rough G U z = 0 → 10 ≤ 2 * price22 G U z a + add21 G U z a)) ∧
    (spill G U z = 1 → rough G U z = 0 → (active G U z).card = 2 →
      1 ≤ bareCore G U a → 8 ≤ 2 * price22 G U z a + add21 G U z a) := by
  have base : (1 ≤ bareCore G U a → 3 ≤ 2 * price22 G U z a + add21 G U z a) ∧
      (2 ≤ bareCore G U a → 8 ≤ 2 * price22 G U z a + add21 G U z a) := by
    unfold price22 add21 alpha61
    split_ifs <;> omega
  refine ⟨base.1,base.2,?_,?_⟩
  · intro e gap'
    obtain ⟨E,le,no,mini,inside⟩ := W.minimal
    have ch := Press22.charge G E le no mini inside D hz hd ht e p aa
    have hi := active_one G D hz hd
    have rank : (active G U z).card = bareCore G U a + rough G U z → hot22 G U z a := by
      intro eq
      obtain ⟨_,v,vh,vl,lab⟩ := active_in G aa
      have lb := D.core.eight v (mem_inter.mp vh).2
      have count := Press22.pressure G D hz hd ht e p aa lab
      exact ⟨v,vl,lab,by omega⟩
    by_cases h : hot22 G U z a
    · simp only [price22,add21,alpha61,h,if_true,not_true_eq_false,and_false,if_false]
      split_ifs <;> omega
    have ne := mt rank h
    have high : 2 ≤ bareCore G U a := by omega
    refine ⟨base.2 high,?_⟩
    intro two zero
    have big : 3 ≤ bareCore G U a := by omega
    unfold price22 alpha61 add21
    split_ifs <;> omega
  intro e r two pos
  by_cases beta : bareCore G U a = 1
  · have hh := hot G D hz hd ht two p e r aa beta
    simp only [price22,add21,alpha61,hh,if_true,not_true_eq_false,and_false,if_false]
    split_ifs <;> omega
  exact base.2 (by omega)

set_option maxHeartbeats 1300000 in
theorem pair21 (D : Data G U) (W : Witness22 G U)
    (hz : z ∉ U) (hd : (N G z).card = 11) (ht : (N G z ∩ U).card = 2)
    (p : cross G U z = 0) :
    10 * (active G U z).card ≤ 2 + 2 * (∑ u ∈ active G U z, price22 G U z u) +
      10 * spill G U z + 8 * rough G U z + (∑ u ∈ active G U z, add21 G U z u) := by
  have hi := active_one G D hz hd
  by_cases big : (active G U z).card = 2
  · obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp big
    have aa : a ∈ active G U z := by rw [eq]; simp
    have bb : b ∈ active G U z := by rw [eq]; simp
    have a' := row21 G D W hz hd ht p aa
    have b' := row21 G D W hz hd ht p bb
    have joint := Twin22.paired G D hz hd ht p aa bb ab
    rw [big,eq,sum_pair ab,sum_pair ab]
    by_cases zero : spill G U z = 0
    · by_cases low : rough G U z < 2
      · have ca := a'.2.2.1 zero (by omega)
        have cb := b'.2.2.1 zero (by omega)
        omega
      omega
    by_cases one : spill G U z = 1 ∧ rough G U z = 0
    · have ca := a'.2.2.2 one.1 one.2 big
      have cb := b'.2.2.2 one.1 one.2 big
      omega
    omega
  by_contra! fail
  obtain ⟨a,aa⟩ := card_pos.mp (show 0 < (active G U z).card by omega)
  have lb := single_le_sum (f := price22 G U z) (fun _ _ => Nat.zero_le _) aa
  have lb' := single_le_sum (f := add21 G U z) (fun _ _ => Nat.zero_le _) aa
  have gap' := (row21 G D W hz hd ht p aa).2.2.1 (by omega) (by omega)
  omega

theorem clean_pair (D : Data G U) (W : Witness22 G U)
    (hz : z ∉ U) (hd : (N G z).card = 11) (ht : (N G z ∩ U).card = 2)
    (p : cross G U z = 0) (clean : ∀ u ∈ U, bareCore G U u = 0) :
    (active G U z).card ≤ spill G U z := by
  have zero : rough G U z = 0 := sum_eq_zero (fun x hx => clean x (mem_inter.mp hx).2)
  have hi := active_one G D hz hd
  by_contra! fail
  obtain ⟨a,aa⟩ := card_pos.mp (show 0 < (active G U z).card by omega)
  have ca := clean a (active_sub G aa)
  by_cases e : spill G U z = 0
  · obtain ⟨E,le,no,mini,inside⟩ := W.minimal
    have := Press22.charge G E le no mini inside D hz hd ht e p aa
    omega
  obtain ⟨b,bb⟩ := card_pos.mp (show 0 < ((active G U z).erase a).card by
    rw [card_erase_of_mem aa]; omega)
  obtain ⟨ba,bm⟩ := mem_erase.mp bb
  have cb := clean b (active_sub G bm)
  have := Twin22.paired G D hz hd ht p aa bm ba.symm
  omega

end E151Next.NearFlow.Cost21
#print axioms E151Next.NearFlow.Cost21.pair21
#print axioms E151Next.NearFlow.Cost21.clean_pair
