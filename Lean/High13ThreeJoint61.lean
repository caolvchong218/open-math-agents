import High13Peel61
import High13ActiveBound61
import High13Swap61GlobalPlus

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z : Fin n}

lemma quad61 (t : ℕ) : 2*t ≤ Q t + 4 := by
  rcases le_or_gt t 2 with le|lt
  · omega
  have eq := Q_eq t
  nlinarith

/-- The only problematic column sizes are five and six. At both,
the required contacts can be paid directly by internal two-step walks. -/
theorem active_three_joint61 (D : Data G U)
    (lower : 24 * U.card ≤ ∑ u ∈ U, linkSum G u) (hn : n = 61)
    (hz : z ∉ U) (hd : (N G z).card = 9) :
    16 * (active G U z).card + 66 * (N G z ∩ U).card ≤
      84 + 4 * (rate61 G z * (N G z ∩ U).card +
      (∑ u ∈ active G U z, alpha61 G U u) + 4 * spill G U z + tariffPlus G U z) +
      contacts G U z + spill G U z + Q (N G z ∩ U).card := by
  have rate : rate61 G z = 24 := by unfold rate61; rw [hd]; decide
  rw [rate]
  have cap := active_three61_tight G D hz hd
  have high := upper61 G D lower hn
  have q := quad61 (N G z ∩ U).card
  have le : (active G U z).card + (N G z ∩ U).card ≤ U.card := by
    have sub := card_le_card (show active G U z ⊆ U \ N G z from filter_subset _ _)
    have id := card_sdiff_add_card_inter U (N G z)
    rw [inter_comm U] at id
    omega
  by_cases small : (N G z ∩ U).card ≤ 4
  · omega
  by_cases big : 7 ≤ (N G z ∩ U).card
  · omega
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
  have q' : ((N G z ∩ U).card = 5 ∧ Q (N G z ∩ U).card = 12) ∨
      ((N G z ∩ U).card = 6 ∧ Q (N G z ∩ U).card = 20) := by
    rcases (show (N G z ∩ U).card = 5 ∨ (N G z ∩ U).card = 6 by omega) with e|e
    · exact .inl ⟨e,by rw [e]; decide⟩
    exact .inr ⟨e,by rw [e]; decide⟩
  rcases q' with ⟨a,b⟩|⟨a,b⟩ <;> omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.active_three_joint61
