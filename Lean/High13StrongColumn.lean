import High13Joint61

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z : Fin n}

/-- The correction is zero for a column with no mixed contacts.
A costly size-five or size-six degree-nine column has many contacts. -/
theorem strong_col (D : Data G U)
    (lower : 24 * U.card ≤ ∑ u ∈ U, linkSum G u) (hn : n = 61) (hz : z ∉ U) :
    4 * (active G U z).card + 16 * (N G z ∩ U).card ≤
      20 + rate61 G z * (N G z ∩ U).card +
      (∑ u ∈ active G U z, alpha61 G U u) + 4 * spill G U z + tariffPlus G U z +
      4 * (contacts G U z - cross G U z) := by
  by_cases hd : (N G z).card = 12
  · have h := active_full_four G D hz hd
    have rr : rate61 G z = 0 := by unfold rate61; rw [hd]; decide
    rw [rr, zero_mul]
    simp only [tariffPlus,hd,show (11:ℕ) ≤ 12 by decide,if_true]
    omega
  by_cases he : (N G z).card = 11
  · have h := active_one_four G D hz he
    have rr : rate61 G z = 8 := by unfold rate61; rw [he]; decide
    rw [rr]
    simp only [tariffPlus,he,le_refl,if_true,show (11:ℕ) ≠ 12 by decide,if_false]
    omega
  by_cases hf : (N G z).card = 10
  · have h := two_four61 G D hz hf
    have rr : rate61 G z = 16 := by unfold rate61; rw [hf]; decide
    rw [rr]
    omega
  by_cases hg : (N G z).card = 9
  · have rate : rate61 G z = 24 := by unfold rate61; rw [hg]; decide
    rw [rate]
    have cap := active_three61_tight G D hz hg
    have high := upper24_61 G D lower hn
    have le := active_size_cut G U z
    have xc : cross G U z ≤ (N G z ∩ U).card := card_filter_le _ _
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
    omega
  have le := D.degree z
  have h := active_small_four G D lower hn z (by omega)
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.strong_col
