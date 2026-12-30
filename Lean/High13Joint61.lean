import High13ThreeJoint61
import High13Swap61Small
import High13OutsideFour
import High13Necessary61

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z : Fin n}

theorem column_joint61 (D : Data G U)
    (lower : 24 * U.card ≤ ∑ u ∈ U, linkSum G u) (hn : n = 61)
    (hz : z ∉ U) :
    16 * (active G U z).card + 66 * (N G z ∩ U).card ≤
      84 + 4 * (rate61 G z * (N G z ∩ U).card +
      (∑ u ∈ active G U z, alpha61 G U u) + 4 * spill G U z + tariffPlus G U z) +
      contacts G U z + spill G U z + Q (N G z ∩ U).card := by
  have q := quad61 (N G z ∩ U).card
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
  · exact active_three_joint61 G D lower hn hz hg
  have le := D.degree z
  have h := active_small_four G D lower hn z (by omega)
  omega

theorem upper24_61 (D : Data G U) (lower : 24 * U.card ≤ ∑ u ∈ U, linkSum G u)
    (hn : n = 61) : U.card ≤ 24 :=
  global_order_joint G D lower hn (fun _ hz => column_joint61 G D lower hn hz)

end E151Next.NearFlow

namespace E151Next
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open scoped Classical

theorem necessary61_tight {n : ℕ} (hn : n = 61) (original : SimpleGraph (Fin n))
    (counter : ¬ original.cliqueTransversalNumber ≤ n - Erdos151.H n) :
    ∃ (G : SimpleGraph (Fin n)) (U : Finset (Fin n)), NearFlow.Data G U ∧
      24 * U.card ≤ (∑ u ∈ U, linkSum G u) ∧ 19 ≤ U.card ∧ U.card ≤ 24 := by
  obtain ⟨G,U,D,lower,lo,_⟩ := necessary61 hn original counter
  exact ⟨G,U,D,lower,lo,NearFlow.upper24_61 G D lower hn⟩

end E151Next
#print axioms E151Next.NearFlow.upper24_61
#print axioms E151Next.necessary61_tight
