import High13Swap21Mass
import High13Swap22Final

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}



lemma hot21_implies22 (row : HotBound21 G U) : HotBound22 G U := by
  intro u hu d b
  apply row u hu d
  exact b.elim (fun two => Or.inr two) (fun mark => Or.inl mark.2)

set_option maxHeartbeats 1600000 in
lemma short_zero21 (D : Data G U) (hn : n = 61) (hm : U.card = 21)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) (row : HotBound21 G U)
    (col : ∀ z ∉ U, Column21 G U z) :
    (∑ u ∈ U, outsideShort G U u) = 0 := by
  have deg (x : Fin n) := Nat.le_of_lt_succ (D.degree x)
  have ext : (Uᶜ).card = 40 := by rw [card_compl,Fintype.card_fin]; omega
  have walk := Next.total G D.fail D.diam deg D.core
  rw [ext,hm] at walk
  have cut := cut_eq G deg D.core
  have local' (z : Fin n) (hz : z ∈ Uᶜ) :
      10 * (active G U z).card + 36 * (N G z ∩ U).card ≤
        38 + 2 * weight21 G U z + 2 * spill G U z + 2 * contacts G U z +
        2 * Q (N G z ∩ U).card + 2 * ((12 - (N G z).card) * (N G z ∩ U).card) +
        tax21 G U z := col z (mem_compl.mp hz)
  have sum := sum_le_sum (s := Uᶜ) local'
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at sum
  have spent : (∑ z ∈ Uᶜ, weight21 G U z) + 16 * (∑ u ∈ U, outsideShort G U u) ≤
      32 * U.card + 4 * (∑ z ∈ Uᶜ, (active G U z).card) := by
    unfold weight21
    simp only [sum_add_distrib,← mul_sum]
    exact budget22 G D hn (by omega) lower point (hot21_implies22 G row)
  have add := swap_arrows21 G D row
  change 17*_ + _ + (∑ z ∈ Uᶜ, spill G U z) + _ + _ + _ + _ ≤ _ at walk
  omega

theorem reject21_combined (D : Data G U) (hn : n = 61) (hm : U.card = 21)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) (row : HotBound21 G U)
    (col : ∀ z ∉ U, Column21 G U z)
    (clean : (∀ u ∈ U, bareCore G U u = 0) → ∀ z ∉ U, Clean21 G U z) : False := by
  have zero := short_zero21 G D hn hm lower point row col
  have bare (u : Fin n) (hu : u ∈ U) : bareCore G U u = 0 := by
    have small := single_le_sum (f := outsideShort G U) (fun _ _ => Nat.zero_le _) hu
    have := D.degree u
    have := D.core.eight u hu
    have := bare_gap G U u
    have := gap_card G U u
    have := split_degree G U u
    rw [zero] at small
    unfold outsideShort at small
    omega
  apply reject_21 G D hn hm lower point (hot21_implies22 G row)
  intro z hz
  simpa only [Clean21,weight21,Nat.add_assoc] using clean bare z hz

end E151Next.NearFlow
#print axioms E151Next.NearFlow.reject21_combined
