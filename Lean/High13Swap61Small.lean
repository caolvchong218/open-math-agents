import High13Swap61GlobalPlus
import High13ActiveBound61

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


lemma active_size_cut (U : Finset (Fin n)) (z : Fin n) :
    (active G U z).card + (N G z ∩ U).card ≤ U.card := by
  have h : active G U z ⊆ U \ N G z := filter_subset _ _
  have s := card_sdiff_add_card_inter U (N G z)
  rw [inter_comm] at s
  have := card_le_card h
  omega

theorem active_small_four (D : Data G U) (lower : 24 * U.card ≤ ∑ u ∈ U, linkSum G u)
    (hn : n = 61) (z : Fin n) (hd : (N G z).card ≤ 8) :
    4 * (active G U z).card + 16 * (N G z ∩ U).card ≤
      20 + rate61 G z * (N G z ∩ U).card + (∑ u ∈ active G U z, alpha61 G U u) +
        4 * spill G U z + tariffPlus G U z := by
  have bound := upper61 G D lower hn
  have size := active_size_cut G U z
  have cap := active_cap G D z
  by_cases small : (N G z ∩ U).card ≤ 5
  · have coeff : 4 * (13 - (N G z).card) + 12 ≤ rate61 G z := by
      unfold rate61
      split <;> omega
    have h := Nat.mul_le_mul_right (N G z ∩ U).card coeff
    rw [Nat.add_mul, Nat.mul_assoc] at h
    omega
  have coeff : 32 ≤ rate61 G z := by
    unfold rate61
    split <;> omega
  have := Nat.mul_le_mul_right (N G z ∩ U).card coeff
  omega

lemma walk_quadratic (D : Data G U) :
    18 * (∑ u ∈ U, outsideShort G U u) + (Uᶜ).card * (2 * U.card) +
      (∑ u ∈ U, squareCost G U u) + (∑ z ∈ Uᶜ, spill G U z) +
      (∑ z ∈ Uᶜ, contacts G U z) + (∑ z ∈ Uᶜ, Q (N G z ∩ U).card) ≤
    84 * U.card + 2 * (Uᶜ).card := by
  have deg (x : Fin n) := Nat.le_of_lt_succ (D.degree x)
  have h := Outside.Next.total G D.fail D.diam deg D.core
  have t := cut_eq G deg D.core
  have per (z : Fin n) (_hz : z ∈ Uᶜ) :
      singlesAt G U U z ≤ (12 - (N G z).card) * (N G z ∩ U).card + (N G z ∩ U).card := by
    have hi := singles_cap_raw G D.fail U U z
    rw [show 13 - (N G z).card = 12 - (N G z).card + 1 by have := deg z; omega,
        Nat.add_mul,one_mul] at hi
    exact hi
  have b := sum_le_sum per
  rw [sum_add_distrib] at b
  unfold over at h
  unfold spill
  omega

/-- Retaining the quadratic term of the two-step walk inequality
permits a weaker pointwise estimate while eliminating the same orders. -/
theorem global_order_joint (D : Data G U) (lower : 24 * U.card ≤ ∑ u ∈ U, linkSum G u)
    (hn : n = 61)
    (col : ∀ z ∉ U, 16 * (active G U z).card + 66 * (N G z ∩ U).card ≤
      84 + 4 * (rate61 G z * (N G z ∩ U).card + (∑ u ∈ active G U z, alpha61 G U u) +
        4 * spill G U z + tariffPlus G U z) + contacts G U z + spill G U z +
          Q (N G z ∩ U).card) :
    U.card ≤ 24 := by
  have a := sum_le_sum (s := Uᶜ) fun z hz => col z (mem_compl.mp hz)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at a
  have b := budget_plus G D lower hn
  have t := cut_eq G (fun x => Nat.le_of_lt_succ (D.degree x)) D.core
  have z : (Uᶜ).card + U.card = n := by simp
  have w := walk_quadratic G D
  by_contra! big
  have f := Nat.mul_le_mul_left (Uᶜ).card (show 50 ≤ 2*U.card by omega)
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.active_small_four
#print axioms E151Next.NearFlow.global_order_joint
