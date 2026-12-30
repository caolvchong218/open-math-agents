import High13Swap61TaxPlus
import High13OutsideNext

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


lemma walk_refined (D : Data G U) :
    16 * (∑ u ∈ U, outsideShort G U u) + (Uᶜ).card * (2 * U.card) +
      (∑ u ∈ U, squareCost G U u) + (∑ z ∈ Uᶜ, spill G U z) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ 76 * U.card + 6 * (Uᶜ).card := by
  have deg (x : Fin n) := Nat.le_of_lt_succ (D.degree x)
  have h := Outside.Next.total G D.fail D.diam deg D.core
  have t := cut_eq G deg D.core
  have per (z : Fin n) (_hz : z ∈ Uᶜ) :
      singlesAt G U U z + (N G z ∩ U).card ≤
        (12 - (N G z).card) * (N G z ∩ U).card + Q (N G z ∩ U).card + 4 := by
    have hi := singles_cap_raw G D.fail U U z
    rw [show 13 - (N G z).card = 12 - (N G z).card + 1 by have := deg z; omega,
        Nat.add_mul,one_mul] at hi
    have quad (k : ℕ) : 2*k ≤ Q k + 4 := by
      rcases le_or_gt k 2 with le|lt
      · omega
      have eq := Q_eq k
      nlinarith
    have q := quad (N G z ∩ U).card
    unfold singlesAt slot
    omega
  have b := sum_le_sum per
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at b
  unfold over at h
  unfold spill
  omega

/-- The cut estimate before applying any lower bound for individual
exterior columns. Costs are expressed in quarter units. -/
theorem budget_plus (D : Data G U) (lower : 24 * U.card ≤ ∑ u ∈ U, linkSum G u)
    (hn : n = 61) :
    (∑ z ∈ Uᶜ, rate61 G z * (N G z ∩ U).card) +
    (∑ z ∈ Uᶜ, ∑ u ∈ active G U z, alpha61 G U u) +
    4 * (∑ z ∈ Uᶜ, spill G U z) + (∑ z ∈ Uᶜ, tariffPlus G U z) +
    12 * (∑ u ∈ U, outsideShort G U u) ≤
      32 * U.card + 4 * (∑ z ∈ Uᶜ, (active G U z).card) := by
  have h := sum_le_sum (s := U) (fun _ hu => costPlus G D hn hu)
  have b : (∑ u ∈ U, extraCost G U u) ≤ 16 * U.card := by
    have eq : 8 * (63 - n) = 16 := by omega
    exact (overflow_cost G D lower).trans_eq (congrArg (· * U.card) eq)
  have a := active_mass61 G D
  have t := cross_tax_plus G D hn
  have s := rate_sum61 G U
  have i := cut_incoming G U
  unfold spendPlus at h
  simp only [sum_add_distrib,← mul_sum] at h
  rw [spill_eq]
  omega

theorem global_order_plus (D : Data G U) (lower : 24 * U.card ≤ ∑ u ∈ U, linkSum G u)
    (hn : n = 61)
    (col : ∀ z ∉ U, 4 * (active G U z).card + 16 * (N G z ∩ U).card ≤
      20 + rate61 G z * (N G z ∩ U).card + (∑ u ∈ active G U z, alpha61 G U u) +
        4 * spill G U z + tariffPlus G U z) : U.card ≤ 24 := by
  have a := sum_le_sum (s := Uᶜ) fun z hz => col z (mem_compl.mp hz)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at a
  have b := budget_plus G D lower hn
  have t := sum_congr (s₁ := U) rfl (fun _ hu =>
    outside_four G (fun x => Nat.le_of_lt_succ (D.degree x)) D.core hu)
  rw [sum_add_distrib,edge_sum,sum_const,smul_eq_mul] at t
  have z : (Uᶜ).card + U.card = n := by simp
  have w := walk_refined G D
  by_contra! big
  have f := Nat.mul_le_mul_left (Uᶜ).card (show 50 ≤ 2*U.card by omega)
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.global_order_plus
