import High13Swap61Mass
import High13Swap61Tax
import High13OutsideOverflow

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


lemma rate_sum61 (U : Finset (Fin n)) :
    (∑ z ∈ Uᶜ, rate61 G z * (N G z ∩ U).card) +
    (∑ z ∈ Uᶜ, discount61 G z * (N G z ∩ U).card) =
      8 * (∑ z ∈ Uᶜ, (12 - (N G z).card) * (N G z ∩ U).card) := by
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro z _
  have eq : rate61 G z + discount61 G z = 8 * (12 - (N G z).card) := by
    unfold rate61 discount61
    split <;> omega
  rw [← Nat.add_mul,eq,Nat.mul_assoc]

/-- The cut estimate before applying any lower bound for individual
exterior columns. Costs are expressed in quarter units. -/
theorem budget61 (D : Data G U) (lower : 24 * U.card ≤ ∑ u ∈ U, linkSum G u)
    (hn : n = 61) :
    (∑ z ∈ Uᶜ, rate61 G z * (N G z ∩ U).card) +
    (∑ z ∈ Uᶜ, ∑ u ∈ active G U z, alpha61 G U u) +
    4 * (∑ z ∈ Uᶜ, spill G U z) + (∑ z ∈ Uᶜ, tariff61 G U z) +
    12 * (∑ u ∈ U, outsideShort G U u) ≤
      32 * U.card + 4 * (∑ z ∈ Uᶜ, (active G U z).card) := by
  have h := sum_le_sum (s := U) (fun _ hu => cost61 G D hn hu)
  have b : (∑ u ∈ U, extraCost G U u) ≤ 16 * U.card := by
    have eq : 8 * (63 - n) = 16 := by omega
    exact (overflow_cost G D lower).trans_eq (congrArg (· * U.card) eq)
  have a := active_mass61 G D
  have t := cross_tax61 G D hn
  have s := rate_sum61 G U
  have i := cut_incoming G U
  unfold spend61 at h
  simp only [sum_add_distrib,← mul_sum] at h
  rw [spill_eq]
  omega

theorem global_order61 (D : Data G U) (lower : 24 * U.card ≤ ∑ u ∈ U, linkSum G u)
    (hn : n = 61)
    (col : ∀ z ∉ U, 4 * (active G U z).card + 12 * (N G z ∩ U).card ≤
      12 + rate61 G z * (N G z ∩ U).card + (∑ u ∈ active G U z, alpha61 G U u) +
        4 * spill G U z + tariff61 G U z) : U.card ≤ 26 := by
  have a := sum_le_sum (s := Uᶜ) fun z hz => col z (mem_compl.mp hz)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at a
  have b := budget61 G D lower hn
  have t := sum_congr (s₁ := U) rfl (fun _ hu =>
    outside_four G (fun x => Nat.le_of_lt_succ (D.degree x)) D.core hu)
  rw [sum_add_distrib,edge_sum,sum_const,smul_eq_mul] at t
  have z : (Uᶜ).card + U.card = n := by simp
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.global_order61
