import High13SwapGlobalSpend
import High13OutsideTax
import High13OutsideOverflow
import High13ActiveMass
import High13ActiveBound

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


lemma rough_sum (U : Finset (Fin n)) :
    (∑ z ∈ Uᶜ, rough G U z) = ∑ u ∈ U, (N G u ∩ Uᶜ).card * bareCore G U u := by
  unfold rough
  rw [reverse_edges G Uᶜ U (fun _ u => bareCore G U u)]
  simp only [sum_const,smul_eq_mul]

lemma active_global (D : Data G U) :
    6 * (∑ z ∈ Uᶜ, (active G U z).card) + 12 * (∑ z ∈ Uᶜ, (N G z ∩ U).card) ≤
      12 * (Uᶜ).card + 12 * (∑ z ∈ Uᶜ, (12 - (N G z).card) * (N G z ∩ U).card) +
      (∑ z ∈ Uᶜ, ∑ u ∈ active G U z, mass G U u) + 6 * (∑ z ∈ Uᶜ, spill G U z) +
      12 * (∑ z ∈ Uᶜ, cross G U z) + 4 * (∑ z ∈ Uᶜ, rough G U z) := by
  have h := sum_le_sum (s := Uᶜ) fun _ hz => active_bound G D (mem_compl.mp hz)
  simp only [Nat.mul_assoc 12,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at h
  omega

/-- Exterior incidence payments. The degree deficits enter once per
actual exterior edge. The mass and roughness corrections are both
returned to their original core vertices before applying the budget. -/
lemma sum_global (D : Data G U) (lower : 24 * U.card ≤ ∑ u ∈ U, linkSum G u)
    (hn : n = 62) :
    6 * (∑ u ∈ U, cutDef G U u) + 6 * (∑ z ∈ Uᶜ, spill G U z) +
      (∑ z ∈ Uᶜ, ∑ u ∈ active G U z, mass G U u) + 4 * (∑ z ∈ Uᶜ, rough G U z) +
      12 * (∑ u ∈ U, outsideShort G U u) + 12 * (∑ z ∈ Uᶜ, cross G U z) ≤ 24 * U.card := by
  have h := sum_le_sum (s := U) (fun _ hu => cost_global G D hn hu)
  have b : (∑ u ∈ U, extraCost G U u) ≤ 8 * U.card := by
    have eq : 8 * (63 - n) = 8 := by omega
    exact (overflow_cost G D lower).trans_eq (congrArg (· * U.card) eq)
  have a := active_mass G D
  have t := cross_tax G D
  unfold spend at h
  simp only [sum_add_distrib,← mul_sum] at h
  rw [rough_sum,spill_eq]
  omega

/-- At order 62, a dense obstructed support contains at most 20
vertices. This estimate is independent of its initial size. -/
theorem global_order (D : Data G U) (lower : 24 * U.card ≤ ∑ u ∈ U, linkSum G u)
    (hn : n = 62) : U.card ≤ 20 := by
  have a := active_global G D
  have b := sum_global G D lower hn
  have i := cut_incoming G U
  have t := sum_congr (s₁ := U) rfl (fun _ hu =>
    outside_four G (fun x => Nat.le_of_lt_succ (D.degree x)) D.core hu)
  rw [sum_add_distrib,edge_sum,sum_const,smul_eq_mul] at t
  have z : (Uᶜ).card + U.card = n := by
    simpa using card_compl_add_card U
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.global_order
