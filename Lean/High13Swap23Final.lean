import High13Swap23Pay
import High13Swap23Reverse
import High13Swap23Tax

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}



lemma cross_diff23 (U : Finset (Fin n)) :
    4 * (∑ z ∈ Uᶜ, (contacts G U z - (if (N G z).card = 12 then cross G U z else 0))) =
      4 * (∑ z ∈ Uᶜ, (contacts G U z - cross G U z)) +
      (∑ z ∈ Uᶜ, if (N G z).card = 12 then 0 else 4 * cross G U z) := by
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  have le : cross G U z ≤ contacts G U z := by
    unfold cross contacts
    rw [card_filter]
    apply sum_le_sum
    intro u hu
    split
    next non =>
      apply card_pos.mpr
      by_contra none
      exact non ⟨(memN G).mp (mem_inter.mp hu).1,
        fun y zy uy => none ⟨y,mem_filter.mpr ⟨(memN G).mpr uy,zy⟩⟩⟩
    exact Nat.zero_le _
  split <;> omega

set_option maxHeartbeats 1600000 in
theorem budget23 (D : Data G U) (hn : n = 61) (hm : U.card = 23)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) (row : RiskRowsBound G U) :
    (∑ z ∈ Uᶜ, rate61 G z * (N G z ∩ U).card) +
    (∑ z ∈ Uᶜ, ∑ u ∈ active G U z, price23 G U z u) +
    4 * (∑ z ∈ Uᶜ, spill G U z) + (∑ z ∈ Uᶜ, tariffPlus G U z) +
    4 * (∑ z ∈ Uᶜ, (contacts G U z - (if (N G z).card = 12 then cross G U z else 0))) +
    18 * (∑ u ∈ U, outsideShort G U u) ≤
      32 * U.card + 4 * (∑ z ∈ Uᶜ, (active G U z).card) := by
  have h := sum_le_sum (s := U) (fun _ hu => cost23 G D hn hm hu)
  have b := overflow_cost24 G D hn lower
  have a := active_mass23 G D row
  have t := cross_tax23 G D hn hm point
  rw [sum_add_distrib] at t
  have s := rate_sum61 G U
  have i := cut_incoming G U
  have dc := cross_diff G U
  unfold spend23 at h
  simp only [sum_add_distrib,← mul_sum] at h
  rw [spill_eq,cross_diff23]
  omega

theorem upper22_61 (D : Data G U) (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (hn : n = 61) (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) (row : RiskRowsBound G U)
    (col : U.card = 23 → ∀ z ∉ U, 4 * (active G U z).card + 18 * (N G z ∩ U).card ≤
      24 + rate61 G z * (N G z ∩ U).card + (∑ u ∈ active G U z, price23 G U z u) +
      4 * spill G U z + tariffPlus G U z +
      4 * (contacts G U z - (if (N G z).card = 12 then cross G U z else 0))) :
    U.card ≤ 22 := by
  have up := upper23_61 G D lower hn
  by_contra! big
  have hm : U.card = 23 := by omega
  have a := sum_le_sum (s := Uᶜ) fun _ hz => col hm _ (mem_compl.mp hz)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at a
  have b := budget23 G D hn hm lower point row
  have t := cut_eq G (fun x => Nat.le_of_lt_succ (D.degree x)) D.core
  have z : (Uᶜ).card + U.card = n := by simp
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.upper22_61
