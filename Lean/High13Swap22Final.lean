import High13Swap22Tax
import High13Swap22Pay

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}



lemma tariff_sum22 (U : Finset (Fin n)) :
    (∑ z ∈ Uᶜ, tariff22 G U z) = (∑ z ∈ Uᶜ, tariffPlus G U z) +
      2 * ∑ u ∈ U, (N G u ∩ Uᶜ).card * (if bareCore G U u = 1 then 1 else 0) := by
  unfold tariff22
  rw [sum_add_distrib,← mul_sum]
  simp only [card_filter]
  rw [reverse_edges G Uᶜ U (fun _ u => if bareCore G U u = 1 then 1 else 0)]
  simp only [sum_const,smul_eq_mul]

set_option maxHeartbeats 1600000 in
theorem budget22 (D : Data G U) (hn : n = 61) (hm : 21 ≤ U.card ∧ U.card ≤ 22)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) (row : HotBound22 G U) :
    (∑ z ∈ Uᶜ, rate61 G z * (N G z ∩ U).card) +
    (∑ z ∈ Uᶜ, ∑ u ∈ active G U z, price22 G U z u) +
    4 * (∑ z ∈ Uᶜ, spill G U z) + (∑ z ∈ Uᶜ, tariff22 G U z) +
    4 * (∑ z ∈ Uᶜ, (contacts G U z - (if (N G z).card = 12 then cross G U z else 0))) +
    16 * (∑ u ∈ U, outsideShort G U u) ≤
      32 * U.card + 4 * (∑ z ∈ Uᶜ, (active G U z).card) := by
  have h := sum_le_sum (s := U) (fun _ hu => cost22 G D hn hm hu)
  have b := overflow_cost24 G D hn lower
  have a := active_mass22 G D row
  have t := cross_tax22 G D hn hm point
  rw [sum_add_distrib] at t
  have s := rate_sum61 G U
  have i := cut_incoming G U
  have dc := cross_diff G U
  unfold spend22 at h
  simp only [sum_add_distrib,← mul_sum] at h
  rw [spill_eq,cross_diff23,tariff_sum22]
  omega


theorem reject_22 (D : Data G U) (hn : n = 61) (hm : U.card = 22)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) (row : HotBound22 G U)
    (col : ∀ z ∉ U, 4 * (active G U z).card + 16 * (N G z ∩ U).card ≤
      18 + rate61 G z * (N G z ∩ U).card + (∑ u ∈ active G U z, price22 G U z u) +
      4 * spill G U z + tariff22 G U z +
      4 * (contacts G U z - (if (N G z).card = 12 then cross G U z else 0))) : False := by
  have a := sum_le_sum (s := Uᶜ) fun _ hz => col _ (mem_compl.mp hz)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at a
  have b := budget22 G D hn (by omega) lower point row
  have t := cut_eq G (fun x => Nat.le_of_lt_succ (D.degree x)) D.core
  have z : (Uᶜ).card + U.card = n := by simp
  omega

theorem reject_21 (D : Data G U) (hn : n = 61) (hm : U.card = 21)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) (row : HotBound22 G U)
    (col : ∀ z ∉ U, 4 * (active G U z).card + 16 * (N G z ∩ U).card ≤
      16 + rate61 G z * (N G z ∩ U).card + (∑ u ∈ active G U z, price22 G U z u) +
      4 * spill G U z + tariff22 G U z +
      4 * (contacts G U z - (if (N G z).card = 12 then cross G U z else 0))) : False := by
  have a := sum_le_sum (s := Uᶜ) fun _ hz => col _ (mem_compl.mp hz)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at a
  have b := budget22 G D hn (by omega) lower point row
  have t := cut_eq G (fun x => Nat.le_of_lt_succ (D.degree x)) D.core
  have z : (Uᶜ).card + U.card = n := by simp
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.reject_22
#print axioms E151Next.NearFlow.reject_21
