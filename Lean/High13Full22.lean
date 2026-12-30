import High13Hot22
import High13LowColumn23
import High13OutsideHigh

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open E151Next.Outside.Global
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z h k : Fin n}


lemma price_low22 (U : Finset (Fin n)) (z x : Fin n) (hd : (N G z).card ≤ 10) :
    price23 G U z x ≤ price22 G U z x := by
  have good : ¬ Risk G U z := fun h => (by have := h.1; omega)
  unfold price23 price22 light61 alpha61
  simp only [good,not_false_eq_true,and_true]
  by_cases full : (N G x).card = 12 <;> simp only [full,if_true,if_false,and_true,and_false] <;> split_ifs <;> omega

theorem low22 (D : Data G U) (hn : n = 61)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (hz : z ∉ U) (hd : (N G z).card ≤ 10) :
    4 * (active G U z).card + 16 * (N G z ∩ U).card ≤
      18 + rate61 G z * (N G z ∩ U).card + (∑ u ∈ active G U z, price22 G U z u) +
        4 * spill G U z + tariff22 G U z + 4 * contacts G U z := by
  have prices := sum_le_sum (s := active G U z) (fun u _ => price_low22 G U z u hd)
  unfold tariff22
  by_cases big : 3 ≤ (N G z ∩ U).card
  · have old := low_column23 G D hn lower hz hd
    rw [if_neg (show (N G z).card ≠ 12 by omega),Nat.sub_zero] at old
    omega
  have cap := active_cap G D z
  by_cases ten : (N G z).card = 10
  · have rate : rate61 G z = 16 := by unfold rate61; rw [ten]; decide
    rw [rate]
    rw [ten] at cap
    have small := active_two16 G D hz ten
    have light := sum_le_sum (s := active G U z) fun u _ => price_light23 G U z u
    omega
  have slope : 4 * (13 - (N G z).card) + 16 ≤ rate61 G z + 8 := by
    unfold rate61
    split <;> omega
  have h := Nat.mul_le_mul_right (N G z ∩ U).card slope
  rw [Nat.add_mul,Nat.mul_assoc,Nat.add_mul] at h
  omega

theorem full22 (D : Data G U) (hz : z ∉ U)
    (hd : (N G z).card = 12) :
    4*(active G U z).card + 16*(N G z ∩ U).card ≤ 18 + 4*spill G U z +
      16*cross G U z + 4*(∑ x ∈ N G z ∩ U, (bareCore G U x - 1)) +
      4*(contacts G U z - cross G U z) := by
  have rev := Outside.full_bound G (d := 12) D.fail (U := sites G U z)
    (fun h => hz (site_core G h)) hd (S := columns G U z) sdiff_subset (discardable G U z)
  have eq : sites G U z \ N G z = sites G U z := by
    ext x
    exact mem_sdiff.trans ⟨fun h => h.1,fun h => ⟨h,site_out G h⟩⟩
  rw [eq] at rev
  have h := active_pressure G D.core rev
  have lc : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card :=
    labels_card G U z
  have sc := columns_card G U z
  have disc := rough_plus G U z
  rw [full_empty G D hz hd]
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.low22
#print axioms E151Next.NearFlow.full22
