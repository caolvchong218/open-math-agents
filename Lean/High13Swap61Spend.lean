import High13Swap61In
import High13SwapGlobalSpend

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


noncomputable def source61 (U : Finset (Fin n)) (u : Fin n) :=
  ((links G U u).card * (if (N G u).card = 12 then 1 else 2)) * alpha61 G U u

noncomputable def spend61 (U : Finset (Fin n)) (u : Fin n) :=
  source61 G U u + 2 * ((N G u ∩ Uᶜ).card * mass G U u) + 12 * outsideShort G U u

set_option maxHeartbeats 1200000 in
lemma spend_high61 (D : Data G U) {u : Fin n} (hu : u ∈ U) (hi : 11 ≤ (N G u).card) :
    spend61 G U u ≤ 32 * (12 - (N G u).card) + 16 * ((links G U u).card - 8) +
      28 * gap G U u := by
  have hk := D.core.eight u hu
  have hd := D.degree u
  have hs := split_degree G U u
  have h := gap_card G U u
  have hb := bare_gap G U u
  have le : bareCore G U u ≤ 4 := by omega
  unfold spend61 source61 alpha61 mass outsideShort
  by_cases full : (N G u).card = 12 <;> simp only [full,if_true,if_false] <;>
    interval_cases bareCore G U u <;> norm_num <;> omega

lemma spend_low61 (D : Data G U) {u : Fin n} (hu : u ∈ U) (lo : ¬ 11 ≤ (N G u).card) :
    spend61 G U u + 12 * (N G u ∩ Uᶜ).card ≤ 80 + 16*((links G U u).card - 8) := by
  have hk := D.core.eight u hu
  have hs := split_degree G U u
  have h := gap_card G U u
  have hb := bare_gap G U u
  have le : bareCore G U u ≤ 2 := by omega
  have small : (N G u).card ≠ 12 := by omega
  unfold spend61 source61 alpha61 mass outsideShort
  rw [if_neg small]
  interval_cases bareCore G U u <;> norm_num <;> omega

lemma cost_high61 (D : Data G U) {u : Fin n} (hu : u ∈ U)
    (high : 11 ≤ (N G u).card) :
    4 * cutDef G U u + 4 * outerSpill G U u + spend61 G U u +
      4 * insideDef G U u + 2 * (∑ v ∈ N G u ∩ U, (triangleDegree G v - 8)) ≤
        2 * extraCost G U u := by
  have costH := cost_high G D hu high
  have cutH := (cutDef_le61 G D u).1
  have sp := spend_high61 G D hu high
  have sh := spill_high G D hu
  have t := triangle_lower G D.core u
  have e := extra_le G u
  have d := D.degree u
  unfold gap at sp sh
  unfold deficit at cutH
  unfold extraCost
  by_cases full : (N G u).card = 12
  · rw [if_pos full] at costH
    omega
  have near : (N G u).card = 11 := by omega
  rw [if_neg full] at costH
  rw [if_pos near]
  omega

lemma cost_low61 (D : Data G U) (hn : n = 61) {u : Fin n} (hu : u ∈ U)
    (low : ¬ 11 ≤ (N G u).card) :
    4 * cutDef G U u + 4 * outerSpill G U u + spend61 G U u +
      12 * (N G u ∩ Uᶜ).card ≤ 2 * extraCost G U u + 4 * added61 G U u := by
  have cutL := (cutDef_le61 G D u).2
  have sp := spend_low61 G D hu low
  have sl := low_spill G hu
  have adj : 2 ≤ adjusted G u := by
    unfold adjusted
    split <;> omega
  have prod := Nat.mul_le_mul (D.core.eight u hu) adj
  have eq := cost_eq G U u
  simp only [penalty,low,if_false] at eq
  have h := (incoming G D u).2
  unfold extraCost
  omega

noncomputable def shared61 (U : Finset (Fin n)) (u : Fin n) :=
  if 11 ≤ (N G u).card then insideDef G U u else 0

noncomputable def charge61 (U : Finset (Fin n)) (u : Fin n) :=
  if 11 ≤ (N G u).card then
    3 * insideDef G U u + 2 * (∑ v ∈ N G u ∩ U, (triangleDegree G v - 8))
  else 12 * (N G u ∩ Uᶜ).card

noncomputable def rebate61 (U : Finset (Fin n)) (u : Fin n) :=
  if 11 ≤ (N G u).card then 0 else 4 * added61 G U u

theorem cost61 (D : Data G U) (hn : n = 61) {u : Fin n} (hu : u ∈ U) :
    4 * cutDef G U u + 4 * outerSpill G U u + spend61 G U u +
      shared61 G U u + charge61 G U u ≤ 2 * extraCost G U u + rebate61 G U u := by
  unfold shared61 charge61 rebate61
  by_cases hi : 11 ≤ (N G u).card
  · simp only [hi,if_true]
    have := cost_high61 G D hu hi
    omega
  simp only [hi,if_false,add_zero]
  exact cost_low61 G D hn hu hi

end E151Next.NearFlow
#print axioms E151Next.NearFlow.cost61
