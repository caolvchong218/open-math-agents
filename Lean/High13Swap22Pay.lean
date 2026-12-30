import High13Swap22Base
import High13Swap22Mass
import High13StrongTriangle

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}



noncomputable def spend22 (U : Finset (Fin n)) (u : Fin n) :=
  claim22 G U u + 4 * ((N G u ∩ Uᶜ).card * (bareCore G U u - 1)) + 16 * outsideShort G U u +
  2 * ((N G u ∩ Uᶜ).card * (if bareCore G U u = 1 then 1 else 0))

set_option maxHeartbeats 3000000 in
lemma spend_high22 (D : Data G U) (hn : n = 61) (hm : 21 ≤ U.card ∧ U.card ≤ 22)
    {u : Fin n} (hu : u ∈ U) (hi : 11 ≤ (N G u).card) :
    spend22 G U u ≤ 32 * (12 - (N G u).card) + 20 * ((links G U u).card - 8) +
      28 * gap G U u + 4 * bareCore G U u + support23 G U u := by
  have hk := D.core.eight u hu
  have hd := D.degree u
  have hs := split_degree G U u
  have h := gap_card G U u
  have hb := bare_gap G U u
  have le : bareCore G U u ≤ 4 := by omega
  have bill := links_bill22 G D hn hm hu
  unfold outsideShort at bill
  unfold spend22 claim22 support23 Marked Poor fee23 source24 source61 alpha61 outsideShort
  interval_cases (N G u).card <;> interval_cases bareCore G U u <;> norm_num <;> (first | omega | (split_ifs <;> omega))

set_option maxHeartbeats 3000000 in
lemma spend_low22 (D : Data G U) (hn : n = 61) (hm : 21 ≤ U.card ∧ U.card ≤ 22)
    {u : Fin n} (hu : u ∈ U) (lo : ¬ 11 ≤ (N G u).card) :
    spend22 G U u + 12 * (N G u ∩ Uᶜ).card ≤
      80 + 20*((links G U u).card - 8) + support23 G U u := by
  have hk := D.core.eight u hu
  have hs := split_degree G U u
  have h := gap_card G U u
  have hb := bare_gap G U u
  have le : bareCore G U u ≤ 2 := by omega
  have hd : 8 ≤ (N G u).card := by omega
  have ten : (N G u).card ≤ 10 := by omega
  have bill := links_bill22 G D hn hm hu
  unfold outsideShort at bill
  unfold spend22 claim22 support23 Marked Poor fee23 source24 source61 alpha61 outsideShort
  interval_cases (N G u).card <;> interval_cases bareCore G U u <;> norm_num <;> (first | omega | (split_ifs <;> omega))

lemma cost_high22 (D : Data G U) (hn : n = 61) (hm : 21 ≤ U.card ∧ U.card ≤ 22) {u : Fin n} (hu : u ∈ U)
    (high : 11 ≤ (N G u).card) :
    4 * cutDef G U u + 4 * outerSpill G U u + spend22 G U u + charge24 G U u ≤
      2 * extraCost G U u + 4 * ((links G U u).card - 8) + support23 G U u := by
  have costH := cost_high G D hu high
  have cutH := (cutDef_plus G D u).1
  have sp := spend_high22 G D hn hm hu high
  have st := strong_triangle G D hu
  have e := extra_le G u
  have d := D.degree u
  unfold deficit at cutH
  unfold extraCost charge24
  rw [if_pos high]
  by_cases full : (N G u).card = 12
  · rw [if_pos full] at costH
    omega
  have near : (N G u).card = 11 := by omega
  rw [if_neg full] at costH
  rw [if_pos near]
  omega

theorem cost22 (D : Data G U) (hn : n = 61) (hm : 21 ≤ U.card ∧ U.card ≤ 22) {u : Fin n} (hu : u ∈ U) :
    4 * cutDef G U u + 4 * outerSpill G U u + spend22 G U u + charge24 G U u ≤
      2 * extraCost G U u + 4 * ((links G U u).card - 8) +
        rebatePlus G U u + support23 G U u := by
  by_cases high : 11 ≤ (N G u).card
  · have := cost_high22 G D hn hm hu high
    omega
  have cutL := (cutDef_plus G D u).2
  have sp := spend_low22 G D hn hm hu high
  have sl := low_spill G hu
  have adj : 2 ≤ adjusted G u := by
    unfold adjusted
    split <;> omega
  have prod := Nat.mul_le_mul (D.core.eight u hu) adj
  have eq := cost_eq G U u
  simp only [penalty,high,if_false] at eq
  have h := (incoming G D u).2
  unfold extraCost charge24 rebatePlus
  simp only [high,if_false]
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.cost22
