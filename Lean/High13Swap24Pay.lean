import High13Swap24Tax
import High13StrongTriangle

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}



noncomputable def spend24 (U : Finset (Fin n)) (u : Fin n) :=
  source24 G U u + 4 * ((N G u ∩ Uᶜ).card * (bareCore G U u - 1)) + 16 * outsideShort G U u

set_option maxHeartbeats 1200000 in
lemma spend_high24 (D : Data G U) {u : Fin n} (hu : u ∈ U) (hi : 11 ≤ (N G u).card) :
    spend24 G U u ≤ 32 * (12 - (N G u).card) + 20 * ((links G U u).card - 8) +
      28 * gap G U u + 4 * bareCore G U u := by
  have hk := D.core.eight u hu
  have hd := D.degree u
  have hs := split_degree G U u
  have h := gap_card G U u
  have hb := bare_gap G U u
  have le : bareCore G U u ≤ 4 := by omega
  unfold spend24 source24
  rw [if_pos (show 10 ≤ (N G u).card by omega)]
  unfold source61 alpha61 outsideShort
  by_cases full : (N G u).card = 12 <;> simp only [full,if_true,if_false] <;>
    interval_cases bareCore G U u <;> norm_num <;> omega


lemma spend_low24 (D : Data G U) (hn : n = 61) (hm : U.card = 24)
    {u : Fin n} (hu : u ∈ U) (lo : ¬ 11 ≤ (N G u).card) :
    spend24 G U u + 12 * (N G u ∩ Uᶜ).card ≤
      80 + 16*((links G U u).card - 8) + support24 G U u := by
  by_cases poor : Poor G U u
  · have m := poor_support G D hn hm hu poor
    have old := spend_low_plus G D hu lo
    have ten : 10 ≤ (N G u).card := le_of_eq poor.1.symm
    unfold spend24 source24 support24
    rw [if_pos ten,if_pos poor]
    unfold spendPlus at old
    omega
  have hk := D.core.eight u hu
  have hs := split_degree G U u
  have h := gap_card G U u
  have hb := bare_gap G U u
  have src : source24 G U u = 0 := by
    by_cases ten : 10 ≤ (N G u).card
    · have b : bareCore G U u = 0 := Nat.eq_zero_of_not_pos fun pos => poor ⟨by omega,pos⟩
      simp [source24,source61,alpha61,b]
    simp [source24,ten]
  have one : bareCore G U u ≤ 1 := by
    by_contra! high
    exact poor ⟨by omega,by omega⟩
  unfold spend24 outsideShort
  rw [src,Nat.sub_eq_zero_of_le one,mul_zero]
  omega

lemma cost_high24 (D : Data G U) {u : Fin n} (hu : u ∈ U)
    (high : 11 ≤ (N G u).card) :
    4 * cutDef G U u + 4 * outerSpill G U u + spend24 G U u + charge24 G U u ≤
      2 * extraCost G U u + 4 * ((links G U u).card - 8) := by
  have costH := cost_high G D hu high
  have cutH := (cutDef_plus G D u).1
  have sp := spend_high24 G D hu high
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

theorem cost24 (D : Data G U) (hn : n = 61) (hm : U.card = 24) {u : Fin n} (hu : u ∈ U) :
    4 * cutDef G U u + 4 * outerSpill G U u + spend24 G U u + charge24 G U u ≤
      2 * extraCost G U u + 4 * ((links G U u).card - 8) +
        rebatePlus G U u + support24 G U u := by
  by_cases high : 11 ≤ (N G u).card
  · have := cost_high24 G D hu high
    omega
  have cutL := (cutDef_plus G D u).2
  have sp := spend_low24 G D hn hm hu high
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
#print axioms E151Next.NearFlow.cost24
