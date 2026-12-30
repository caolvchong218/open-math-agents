import High13SwapGlobalSpill
import High13SwapGlobalIn

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


noncomputable def spend (U : Finset (Fin n)) (u : Fin n) :=
  ((links G U u).card * (13 - (N G u).card)) * mass G U u +
    4 * ((N G u ∩ Uᶜ).card * bareCore G U u) + 12 * outsideShort G U u

lemma bare_gap (U : Finset (Fin n)) (u : Fin n) : bareCore G U u ≤ gap G U u := by
  apply card_le_card
  intro y hy
  obtain ⟨yn,b⟩ := mem_filter.mp hy
  refine mem_sdiff.mpr ⟨yn,?_⟩
  intro h
  obtain ⟨w,hw,yw⟩ := (mem_filter.mp h).2
  exact b.2 w (mem_filter.mp hw).2 yw

lemma spend_high (D : Data G U) {u : Fin n} (hu : u ∈ U) (hi : 11 ≤ (N G u).card) :
    spend G U u ≤ 48 * (12 - (N G u).card) + 24 * ((links G U u).card - 8) +
      42 * gap G U u := by
  have hk := D.core.eight u hu
  have hd := D.degree u
  have hs := split_degree G U u
  have h := gap_card G U u
  have hb := bare_gap G U u
  have hm : mass G U u ≤ gap G U u := by unfold mass; split <;> omega
  have r : (N G u ∩ Uᶜ).card ≤ 4 := by omega
  have prod := Nat.mul_le_mul r hb
  have kk : (links G U u).card ≤ 12 := by omega
  unfold spend outsideShort
  by_cases full : (N G u).card = 12
  · have step := Nat.mul_le_mul (Nat.mul_le_mul_right (13 - (N G u).card) kk) hm
    rw [full] at step ⊢
    norm_num at step ⊢
    omega
  have near : (N G u).card = 11 := by omega
  have step := Nat.mul_le_mul (Nat.mul_le_mul_right (13 - (N G u).card) kk) hm
  rw [near] at step ⊢
  norm_num at step ⊢
  omega

lemma spend_low (D : Data G U) {u : Fin n} (hu : u ∈ U) (lo : ¬ 11 ≤ (N G u).card) :
    spend G U u + 12 * cross G Uᶜ u + 24 * (N G u ∩ Uᶜ).card ≤ 108 := by
  have hk := D.core.eight u hu
  have hs := split_degree G U u
  have h := gap_card G U u
  have hb := bare_gap G U u
  have cp : cross G Uᶜ u ≤ (N G u ∩ Uᶜ).card := card_le_card (filter_subset _ _)
  unfold spend mass outsideShort
  split
  · next small =>
    have bp := Nat.mul_le_mul_left (N G u ∩ Uᶜ).card
      (show bareCore G U u ≤ 1 by omega)
    rw [mul_zero]
    omega
  have b : bareCore G U u = 2 := by omega
  have r : (N G u ∩ Uᶜ).card = 0 := by omega
  have d : (N G u).card = 10 := by omega
  have l : (links G U u).card = 8 := by omega
  rw [b,r,d,l]
  omega

lemma cost_high_global (D : Data G U) (hn : n = 62) {u : Fin n} (hu : u ∈ U)
    (high : 11 ≤ (N G u).card) :
    6 * cutDef G U u + 6 * outerSpill G U u + spend G U u +
      3 * (2 * insideDef G U u + (∑ v ∈ N G u ∩ U, (triangleDegree G v - 8))) ≤
        3 * extraCost G U u := by
  have costH := cost_high G D hu high
  have cutH := (cutDef_le G D hn u).1
  have sp := spend_high G D hu high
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

lemma cost_low_global (D : Data G U) (hn : n = 62) {u : Fin n} (hu : u ∈ U)
    (low : ¬ 11 ≤ (N G u).card) :
    6 * cutDef G U u + 6 * outerSpill G U u + spend G U u +
      3 * (4 * cross G Uᶜ u) ≤ 3 * extraCost G U u := by
  have cutL := (cutDef_le G D hn u).2
  have sp := spend_low G D hu low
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

theorem cost_global (D : Data G U) (hn : n = 62) {u : Fin n} (hu : u ∈ U) :
    6 * cutDef G U u + 6 * outerSpill G U u + spend G U u +
      3 * (if 11 ≤ (N G u).card then
        2 * insideDef G U u + (∑ v ∈ N G u ∩ U, (triangleDegree G v - 8))
        else 4 * cross G Uᶜ u) ≤ 3 * extraCost G U u := by
  split
  · next h => exact cost_high_global G D hn hu h
  next h => exact cost_low_global G D hn hu h

end E151Next.NearFlow
#print axioms E151Next.NearFlow.cost_global
