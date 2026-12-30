import High13ActiveGreedy
import High13OutsideGlobal

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z : Fin n}

lemma full_empty (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 12) :
    (active G U z).card = 0 := by
  have h := card_le_card (into_pool G (Subset.refl (active G U z)))
  rw [pool_card,singles_zero_local G D.fail hz (active_sub G)
    (fun _ h => active_clean G h) hd] at h
  exact Nat.eq_zero_of_le_zero h

/-- A single inequality for every exterior degree. The full-degree
case uses the costs of mixed and bare columns. At degree ten we charge
a weighted independent set in the graph of bare core edges. -/
theorem active_bound (D : Data G U) (hz : z ∉ U) :
    6*(active G U z).card + 12*(N G z ∩ U).card ≤
      12 + 12*(12-(N G z).card)*(N G z ∩ U).card +
      (∑ u ∈ active G U z, mass G U u) +
      6*spill G U z + 12*cross G U z + 4*rough G U z := by
  by_cases full : (N G z).card = 12
  · have h : 9*(N G z ∩ U).card ≤
        12 + rough G U z + 9*cross G U z + spill G U z :=
      Outside.Global.full_bound G D.fail D.core hz full
    rw [full_empty G D hz full]
    omega
  by_cases one : (N G z).card = 11
  · have hi := active_one G D hz one
    rw [one]
    omega
  by_cases two : (N G z).card = 10
  · have hi := active_two G D hz two
    have cap := active_cap G D z
    rw [two] at cap ⊢
    omega
  have le := D.degree z
  have gap : 13 - (N G z).card = (12 - (N G z).card) + 1 := by omega
  have lo := Nat.mul_le_mul_right (N G z ∩ U).card
    (show 3 ≤ 12 - (N G z).card by omega)
  have cap := active_cap G D z
  rw [gap,Nat.add_mul,one_mul] at cap
  rw [Nat.mul_assoc 12]
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.active_bound
