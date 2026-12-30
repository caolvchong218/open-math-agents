import High13Active61
import High13Swap61Global
import High13OutsideEdge

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z : Fin n}

theorem active_bound61 (D : Data G U) (hz : z ∉ U) :
    4 * (active G U z).card + 12 * (N G z ∩ U).card ≤
      12 + rate61 G z * (N G z ∩ U).card +
      (∑ u ∈ active G U z, alpha61 G U u) + 4 * spill G U z + tariff61 G U z := by
  by_cases full : (N G z).card = 12
  · have h := active_full61 G D hz full
    simp only [rate61,tariff61,full,show (12:ℕ) ≠ 7 by decide,if_false,
      show (11:ℕ) ≤ 12 by decide,if_true]
    omega
  by_cases one : (N G z).card = 11
  · have h := active_one61 G D hz one
    simp only [rate61,tariff61,one,show (11:ℕ) ≠ 7 by decide,if_false,le_refl,if_true]
    omega
  by_cases two : (N G z).card = 10
  · have h := active_two61 G D hz two
    have rate : rate61 G z = 16 := by unfold rate61; rw [two]; decide
    rw [rate]
    omega
  by_cases three : (N G z).card = 9
  · have h := active_three61 G D hz three
    have rate : rate61 G z = 24 := by unfold rate61; rw [three]; decide
    rw [rate]
    omega
  have coeff : 4 * (13 - (N G z).card) + 12 ≤ rate61 G z := by
    have le := D.degree z
    unfold rate61
    split <;> omega
  have bound := Nat.mul_le_mul_right (N G z ∩ U).card coeff
  rw [Nat.add_mul, Nat.mul_assoc] at bound
  have cap := active_cap G D z
  omega

theorem upper61 (D : Data G U) (lower : 24 * U.card ≤ ∑ u ∈ U, linkSum G u)
    (hn : n = 61) : U.card ≤ 26 :=
  global_order61 G D lower hn (fun _ hz => active_bound61 G D hz)

end E151Next.NearFlow
#print axioms E151Next.NearFlow.upper61
#print axioms E151Next.NearFlow.active_bound61
