import High14Upper74EveryBudget
import High14Upper74EveryColumn
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Joint
namespace Every
open Trim

set_option maxHeartbeats 1500000 in
theorem regular (D : Frontier14.Data G U) (W : NearFlow.Witness22 G U)
    (hn : n = 74) (hm : U.card = 24)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) :
    (∀ u ∈ U, Regular G U u) ∧
    (∀ z ∉ U, cross G U z = 0) ∧
    (∀ z ∉ U, 12 * (received G U z).card + 64 * (N G z ∩ U).card = 96 + weight G U z) := by
  have pay := budget G (δ := fun u => if Regular G U u then 0 else 1)
    lower (fun _ hu => payment G D hn hm.le point hu)
  have c (z : Fin n) (hz : z ∈ Uᶜ) := column G D W hn hm.le (mem_compl.mp hz)
  have cols := sum_le_sum c
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at cols
  have cut := cut_short14 G D
  have q : (Uᶜ).card + U.card = n := by simp
  have reg (u : Fin n) (hu : u ∈ U) : Regular G U u := by
    have one := single_le_sum (s := U)
      (f := fun u => if Regular G U u then (0 : ℕ) else 1) (fun _ _ => Nat.zero_le _) hu
    by_contra no
    rw [if_neg no] at one
    omega
  have pay' := budget G (δ := fun u => 12 * cross G Uᶜ u)
    lower (fun _ hu => regular_payment G D hn reg hu)
  rw [← mul_sum,← cross_flip14] at pay'
  refine ⟨reg,?_,?_⟩
  · intro z hz
    have one := single_le_sum (s := Uᶜ) (f := cross G U)
      (fun _ _ => Nat.zero_le _) (mem_compl.mpr hz)
    omega
  · intro z hz
    by_contra no
    have zc := mem_compl.mpr hz
    have bad := sum_lt_sum c ⟨z, zc, lt_of_le_of_ne (c z zc) no⟩
    simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at bad
    omega

end Every
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.Every.regular
