import High13Full22
import High13One22

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open E151Next.Outside.Global
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z h k : Fin n}


theorem column22 (D : Data G U) (W : Witness22 G U)
    (hn : n = 61) (hm : U.card = 22)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (z : Fin n) (hz : z ∉ U) :
    4 * (active G U z).card + 16 * (N G z ∩ U).card ≤
      18 + rate61 G z * (N G z ∩ U).card + (∑ u ∈ active G U z, price22 G U z u) +
        4 * spill G U z + tariff22 G U z +
        4 * (contacts G U z - (if (N G z).card = 12 then cross G U z else 0)) := by
  by_cases lo : (N G z).card ≤ 10
  · rw [if_neg (show (N G z).card ≠ 12 by omega),Nat.sub_zero]
    exact low22 G D hn lower hz lo
  have lim := D.degree z
  unfold rate61 tariff22 tariffPlus
  rcases (show (N G z).card = 11 ∨ (N G z).card = 12 by omega) with h|h
  · have one := one22 G D W hm hz h
    simp only [h,show (11 : ℕ) ≠ 7 by decide,show (11 : ℕ) ≠ 12 by decide,le_refl,if_false,if_true]
    omega
  have top := full22 G D hz h
  simp only [h,show (12 : ℕ) ≠ 7 by decide,show (11 : ℕ) ≤ 12 by decide,if_true,if_false]
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.column22
