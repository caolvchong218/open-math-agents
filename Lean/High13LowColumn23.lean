import High13Two23

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z h k : Fin n}

theorem low_column23 (D : Data G U) (hn : n = 61)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (hz : z ∉ U) (hd : (N G z).card ≤ 10) :
    4 * (active G U z).card + 18 * (N G z ∩ U).card ≤
      24 + rate61 G z * (N G z ∩ U).card + (∑ u ∈ active G U z, price23 G U z u) +
        4 * spill G U z + tariffPlus G U z + 4 * (contacts G U z - (if (N G z).card = 12 then cross G U z else 0)) := by
  rw [if_neg (show (N G z).card ≠ 12 by omega),Nat.sub_zero]
  by_cases h : (N G z).card = 10
  · exact two_low23 G D (upper23_61 G D lower hn) hz h
  exact three_low23 G D hn lower hz (by omega)

end E151Next.NearFlow
#print axioms E151Next.NearFlow.low_column23
