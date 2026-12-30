import High14LowerExact
import High14BranchExact
namespace E151Next.Frontier14.Slope.Patch.Narrow
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside E151Next.Outside.Joint
open E151Next.Outside.Counting E151Next.Outside.Labels
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


theorem profile21 (D : Frontier14.Data G U) (hn : n = 74)
    (hm : U.card = 21)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u)
    (W : NearFlow.Witness22 G U) :
    (∑ u ∈ U, bareCore G U u) = 4 ∧ (∑ u ∈ U, short14 G U u) ≤ 5 ∧
    (∀ u ∈ U, (N G u ∩ U).card = 8 + bareCore G U u ∧ (links G U u).card = 8) ∧
      (∑ u ∈ U, (13 - (N G u).card)) ≤ 1 := by
  have four := Single.four G D hn hm lower point W
  exact ⟨four,short_five G D hn hm lower point W four,
    exact_profile G D hn hm lower point W four⟩

end E151Next.Frontier14.Slope.Patch.Narrow
#print axioms E151Next.Frontier14.Slope.Patch.Narrow.profile21
