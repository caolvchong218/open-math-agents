import High13Profile61
import High13OutsideLower

namespace E151Next
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open Outside.Joint
open scoped Classical

/-- The parameter restrictions are discharged here from the original
clique transversal question. Any order-61 counterexample would supply
a saturated graph with a dense core of order between twenty and twenty-three. -/
theorem necessary61_interval {n : ℕ} (hn : n = 61) (original : SimpleGraph (Fin n))
    (counter : ¬ original.cliqueTransversalNumber ≤ n - Erdos151.H n) :
    ∃ (G : SimpleGraph (Fin n)) (U : Finset (Fin n)), NearFlow.Data G U ∧
      24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
        (∑ z ∈ Uᶜ, contacts G U z) ≤ (∑ u ∈ U, linkSum G u) ∧
      (∀ u ∈ U, 20 + NearFlow.cross G Uᶜ u ≤ linkSum G u) ∧
      20 ≤ U.card ∧ U.card ≤ 23 ∧
      ∃ E : SimpleGraph (Fin n), E ≤ G ∧ ¬ HasHit E ∧ (∀ F, F < E → HasHit F) ∧
      (∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ links G U u) ∧ (∀ u ∉ U, N E u = ∅) := by

  obtain ⟨G,U,D,lower,profile,_,hi,E,sub,no,mini,inside,out⟩ := necessary61_profile hn original counter
  have lo := Outside.Nineteen.minimal_twenty61 G E D (by omega) hn sub no mini inside out
  exact ⟨G,U,D,lower,profile,lo,hi,E,sub,no,mini,inside,out⟩

end E151Next
#check @E151Next.necessary61_interval
#print axioms E151Next.necessary61_interval
