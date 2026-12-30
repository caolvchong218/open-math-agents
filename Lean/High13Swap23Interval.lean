import High13Swap23Final
import High13Interval61
import High13LowColumn23
import High13RiskRows
import High13OutsideHigh

namespace E151Next
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open Outside.Joint
open scoped Classical

/-- The parameter restrictions are discharged here from the original
clique transversal question. Any order-61 counterexample would supply
a saturated graph with a dense core of order between twenty and twenty-two. -/
theorem necessary61_22 {n : ℕ} (hn : n = 61) (original : SimpleGraph (Fin n))
    (counter : ¬ original.cliqueTransversalNumber ≤ n - Erdos151.H n) :
    ∃ (G : SimpleGraph (Fin n)) (U : Finset (Fin n)), NearFlow.Data G U ∧
      24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
        (∑ z ∈ Uᶜ, contacts G U z) ≤ (∑ u ∈ U, linkSum G u) ∧
      (∀ u ∈ U, 20 + NearFlow.cross G Uᶜ u ≤ linkSum G u) ∧
      20 ≤ U.card ∧ U.card ≤ 22 ∧
      ∃ E : SimpleGraph (Fin n), E ≤ G ∧ ¬ HasHit E ∧ (∀ F, F < E → HasHit F) ∧
      (∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ links G U u) ∧ (∀ u ∉ U, N E u = ∅) := by


  obtain ⟨G,U,D,lower,point,lo,_,E,sub,no,mini,inside,out⟩ :=
    necessary61_interval hn original counter
  have row : NearFlow.RiskRowsBound G U := NearFlow.hazard_row G D
  refine ⟨G,U,D,lower,point,lo,?_,E,sub,no,mini,inside,out⟩
  apply NearFlow.upper22_61 G D lower hn point row
  intro hm z hz
  by_cases hd : 11 ≤ (N G z).card
  · exact NearFlow.active_high23 G D hm hz hd
  exact NearFlow.low_column23 G D hn lower hz (by omega)

end E151Next
#print axioms E151Next.necessary61_22
