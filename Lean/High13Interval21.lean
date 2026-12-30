import High13Swap23Interval
import High13Column22
import High13OutsideEnd
import High13Swap22Final

namespace E151Next
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open Outside.Joint
open scoped Classical

/-- The parameter restrictions are discharged here from the original
clique transversal question. Any order-61 counterexample would supply
a saturated graph with a dense core of order exactly twenty-one. -/
theorem necessary61_21 {n : ℕ} (hn : n = 61) (original : SimpleGraph (Fin n))
    (counter : ¬ original.cliqueTransversalNumber ≤ n - Erdos151.H n) :
    ∃ (G : SimpleGraph (Fin n)) (U : Finset (Fin n)), NearFlow.Data G U ∧
      24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
        (∑ z ∈ Uᶜ, contacts G U z) ≤ (∑ u ∈ U, linkSum G u) ∧
      (∀ u ∈ U, 20 + NearFlow.cross G Uᶜ u ≤ linkSum G u) ∧
      U.card = 21 ∧
      ∃ E : SimpleGraph (Fin n), E ≤ G ∧ ¬ HasHit E ∧ (∀ F, F < E → HasHit F) ∧
      (∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ links G U u) ∧ (∀ u ∉ U, N E u = ∅) := by


  obtain ⟨G,U,D,lower,point,_,hi,E,sub,no,mini,inside,out⟩ :=
    necessary61_22 hn original counter
  have W : NearFlow.Witness22 G U := ⟨E,sub,no,mini,inside⟩
  have min := Outside.Twenty.minimal_twentyone61 G E D (by omega) hn sub no mini inside out
  refine ⟨G,U,D,lower,point,?_,E,sub,no,mini,inside,out⟩
  by_contra big
  have hm : U.card = 22 := by omega
  exact NearFlow.reject_22 G D hn hm lower point (NearFlow.hot_bound22 G D W)
    (NearFlow.column22 G D W hn hm lower)

end E151Next
#print axioms E151Next.necessary61_21
