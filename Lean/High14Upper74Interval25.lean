import High14Upper74Reject26
import High14BranchRelief

namespace E151Next
open SimpleGraph Finset E151Bounded Frontier14 Frontier14.Slope
open E151Next.Outside.Joint
open scoped Classical

/-- The two types of exceptional three-label columns receive their
remaining units from high-degree core vertices. -/
theorem interval74_25 {n : ℕ} (hn : n = 74) (hs : Erdos151.H n ≤ 14)
    (original : SimpleGraph (Fin n))
    (counter : ¬ original.cliqueTransversalNumber ≤ n - Erdos151.H n) :
    ∃ (G : SimpleGraph (Fin n)) (U : Finset (Fin n)), Frontier14.Data G U ∧
      20 ≤ U.card ∧ U.card ≤ 25 ∧ Budget74 G U ∧
      24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
        (∑ z ∈ Uᶜ, contacts G U z) ≤ (∑ u ∈ U, linkSum G u) ∧
      (∀ u ∈ U, 20 + NearFlow.cross G Uᶜ u ≤ linkSum G u) ∧
      ∃ E : SimpleGraph (Fin n), E ≤ G ∧ ¬ HasHit E ∧ (∀ F, F < E → HasHit F) ∧
      (∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ links G U u) ∧ (∀ u ∉ U, N E u = ∅) := by
  obtain ⟨G,U,D,lo,hi,cash,lower,point,E,sub,no,minimal,inside,out⟩ := interval74 hn hs original counter
  refine ⟨G,U,D,lo,?_,cash,lower,point,E,sub,no,minimal,inside,out⟩
  by_contra! big
  have hm : U.card = 26 := by omega
  have W : NearFlow.Witness22 G U := ⟨E,sub,no,minimal,inside⟩
  exact Slope26.reject G D hn hm W lower point
    (fun z hz hd ht hs => Slope26.relief G D W hm hz hd ht hs)

end E151Next
#print axioms E151Next.interval74_25
