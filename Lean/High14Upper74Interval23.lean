import High14Upper74EveryProfile
import High14BranchImpossible
import High14Upper74Interval24

namespace E151Next
open SimpleGraph Finset E151Bounded Frontier14 Frontier14.Slope
open E151Next.Outside.Joint
open scoped Classical


theorem Frontier14.Slope.reject24 {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}
    (D : Frontier14.Data G U) (W : NearFlow.Witness22 G U)
    (hn : n = 74) (hm : U.card = 24)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + NearFlow.cross G Uᶜ u ≤ linkSum G u) : False := by
  have T := Every.profile G D W hn hm lower point
  exact Doubled.impossible G D T.cap T.full T.lk T.t40 T.s10 T.two

/-- At order 74, a counterexample forces a minimal graph with 21, 22 or 23 vertices of positive degree. -/
theorem interval74_23 {n : ℕ} (hn : n = 74) (hs : Erdos151.H n ≤ 14)
    (original : SimpleGraph (Fin n))
    (counter : ¬ original.cliqueTransversalNumber ≤ n - Erdos151.H n) :
    ∃ (G : SimpleGraph (Fin n)) (U : Finset (Fin n)), Frontier14.Data G U ∧
      21 ≤ U.card ∧ U.card ≤ 23 ∧ Budget74 G U ∧
      24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
        (∑ z ∈ Uᶜ, contacts G U z) ≤ (∑ u ∈ U, linkSum G u) ∧
      (∀ u ∈ U, 20 + NearFlow.cross G Uᶜ u ≤ linkSum G u) ∧
      ∃ E : SimpleGraph (Fin n), E ≤ G ∧ ¬ HasHit E ∧ (∀ F, F < E → HasHit F) ∧
      (∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ links G U u) ∧ (∀ u ∉ U, N E u = ∅) := by
  obtain ⟨G,U,D,lo,hi,cash,lower,point,E,sub,no,minimal,inside,out⟩ := interval74_24 hn hs original counter
  have W : NearFlow.Witness22 G U := ⟨E,sub,no,minimal,inside⟩

  refine ⟨G,U,D,lo,?_,cash,lower,point,E,sub,no,minimal,inside,out⟩
  by_contra! large
  exact reject24 G D W hn (by omega) lower point

end E151Next
#print axioms E151Next.interval74_23
