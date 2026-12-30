import High14Upper75
import High14Upper74Budget
import High14Upper74Empty
import High14BranchPair
import High14BranchCharge
import High14LowerDouble

namespace E151Next
open SimpleGraph Finset E151Bounded Frontier14 Frontier14.Slope
open E151Next.Outside.Joint
open scoped Classical

theorem Frontier14.Slope.upper26_74 {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}
    (D : Frontier14.Data G U) (hn : n = 74)
    (W : NearFlow.Witness22 G U) (cash : Budget74 G U) : U.card ≤ 26 := by
  apply upper26 G D hn cash (fun _ hz hd ht => pair74 G D hz hd ht)
  intro z hz hd ht
  rcases Nat.eq_zero_or_pos (received G U z).card with e|p
  · have := empty74 G D hz hd ht e
    omega
  exact triple74 G D W hz hd ht p

/-- A hypothetical obstruction at order 74 can be chosen so that the
support of its edge-minimal obstruction has between 20 and 26 vertices. -/
theorem interval74 {n : ℕ} (hn : n = 74) (hs : Erdos151.H n ≤ 14)
    (original : SimpleGraph (Fin n))
    (counter : ¬ original.cliqueTransversalNumber ≤ n - Erdos151.H n) :
    ∃ (G : SimpleGraph (Fin n)) (U : Finset (Fin n)), Frontier14.Data G U ∧
      20 ≤ U.card ∧ U.card ≤ 26 ∧ Budget74 G U ∧
      24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
        (∑ z ∈ Uᶜ, contacts G U z) ≤ (∑ u ∈ U, linkSum G u) ∧
      (∀ u ∈ U, 20 + NearFlow.cross G Uᶜ u ≤ linkSum G u) ∧
      ∃ E : SimpleGraph (Fin n), E ≤ G ∧ ¬ HasHit E ∧ (∀ F, F < E → HasHit F) ∧
      (∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ links G U u) ∧ (∀ u ∉ U, N E u = ∅) := by
  have he := (upper14_74 hs original counter).2.2
  obtain ⟨G,U,D,lower,point,E,sub,no,minimal,inside,out⟩ := necessary14_profile he original counter
  have W : NearFlow.Witness22 G U := ⟨E,sub,no,minimal,inside⟩
  have cash := budget74 G D hn (hubs74 G D E sub no minimal inside) lower point
  exact ⟨G,U,D,lower20_74 G E D (by omega) sub no minimal inside out,
    upper26_74 G D hn W cash,cash,lower,point,E,sub,no,minimal,inside,out⟩

end E151Next
#print axioms E151Next.interval74
