import HighDegreeCore
import HighSwapExceptional

namespace E151Next

open SimpleGraph Finset E151Bounded OMA.R_Erdos151_erdos_151_R3
open scoped Classical

/-- At threshold twelve a saturated obstruction must contain a
degree-eleven vertex in its blocked core. -/
theorem high_full_exists {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}
    (hn : 53 ≤ n) (he : Erdos151.H n = 12)
    (fail : ¬ G.cliqueTransversalNumber ≤ n - Erdos151.H n)
    (diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w)
    (K : CoreData G U) (strong : ∀ u ∈ U, 20 ≤ linkSum G u) :
    ∃ u ∈ U, (N G u).card = 11 := by
  by_contra no
  have deg (v : Fin n) : (N G v).card < 12 := by
    rw [← he]
    exact lt_of_not_ge (fun h => fail (neighborhood_bound G v h))
  have D : HighDegree.Data G U := by
    refine ⟨by omega,diam,?_,deg,K,strong,?_⟩
    · intro u v C cover
      rw [← he]
      by_contra! large
      exact fail ((union_of_two_neighbors G u v C cover).trans (Nat.sub_le_sub_left large _))
    · intro u hu
      have hn : (N G u).card ≠ 11 := fun hd => no ⟨u,hu,hd⟩
      have := deg u
      omega
  apply HighDegree.impossible G D
  intro u hd
  have e : (singles G u).filter (HighDegree.exceptionalPath G u) = exceptional G u := by
    ext x
    simp only [exceptional,HighDegree.exceptionalPath,mem_filter]
  rw [e]
  exact exceptional_le_two G he fail u hd

end E151Next

#print axioms E151Next.high_full_exists
