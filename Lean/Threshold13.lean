import Threshold12
import High13Dense
import High13SwapClose

namespace E151Next
open SimpleGraph Finset E151Bounded E151Bounded.Link11 OMA.R_Erdos151_erdos_151_R3
open scoped Classical

/-- No counterexample at order 64 or larger can have threshold at most thirteen. -/
theorem high_thirteen {n : ℕ} (hn : 64 ≤ n) (hs : Erdos151.H n ≤ 13)
    (original : SimpleGraph (Fin n)) :
    original.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  by_cases small : Erdos151.H n ≤ 12
  · exact at_most_twelve small original
  have he : Erdos151.H n = 13 := by omega
  obtain ⟨G, _, _, keeps, diam⟩ := saturate_triangles original
  apply (transversal_mono_cliques original G keeps).trans
  by_contra fail
  have no : ¬ ∃ F : SimpleGraph (Fin n), F.CliqueFree 3 ∧
      ∀ q, G.IsBigMaximalClique q → ∃ x ∈ q, ∃ y ∈ q, F.Adj x y := by
    rintro ⟨F,tf,hit⟩
    exact fail (bound_of_hitting G F tf hit)
  obtain ⟨E,sub,failE,minimal,dense⟩ := minimal_dense_graph G no
  exact high13_dense_impossible G E hn he fail diam sub failE minimal dense

end E151Next

#check @E151Next.high_thirteen
#print axioms E151Next.high_thirteen
