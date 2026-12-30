import High13Sparse
import High13Rules
import High13SwapFinal
import Threshold13

namespace E151Next
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open scoped Classical

/-- At threshold thirteen the only orders still to check after the order-60
certificate are 61 and 62. This statement does not assume that certificate. -/
theorem threshold_thirteen_63 {n : ℕ} (hn : 63 ≤ n) (hs : Erdos151.H n ≤ 13)
    (original : SimpleGraph (Fin n)) :
    original.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  by_cases hi : 64 ≤ n
  · exact high_thirteen hi hs original
  have h63 : n = 63 := by omega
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
  have bad : ¬ G.cliqueTransversalNumber ≤ n - 13 := by rwa [← he]
  obtain ⟨U,D,A,_,reg,out⟩ := Swap63.reduced G h63 bad diam sub failE minimal dense
  have k4 := Swap63.core_clique_free G D sub failE minimal reg out
  have rules := eight_rules E (U := U) failE minimal k4 (fun u hu => (reg u hu).1)
    (Swap63.sparse_link G D sub k4 reg)
  exact Swap63.impossible G D A sub dense reg out rules

end E151Next
#check @E151Next.threshold_thirteen_63
#print axioms E151Next.threshold_thirteen_63
