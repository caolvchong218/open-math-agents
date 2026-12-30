import All52
import HighDegreeSingles
import HighSwapFour

namespace E151Next
open SimpleGraph Finset E151Bounded E151Bounded.Link11 OMA.R_Erdos151_erdos_151_R3
open scoped Classical

/-- All graphs through threshold twelve, by the refined pivot count. -/
theorem at_most_twelve {n : ℕ} (hs : Erdos151.H n ≤ 12)
    (original : SimpleGraph (Fin n)) :
    original.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  by_cases low : n ≤ 52
  · exact through52 low original
  have hn : 53 ≤ n := by omega
  by_cases small : Erdos151.H n ≤ 11
  · exact at_most_eleven small original
  have he : Erdos151.H n = 12 := by omega
  obtain ⟨G, _, _, keeps, diam⟩ := saturate_triangles original
  apply (transversal_mono_cliques original G keeps).trans
  by_contra fail
  have no : ¬ ∃ F : SimpleGraph (Fin n), F.CliqueFree 3 ∧
      ∀ q, G.IsBigMaximalClique q → ∃ x ∈ q, ∃ y ∈ q, F.Adj x y := by
    rintro ⟨F,tf,hit⟩
    exact fail (bound_of_hitting G F tf hit)
  obtain ⟨U,hu,hcore⟩ := bad_core sevenExtension G no
  have K : CoreData G U := by
    refine ⟨hu, fun u h => (hcore u h).1, ?_⟩
    intro u h
    obtain ⟨_,R,sub,tf,blocked⟩ := hcore u h
    exact link18 G R u U sub tf blocked
  have strong (v : Fin n) (hv : v ∈ U) : 20 ≤ linkSum G v := by
    obtain ⟨_,R,sub,tf,blk⟩ := hcore v hv
    exact blocked_twenty G R sub tf (U.filter (G.Adj v)) (N G v)
      (filter_subset_filter _ (subset_univ _)) blk
  have bad : ¬ G.cliqueTransversalNumber ≤ n - (11 + 1) := by
    simpa only [he] using fail
  have deg (v : Fin n) : (N G v).card ≤ 11 := by
    have h : (N G v).card < Erdos151.H n :=
      lt_of_not_ge (fun h => fail (neighborhood_bound G v h))
    omega
  obtain ⟨u,hu,hd,lowS⟩ := high_low_singles G hn he fail diam K strong
  have h := HighSwap.four_order_bound G bad deg K hu hd (strong u hu) lowS
  omega

end E151Next

#check @E151Next.at_most_twelve
#print axioms E151Next.at_most_twelve
