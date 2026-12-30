import Case47Count
import Case47Swap
import Sharp20

namespace E151Next
open SimpleGraph Finset E151Bounded E151Bounded.Link11 OMA.R_Erdos151_erdos_151_R3
open scoped Classical

/-- The clique transversal bound for every order at or below threshold eleven.
The only numerical cutoff used in the new case is n ≥ 47. -/
theorem at_most_eleven {n : ℕ} (hs : Erdos151.H n ≤ 11) (original : SimpleGraph (Fin n)) :
    original.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  by_cases low : n ≤ 46
  · exact through46 low original
  have hn : 47 ≤ n := by omega
  by_cases hl : Erdos151.H n ≤ 10
  · exact at_most_ten hl original
  have he : Erdos151.H n = 11 := by omega
  obtain ⟨G, _, _, keeps, diam⟩ := saturate_triangles original
  apply (transversal_mono_cliques original G keeps).trans
  by_contra fail
  have D : DegreeData G := by
    refine ⟨diam, ?_, ?_⟩
    · intro u v C cover
      rw [← he]
      by_contra! large
      exact fail ((union_of_two_neighbors G u v C cover).trans (Nat.sub_le_sub_left large _))
    · intro u
      rw [← he]
      exact lt_of_not_ge (fun h => fail (neighborhood_bound G u h))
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
  have bad : ¬ G.cliqueTransversalNumber ≤ n - 11 := by rwa [← he]
  exact via_swaps G (ordinary_bound G D bad) D K strong hn

/-- No exceptions in the range 0 to 52. -/
theorem through52 {n : ℕ} (hn : n ≤ 52) (G : SimpleGraph (Fin n)) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n :=
  at_most_eleven (witness52Bound hn) G

end E151Next
#check @E151Next.at_most_eleven
#check @E151Next.through52
#print axioms E151Next.dual_bound
#print axioms E151Next.ordinary_bound
#print axioms E151Next.outside_count
#print axioms E151Next.at_most_eleven
#print axioms E151Next.through52
