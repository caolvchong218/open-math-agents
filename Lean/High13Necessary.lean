import High13Close22
import Audit63
import Witness66

namespace E151Next
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open scoped Classical

/-- The parameter restrictions are discharged here from the original
clique transversal question. Any order-62 counterexample would supply
a saturated graph with a dense core of order at least twenty-three. -/
theorem necessary62 {n : ℕ} (hn : n = 62) (original : SimpleGraph (Fin n))
    (counter : ¬ original.cliqueTransversalNumber ≤ n - Erdos151.H n) :
    ∃ (G : SimpleGraph (Fin n)) (U : Finset (Fin n)), NearFlow.Data G U ∧
      24 * U.card ≤ (∑ u ∈ U, linkSum G u) ∧ 23 ≤ U.card := by
  have hs := witness66Bound (show n ≤ 66 by omega)
  have he : Erdos151.H n = 13 := by
    by_contra! ne
    exact counter (at_most_twelve (by omega) original)
  obtain ⟨G, _, _, keeps, diam⟩ := saturate_triangles original
  have fail : ¬ G.cliqueTransversalNumber ≤ n - Erdos151.H n :=
    fun hb => counter ((transversal_mono_cliques original G keeps).trans hb)
  have no : ¬ HasHit G := by
    rintro ⟨F,tf,hit⟩
    exact fail (bound_of_hitting G F tf hit)
  obtain ⟨E,sub,failE,minimal,dense⟩ := minimal_dense_graph G no
  have bad : ¬ G.cliqueTransversalNumber ≤ n - 13 := by rwa [← he]
  obtain ⟨U,K,strong,inside,outside⟩ := high13_min_core G E sub failE minimal
  have deg (v : Fin n) : (N G v).card ≤ 12 := by
    by_contra! large
    exact bad ((bound_by_degree G v).trans (Nat.sub_le_sub_left large _))
  have inc (u : Fin n) : N E u ⊆ N G u :=
    fun _ hx => (memN G).mpr (sub ((memN E).mp hx))
  have mono (u : Fin n) : linkSum E u ≤ linkSum G u := by
    unfold linkSum
    refine (sum_le_sum (g := c G u) ?_).trans (sum_le_sum_of_subset (inc u))
    intro x _
    apply card_le_card
    exact fun _ hy => mem_filter.mpr ⟨inc u (mem_filter.mp hy).1,sub (mem_filter.mp hy).2⟩
  have sum1 : (∑ x ∈ U, (N E x).card) = ∑ x, (N E x).card := by
    apply sum_subset (subset_univ _)
    intro x _ hx
    simp [outside x hx]
  have sum2 : (∑ x ∈ U, linkSum E x) = ∑ x, linkSum E x := by
    apply sum_subset (subset_univ _)
    intro x _ hx
    simp [linkSum,outside x hx]
  have lower : 24 * U.card ≤ ∑ x ∈ U, linkSum G x := by
    calc
      _ = 3 * ∑ _x ∈ U, (8 : ℕ) := by simp; omega
      _ ≤ 3 * ∑ x ∈ U, (N E x).card := Nat.mul_le_mul_left _ (sum_le_sum fun x hx => (inside x hx).1)
      _ ≤ ∑ x ∈ U, linkSum E x := by rwa [sum1,sum2]
      _ ≤ _ := sum_le_sum fun x _ => mono x
  have A : NearFlow.Data G U := by
    refine ⟨by omega,diam,?_,fun x => Nat.lt_succ_of_le (deg x),K,strong,bad⟩
    intro u v C cover
    by_contra! large
    exact bad ((union_of_two_neighbors G u v C cover).trans (Nat.sub_le_sub_left large _))
  have size := Outside.Next.at_least_23 G E A hn lower sub failE minimal inside outside
  exact ⟨G,U,A,lower,size⟩

end E151Next
#print axioms E151Next.necessary62
