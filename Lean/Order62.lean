import High13Necessary
import High13ActiveBound
import High13SwapGlobal
import Through60

namespace E151Next
open SimpleGraph

/-- In a counterexample at order 62, the same selected support would
have order at least 23 by the small-core counts and at most 20 by the
global estimate. -/
theorem resolve62 {n : ℕ} (hn : n = 62) (G : SimpleGraph (Fin n)) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  by_contra counter
  obtain ⟨J,U,D,lower,size⟩ := necessary62 hn G counter
  have hi := NearFlow.global_order J D lower hn
  omega

theorem threshold13_except_61 {n : ℕ} (hs : Erdos151.H n ≤ 13) (ne : n ≠ 61)
    (G : SimpleGraph (Fin n)) : G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  by_contra counter
  have hn := (remaining_thirteen hs G counter).1.resolve_left ne
  exact counter (resolve62 hn G)

theorem through66_except_61 {n : ℕ} (hn : n ≤ 66) (ne : n ≠ 61)
    (G : SimpleGraph (Fin n)) : G.cliqueTransversalNumber ≤ n - Erdos151.H n :=
  threshold13_except_61 (witness66Bound hn) ne G

end E151Next

open SimpleGraph

theorem check_all_but_61 (n : ℕ) (G : SimpleGraph (Fin n)) (hn : n ≤ 66) (h61 : n ≠ 61) :
    sInf {k : ℕ | ∃ T : Finset (Fin n),
        (∀ s : Finset (Fin n),
          (Maximal (fun t : Finset (Fin n) => G.IsClique (t : Set (Fin n))) s ∧
            2 ≤ s.card) → ∃ v ∈ s, v ∈ T) ∧ T.card = k} ≤
      n - sSup {k : ℕ | ∀ F : SimpleGraph (Fin n), F.CliqueFree 3 →
        ∃ s, F.IsNIndepSet k s} :=
  E151Next.through66_except_61 hn h61 G


#check @check_all_but_61
#print axioms check_all_but_61
#print axioms E151Next.resolve62
#print axioms E151Next.threshold13_except_61
#print axioms E151Next.through66_except_61
