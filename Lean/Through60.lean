import Audit63
import Witness60
open SimpleGraph

namespace E151Next

/-- Complete first interval. The Ramsey certificate is evaluated in the kernel. -/
theorem through60 {n : ℕ} (hn : n ≤ 60) (G : SimpleGraph (Fin n)) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n :=
  at_most_twelve (witness60Bound hn) G

theorem remaining_thirteen {n : ℕ} (hs : Erdos151.H n ≤ 13) (G : SimpleGraph (Fin n))
    (counter : ¬ G.cliqueTransversalNumber ≤ n - Erdos151.H n) :
    (n = 61 ∨ n = 62) ∧ Erdos151.H n = 13 := by
  have lo : 61 ≤ n := by
    by_contra! h
    exact counter (through60 (by omega) G)
  have hi : n < 63 := by
    by_contra! h
    exact counter (threshold_thirteen_63 h hs G)
  have h : 12 < Erdos151.H n := by
    by_contra! small
    exact counter (at_most_twelve small G)
  omega

end E151Next



theorem check_full_through60 (n : ℕ) (G : SimpleGraph (Fin n)) (hn : n ≤ 60) :
    sInf {k : ℕ | ∃ T : Finset (Fin n),
        (∀ s : Finset (Fin n),
          (Maximal (fun t : Finset (Fin n) => G.IsClique (t : Set (Fin n))) s ∧
            2 ≤ s.card) → ∃ v ∈ s, v ∈ T) ∧ T.card = k} ≤
      n - sSup {k : ℕ | ∀ F : SimpleGraph (Fin n), F.CliqueFree 3 →
        ∃ s, F.IsNIndepSet k s} :=
  E151Next.through60 hn G


#check @check_full_through60
#check @E151Next.remaining_thirteen
#print axioms check_full_through60
#print axioms E151Next.remaining_thirteen
#print axioms E151Next.witness60Bound
