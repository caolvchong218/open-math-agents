import Resolve61
import Order62

namespace E151Next
open SimpleGraph

/-- The clique-transversal bound for every graph whose order has H at most thirteen. -/
theorem threshold13 {n : ℕ} (hs : Erdos151.H n ≤ 13) (G : SimpleGraph (Fin n)) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  by_cases h : n = 61
  · exact order61 h G
  exact threshold13_except_61 hs h G

/-- The kernel-checked Ramsey certificate at order 66 supplies the numerical bound on H. -/
theorem through66 {n : ℕ} (hn : n ≤ 66) (G : SimpleGraph (Fin n)) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n :=
  threshold13 (witness66Bound hn) G

end E151Next

#check @E151Next.threshold13
#check @E151Next.through66
#print axioms E151Next.threshold13
#print axioms E151Next.through66
