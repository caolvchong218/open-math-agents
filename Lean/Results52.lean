import General20
import FourPairs
import Witness52

/- The exact bound through 52, with two explicit orders left out. -/
namespace E151Next
open SimpleGraph Finset E151Bounded E151Bounded.Link11
open scoped Classical

theorem choice_on_four_pairs : FourChoice := four_pairs

theorem blocked_twenty {n : ℕ} (G R : SimpleGraph (Fin n)) (sub : R ≤ G)
    (tf : R.CliqueFree 3) (S T : Finset (Fin n)) (st : S ⊆ T) (b : Blocked G R S) :
    20 ≤ ∑ x ∈ T, (T.filter (G.Adj x)).card :=
  blocked_twenty_of_pairs choice_on_four_pairs G R sub tf S T st b

theorem from49 {n : ℕ} (hn : 49 ≤ n) (hs : Erdos151.H n ≤ 11)
    (G : SimpleGraph (Fin n)) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n :=
  from49_of_pairs choice_on_four_pairs hn hs G

theorem through52_except {n : ℕ} (hn : n ≤ 52) (h47 : n ≠ 47) (h48 : n ≠ 48)
    (G : SimpleGraph (Fin n)) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  by_cases lo : n ≤ 46
  · exact through46 lo G
  exact from49 (by omega) (witness52Bound hn) G

theorem obstruction_orders {n : ℕ} (hs : Erdos151.H n ≤ 11) (G : SimpleGraph (Fin n))
    (h : ¬ G.cliqueTransversalNumber ≤ n - Erdos151.H n) :
    Erdos151.H n = 11 ∧ (n = 47 ∨ n = 48) := by
  have ha : ¬ Erdos151.H n ≤ 10 := fun e => h (at_most_ten e G)
  have hb : ¬ n ≤ 46 := fun e => h (through46 e G)
  have hc : ¬ 49 ≤ n := fun e => h (from49 e hs G)
  omega

end E151Next

#check @E151Next.through52_except
#check @E151Next.obstruction_orders
#print axioms E151Next.choice_on_four_pairs
#print axioms E151Next.blocked_twenty
#print axioms E151Next.from49
#print axioms E151Next.witness52Bound
#print axioms E151Next.through52_except
#print axioms E151Next.obstruction_orders
