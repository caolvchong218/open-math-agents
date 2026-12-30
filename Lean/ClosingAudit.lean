import Audit61Final
import Witness73
import High14Final74
import Odd9Certificate
import Twin10Extended
import Gap12Strict
import WP11Obstruction
import Gold8Cubic

open SimpleGraph

/-- A direct check of the two orders originally singled out. -/
theorem checked_pair (n : ℕ) (h : n = 47 ∨ n = 48) (G : SimpleGraph (Fin n)) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n :=
  E151Next.through66 (by omega) G

/-- Restate the exclusion without the OEIS predicate. -/
theorem double_factorial_exclusion (n : ℕ) (h : (342 ≤ n ∧ n ≤ 2399) ∨ (2 ≤ n ∧ n % 2 = 0)) :
    ¬ ((Nat.doubleFactorial n - 8).Prime ∧ (Nat.doubleFactorial n + 8).Prime ∧
      ∀ m : ℕ, Nat.doubleFactorial n - 8 < m → m < Nat.doubleFactorial n + 8 → ¬ m.Prime) := by
  rcases h with ⟨lo,hi⟩ | ⟨lo,even⟩
  · exact Odd9.through2399 n lo hi
  exact Odd9.exclude_even lo even

#print axioms checked_pair
#print axioms check_full_through66
#print axioms check_full_threshold13
#print axioms E151Next.witness73Bound
#print axioms E151Next.structure74
#print axioms double_factorial_exclusion
#print axioms Odd9.through2399
#print axioms Twin10.through2036
#print axioms Gap12.barrier
#print axioms Gap12.strict_half
#print axioms WP11.obstruction
#print axioms Gold8.obstruction
