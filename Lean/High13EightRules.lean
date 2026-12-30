import Degree11

namespace E151Next

open SimpleGraph Finset E151Bounded OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (E : SimpleGraph (Fin n))

/-- Restrictions on heavy edges, where the weight of an edge is
the number of triangles containing it. -/
structure EightRules (U : Finset (Fin n)) : Prop where
  cap : ∀ u ∈ U, ∀ a ∈ N E u, c E u a ≤ 5
  apart : ∀ u ∈ U, ∀ a ∈ N E u, ∀ b ∈ N E u,
    4 ≤ c E u a → 4 ≤ c E u b → ¬ E.Adj a b
  pair : ∀ u ∈ U, ∀ a ∈ N E u, ∀ b ∈ N E u, a ≠ b →
    4 ≤ c E u a → 4 ≤ c E u b →
    c E u a = 4 ∧ c E u b = 4 ∧ linkSum E u < 24

end E151Next
