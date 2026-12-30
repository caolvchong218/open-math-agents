import High14UpperBase
import High13SwapGlobalDefs

namespace E151Next.Frontier14
open SimpleGraph Finset E151Bounded
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))

/-- High-degree sources whose only path of length two to z uses a core link. -/
noncomputable def active14 (z : Fin n) := (U \ N G z).filter fun u =>
  12 ≤ (N G u).card ∧ ∃ h ∈ links G U u, (N G z).filter (G.Adj u) = {h}

end E151Next.Frontier14
