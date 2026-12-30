import High13Swap61Defs

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


noncomputable def tariffPlus (U : Finset (Fin n)) (z : Fin n) :=
  if 11 ≤ (N G z).card then
    (if (N G z).card = 12 then 16 else 12) * cross G U z +
    4 * (∑ h ∈ N G z ∩ U, (bareCore G U h - 1))
  else 0

end E151Next.NearFlow
