import High13SwapGlobalDefs

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


noncomputable def alpha61 (U : Finset (Fin n)) (u : Fin n) :=
  if bareCore G U u = 0 then 0 else if bareCore G U u ≤ 2 then 2 else 4

noncomputable def tariff61 (U : Finset (Fin n)) (z : Fin n) :=
  if 11 ≤ (N G z).card then 12 * cross G U z + 2 * (∑ h ∈ N G z ∩ U, mass G U h) else 0

noncomputable def rate61 (z : Fin n) :=
  8 * (12 - (N G z).card) - (if (N G z).card = 7 then 4 else 0)

end E151Next.NearFlow
