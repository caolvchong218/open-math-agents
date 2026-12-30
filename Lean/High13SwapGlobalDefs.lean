import High13SwapBudget22
import High13SwapSinglesLocal

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))

noncomputable def bareCore (u : Fin n) := ((N G u ∩ U).filter (Bare G u)).card

noncomputable def mass (u : Fin n) := if bareCore G U u < 2 then 0 else bareCore G U u

noncomputable def active (z : Fin n) := (U \ N G z).filter fun u =>
  10 ≤ (N G u).card ∧ ∃ h ∈ links G U u, (N G z).filter (G.Adj u) = {h}

noncomputable def cross (z : Fin n) := ((N G z ∩ U).filter (fun u => ¬ Bare G z u)).card

noncomputable def spill (z : Fin n) := ∑ u ∈ U \ N G z, (c G u z - 2)

noncomputable def rough (z : Fin n) := ∑ h ∈ N G z ∩ U, bareCore G U h

end E151Next.NearFlow
