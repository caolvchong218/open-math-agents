import High13Hubs22
import High13Swap23Defs

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}



def hot22 (U : Finset (Fin n)) (z u : Fin n) : Prop :=
  ∃ h ∈ links G U u, (N G z).filter (G.Adj u) = {h} ∧ 4 ≤ (Press22.spokes G U u h).card

noncomputable def price22 (U : Finset (Fin n)) (z u : Fin n) :=
  if bareCore G U u = 1 ∧ (N G u).card = 12 then 1 + (if hot22 G U z u then 1 else 0)
  else if bareCore G U u = 2 then 2 + (if hot22 G U z u then 1 else 0)
  else alpha61 G U u

noncomputable def tariff22 (U : Finset (Fin n)) (z : Fin n) :=
  tariffPlus G U z + 2 * ((N G z ∩ U).filter (fun u => bareCore G U u = 1)).card

def HotBound22 (U : Finset (Fin n)) : Prop :=
  ∀ u ∈ U, 10 ≤ (N G u).card → (bareCore G U u = 2 ∨ Marked G U u) →
    ((Uᶜ).filter (fun z => u ∈ active G U z ∧ hot22 G U z u)).card ≤
      (13 - (N G u).card) * (if (links G U u).card = 8 then 2 else (if (N G u).card = 12 then 5 else (links G U u).card))

end E151Next.NearFlow
