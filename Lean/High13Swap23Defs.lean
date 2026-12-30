import High13Swap24Final
import High13Light61

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}



def Risk (U : Finset (Fin n)) (z : Fin n) : Prop :=
  (N G z).card = 11 ∧ (N G z ∩ U).card = 2 ∧ (active G U z).card = 2 ∧
  spill G U z = 0 ∧ cross G U z = 0 ∧ ∀ h ∈ N G z ∩ U, bareCore G U h ≤ 1

noncomputable def price23 (U : Finset (Fin n)) (z u : Fin n) :=
  if (N G u).card = 12 ∧ ¬ Risk G U z then light61 G U u else alpha61 G U u

def Marked (U : Finset (Fin n)) (u : Fin n) : Prop :=
  (N G u).card = 12 ∧ bareCore G U u = 1

noncomputable def riskRows (U : Finset (Fin n)) (u : Fin n) :=
  (Uᶜ).filter (fun z => Risk G U z ∧ u ∈ active G U z)

noncomputable def riskHits (U : Finset (Fin n)) (u : Fin n) :=
  (N G u ∩ Uᶜ).filter (Risk G U)

noncomputable def fee23 (U : Finset (Fin n)) (u : Fin n) :=
  if bareCore G U u = 0 then 0 else
    if (N G u).card = 10 then 7 else if (N G u).card = 11 then 2 else 0

noncomputable def shared23 (U : Finset (Fin n)) (u : Fin n) :=
  if 11 ≤ (N G u).card then ∑ v ∈ links G U u, fee23 G U v else 0

noncomputable def support23 (U : Finset (Fin n)) (u : Fin n) :=
  (fee23 G U u - (if Poor G U u then 2 else 0)) * nearHigh G U u

noncomputable def claim23 (U : Finset (Fin n)) (u : Fin n) :=
  if Marked G U u then
    95 - 4 * (links G U u).card - 7 * gap G U u
  else 4 * source24 G U u + (if bareCore G U u = 1 then 2 * (N G u ∩ Uᶜ).card else 0)

end E151Next.NearFlow
