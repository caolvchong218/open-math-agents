import High13Swap22Defs

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}



def HotBound21 (U : Finset (Fin n)) : Prop :=
  ∀ u ∈ U, 10 ≤ (N G u).card → (bareCore G U u = 1 ∨ bareCore G U u = 2) →
    ((Uᶜ).filter (fun z => u ∈ active G U z ∧ hot22 G U z u)).card ≤
      (13 - (N G u).card) * (if (links G U u).card = 8 then 2 else
        (if (N G u).card = 12 then 5 else (links G U u).card))

noncomputable def weight21 (U : Finset (Fin n)) (z : Fin n) :=
  rate61 G z * (N G z ∩ U).card + (∑ u ∈ active G U z, price22 G U z u) +
  4 * spill G U z + tariff22 G U z +
  4 * (contacts G U z - (if (N G z).card = 12 then cross G U z else 0))

noncomputable def add21 (U : Finset (Fin n)) (z u : Fin n) :=
  if bareCore G U u = 0 then 0 else if bareCore G U u = 1 ∧ ¬ hot22 G U z u then 1 else 4

noncomputable def tax21 (U : Finset (Fin n)) (z : Fin n) :=
  4 * rough G U z + ∑ u ∈ active G U z, add21 G U z u

def Column21 (U : Finset (Fin n)) (z : Fin n) : Prop :=
  10 * (active G U z).card + 36 * (N G z ∩ U).card ≤
    38 + 2 * weight21 G U z + 2 * spill G U z + 2 * contacts G U z +
    2 * Q (N G z ∩ U).card + 2 * ((12 - (N G z).card) * (N G z ∩ U).card) + tax21 G U z

def Clean21 (U : Finset (Fin n)) (z : Fin n) : Prop :=
  4 * (active G U z).card + 16 * (N G z ∩ U).card ≤ 16 + weight21 G U z

end E151Next.NearFlow
