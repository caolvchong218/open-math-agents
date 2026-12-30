import High14Upper75Budget
import High13Swap22Defs

namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

open E151Next.Outside.Joint

/-- Prices for the exterior argument at order 74, in twelfths. -/
def rate74 (b : ℕ) :=
  if b = 0 then 0 else if b ≤ 2 then 6 else if b = 3 then 7 else 12

noncomputable def fee74 (U : Finset (Fin n)) (z u : Fin n) :=
  rate74 (bareCore G U u) +
    (if bareCore G U u = 0 ∧ hot22 G U z u then 2 else 0)

def tax74 (b : ℕ) := if b = 1 then 3 else 12*(b-1)

noncomputable def extra74 (U : Finset (Fin n)) (z : Fin n) :=
  12 * spill G U z + 42 * cross G U z + 12 * (contacts G U z - cross G U z) +
  (∑ u ∈ received G U z, fee74 G U z u) +
  ∑ h ∈ N G z ∩ U, tax74 (bareCore G U h)

noncomputable def weight74 (U : Finset (Fin n)) (z : Fin n) :=
  24 * ((N G z ∩ U).card * (13 - (N G z).card)) + extra74 G U z

end E151Next.Frontier14.Slope
