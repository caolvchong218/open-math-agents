import High14Upper74Ten
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Joint

def taxFlat (b : ℕ) := if b ≤ 1 then 1 else 15

noncomputable def feeFlat (U : Finset (Fin n)) (u : Fin n) :=
  if bareCore G U u = 0 then 0 else 6

noncomputable def extraFlat (U : Finset (Fin n)) (z : Fin n) :=
  12 * spill G U z + 48 * cross G U z + 12 * (contacts G U z - cross G U z) +
  (∑ u ∈ received G U z, feeFlat G U u) +
  ∑ h ∈ N G z ∩ U, taxFlat (bareCore G U h)

noncomputable def weightFlat (U : Finset (Fin n)) (z : Fin n) :=
  24 * ((N G z ∩ U).card * (13 - (N G z).card)) + extraFlat G U z

end E151Next.Frontier14.Slope
