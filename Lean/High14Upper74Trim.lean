import High14Upper74Flat
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Joint

def taxTrim (b : ℕ) := if b ≤ 1 then 0 else 12

noncomputable def feeTrim (U : Finset (Fin n)) (z u : Fin n) :=
  if bareCore G U u = 0 then 0 else if bareCore G U u = 1 ∧ (N G u).card = 13 ∧ ¬hot22 G U z u then 4 else 6

noncomputable def extraTrim (U : Finset (Fin n)) (z : Fin n) :=
  12 * spill G U z + 60 * cross G U z + 12 * (contacts G U z - cross G U z) +
  (∑ u ∈ received G U z, feeTrim G U z u) +
  ∑ h ∈ N G z ∩ U, taxTrim (bareCore G U h)

noncomputable def weightTrim (U : Finset (Fin n)) (z : Fin n) :=
  24 * ((N G z ∩ U).card * (13 - (N G z).card)) + extraTrim G U z

end E151Next.Frontier14.Slope
