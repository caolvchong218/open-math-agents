import High14Upper74Defs
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Joint

noncomputable def fee25 (U : Finset (Fin n)) (z u : Fin n) :=
  let b := bareCore G U u
  if b = 0 then (if hot22 G U z u then 3 else 0)
  else if b = 1 then (if hot22 G U z u then 9 else 5)
  else if b ≤ 3 then (if 12 ≤ (N G u).card then 8 else 7)
  else 13

noncomputable def extra25 (U : Finset (Fin n)) (z : Fin n) :=
  12 * spill G U z + 42 * cross G U z + 12 * (contacts G U z - cross G U z) +
  (∑ u ∈ received G U z, fee25 G U z u) +
  ∑ h ∈ N G z ∩ U, tax74 (bareCore G U h)

noncomputable def weight25 (U : Finset (Fin n)) (z : Fin n) :=
  24 * ((N G z ∩ U).card * (13 - (N G z).card)) + extra25 G U z

end E151Next.Frontier14.Slope
