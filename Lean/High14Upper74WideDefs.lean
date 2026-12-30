import High14Upper74Interval23
import High14LowerFine
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Joint E151Next.Outside.Counting
namespace Wide
open E151Next.NearFlow.Press22

noncomputable def tag (U : Finset (Fin n)) (h : Fin n) :=
  if 2 ≤ bareCore G U h then 6 else 3 * bareCore G U h

def warm (U : Finset (Fin n)) (a h : Fin n) : Prop :=
  bareCore G U h = 1 ∧ 3 ≤ ∑ x ∈ spokes G U a h, bareCore G U x

noncomputable def fee (U : Finset (Fin n)) (z a : Fin n) :=
  (if 2 ≤ bareCore G U a then 8 else 3 * bareCore G U a) + if bareCore G U a = 1 ∧ ∃ h ∈ links G U a,
    (N G z).filter (G.Adj a) = {h} ∧ warm G U a h then 2 else 0

noncomputable def charges (U : Finset (Fin n)) (z : Fin n) :=
  (∑ a ∈ active G U z, fee G U z a) + ∑ h ∈ N G z ∩ U, tag G U h

end Wide
end E151Next.Frontier14.Slope
