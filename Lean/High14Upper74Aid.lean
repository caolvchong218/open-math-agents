import High14Upper74Budget
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


namespace Slope26

def liable (U : Finset (Fin n)) (x : Fin n) : Prop :=
  (N G x ∩ U).card = 11 ∧ 3 ≤ ∑ h ∈ N G x ∩ U, short14 G U h

def relay (U : Finset (Fin n)) (z x : Fin n) : Prop :=
  2 ≤ ((N G x ∩ U).filter (G.Adj z)).card

end Slope26
end E151Next.Frontier14.Slope
