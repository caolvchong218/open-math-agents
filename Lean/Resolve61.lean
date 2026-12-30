import High13Interval21
import High13Swap21Final
import High13Peak21
import High13Low21
import High13OutsideTen

namespace E151Next
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open NearFlow
open scoped Classical

/-- The hypothetical order-61 counterexample has a 21-vertex support.
For every exterior vertex the two required column inequalities follow
from the degree split. Summing them rules the support out. -/
theorem order61 {n : ℕ} (hn : n = 61) (G : SimpleGraph (Fin n)) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  by_contra counter
  obtain ⟨F,U,D,lower,point,hm,E,sub,no,mini,inside,_⟩ := necessary61_21 hn G counter
  have W : Witness22 F U := ⟨E,sub,no,mini,inside⟩
  have per (z : Fin n) (hz : z ∉ U) :
      Column21 F U z ∧ ((∀ u ∈ U, bareCore F U u = 0) → Clean21 F U z) := by
    have d := D.degree z
    by_cases low : (N F z).card ≤ 9
    · have h := Fibre21.low21 F D hm hz low
      exact ⟨h.1,fun _ => h.2⟩
    by_cases ten : (N F z).card = 10
    · exact ⟨ten21 F D hn hm hz ten,fun _ => ten21_clean F D hn hm hz ten⟩
    by_cases eleven : (N F z).card = 11
    · exact Peak21.peak11 F D W hm hz eleven
    have h := Peak21.peak12 F D hz (by omega)
    exact ⟨h.1,fun _ => h.2⟩
  exact reject21_combined F D hn hm lower point (hot_bound21 F D W)
    (fun z hz => (per z hz).1) (fun clear z hz => (per z hz).2 clear)

end E151Next
#print axioms E151Next.order61
