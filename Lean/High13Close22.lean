import High13SevenBridge
import High13Close21
import High13Drop
import High13OutsideNext
import High13SwapBudget22
import High13SwapThree
import High13Twenty

namespace E151Next.Outside.Next
open E151Next.Outside.Joint
open SimpleGraph Finset E151Bounded HighSwap Labels OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

theorem no_22 (D : NearFlow.Data G U) (hn : n = 62)
    (lower : 24 * U.card ≤ ∑ u ∈ U, linkSum G u)
    (size : U.card = 22) : False := by
  have deg (x : Fin n) : (N G x).card ≤ 12 := Nat.le_of_lt_succ (D.degree x)
  have gap := E151Next.Outside.Next.small_shortfall G hn D.fail D.diam deg D.core size
  have flow := NearFlow.exterior_budget22 G D lower hn size gap
  have loss := loss_bound G D.fail U (hub G U)
  have no := no_bare_left G U
  refine E151Next.Outside.Next.impossible G hn D.fail D.diam deg D.core size flow loss ?_ ?_
  · intro z zo hd ht
    exact singles_three_local G D.fail zo sdiff_subset
      (fun u hu v hv => no u hu v (mem_sdiff.mp hv).1)
      (fun u hu v hv => no u hu v (mem_inter.mp hv).2) hd ht
  intro z zo hd ht hs m
  exact SevenColumns.critical_two G D.fail zo sdiff_subset no
    (fun _ hu => inner_eight G D.core hu) hd ht hs m

theorem at_least_23 (E : SimpleGraph (Fin n)) (D : NearFlow.Data G U)
    (hn : n = 62) (lower : 24 * U.card ≤ ∑ u ∈ U, linkSum G u)
    (sub : E ≤ G) (no : ¬ HasHit E) (mini : ∀ F, F < E → HasHit F)
    (inside : ∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ links G U u)
    (out : ∀ v ∉ U, N E v = ∅) : 23 ≤ U.card := by
  have deg (x : Fin n) : (N G x).card ≤ 12 := Nat.le_of_lt_succ (D.degree x)
  have low := Joint.at_least_22 G E D hn lower sub no mini inside out
  by_contra! small
  exact no_22 G D hn lower (by omega)

end E151Next.Outside.Next
#print axioms E151Next.Outside.Next.no_22
#print axioms E151Next.Outside.Next.at_least_23
