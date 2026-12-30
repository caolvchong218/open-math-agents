import High14Upper74FlatColumn
import High14Upper74FlatPay
import High14Upper74Interval25
import High14LowerTwentyFour
import High14BranchFlat

namespace E151Next
open SimpleGraph Finset E151Bounded Frontier14 Frontier14.Slope
open E151Next.Outside.Joint
open scoped Classical

theorem Frontier14.Slope.flat_upper {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}
    (D : Frontier14.Data G U) (W : NearFlow.Witness22 G U)
    (hn : n = 74) (hm : U.card ≤ 25)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + NearFlow.cross G Uᶜ u ≤ linkSum G u) : U.card ≤ 24 := by
  have cap := Flat.budget G D hn hm lower point
  have rows := sum_le_sum (s := Uᶜ) fun z hz =>
    Flat.column G D hn hm (mem_compl.mp hz) (fun hd =>
      nearFlat G D W hn hm (mem_compl.mp hz) hd (vacant25b G D hn hm (mem_compl.mp hz) hd))
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at rows
  have cut := cut_short14 G D
  have q : (Uᶜ).card + U.card = n := by simp
  omega

/-- At order 74, any counterexample leads to an edge-minimal obstruction
whose support has one of four remaining sizes. -/
theorem interval74_24 {n : ℕ} (hn : n = 74) (hs : Erdos151.H n ≤ 14)
    (original : SimpleGraph (Fin n))
    (counter : ¬ original.cliqueTransversalNumber ≤ n - Erdos151.H n) :
    ∃ (G : SimpleGraph (Fin n)) (U : Finset (Fin n)), Frontier14.Data G U ∧
      21 ≤ U.card ∧ U.card ≤ 24 ∧ Budget74 G U ∧
      24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
        (∑ z ∈ Uᶜ, contacts G U z) ≤ (∑ u ∈ U, linkSum G u) ∧
      (∀ u ∈ U, 20 + NearFlow.cross G Uᶜ u ≤ linkSum G u) ∧
      ∃ E : SimpleGraph (Fin n), E ≤ G ∧ ¬ HasHit E ∧ (∀ F, F < E → HasHit F) ∧
      (∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ links G U u) ∧ (∀ u ∉ U, N E u = ∅) := by
  obtain ⟨G,U,D,lo,hi,cash,lower,point,E,sub,no,minimal,inside,out⟩ := interval74_25 hn hs original counter
  have W : NearFlow.Witness22 G U := ⟨E,sub,no,minimal,inside⟩
  refine ⟨G,U,D,?_,flat_upper G D W hn hi lower point,cash,lower,point,E,sub,no,minimal,inside,out⟩
  by_contra! small
  exact reject20_74 G E D hn (by omega) lower point sub no minimal inside out

end E151Next
#print axioms E151Next.interval74_24
