import High14LowerPressure

namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.Outside.Counting E151Next.Outside.Joint
open E151Next.Outside.Labels E151Next.Outside.Global
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z : Fin n}

private lemma low20 (D : Frontier14.Data G U) (J : Joined G U)
    (hz : z ∉ U) (walk : 10*(N G z ∩ U).card ≤ 40 + NearFlow.spill G U z + contacts G U z)
    (hd : (N G z).card < 12) :
    48*(received G U z).card + 144*(N G z ∩ U).card ≤ 144+cost G U z := by
  have sub := card_le_card (received_sub G U z)
  have raw := active_cap G D z
  unfold cost
  rcases (show (N G z).card ≤ 9 ∨ (N G z).card = 10 ∨ (N G z).card = 11 by omega) with h|h|h
  · have gap : 14 - (N G z).card = 13 - (N G z).card + 1 := by omega
    rw [gap,Nat.add_mul,one_mul,Nat.mul_comm (13-(N G z).card)] at raw
    have m := Nat.mul_le_mul_left (N G z ∩ U).card
      (show 4 ≤ 13 - (N G z).card by omega)
    omega
  · have tighter := three_tight G D hz h
    rw [h] at raw ⊢
    unfold fees
    by_cases small : (N G z ∩ U).card ≤ 5 <;> omega
  have fzero : fees G U z = 0 := by
    apply sum_eq_zero
    intro u hu
    rw [joined_zero G J (active_sub G hu)]
    decide
  have w := weighted G D h
  rw [h] at raw ⊢
  by_cases small : (N G z ∩ U).card = 0 <;> omega

/-- A support of order twenty forces three units per label after the
first, up from the general bound of five halves. A unit here is 48. -/
lemma column20 (D : Frontier14.Data G U) (J : Joined G U)
    (hm : U.card = 20) (hz : z ∉ U) :
    48*(received G U z).card + 144*(N G z ∩ U).card ≤ 144+cost G U z := by
  have walk : 10*(N G z ∩ U).card ≤ 40 + NearFlow.spill G U z + contacts G U z := by
    have h := Outside.Next.walk_strength G D.diam D.core hz
    unfold NearFlow.spill
    unfold over at h
    omega
  rcases lt_or_ge (N G z).card 12 with small|large
  · exact low20 G D J hz walk small
  exact high20 G D J hz walk large

variable (E : SimpleGraph (Fin n))

/-- The twenty-point support gives at least 45 excess labels apart
from shortfall. The global budget then forces shortfall at least 30,
whereas the support bound gives at most two. -/
theorem reject20 (D : Frontier14.Data G U) (hn : n = 75) (hm : U.card = 20)
    (sub : E ≤ G) (no : ¬ HasHit E) (minimal : ∀ F, F < E → HasHit F)
    (inside : ∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ links G U u)
    (out : ∀ v ∉ U, N E v = ∅)
    (budget : (∑ z ∈ Uᶜ, cost G U z) + 120*(∑ u ∈ U, short14 G U u) ≤
      288*U.card + 48*(∑ z ∈ Uᶜ, (received G U z).card)) : False := by
  have common : Joined G U := by
    intro a ha b hb ab
    obtain ⟨x,xu,ax,bx⟩ := common20 G E D (by omega) (by omega) sub no minimal inside out ha hb ab
    exact ⟨x,xu,sub ax,sub bx⟩
  have cap := (lower20 G E D (by omega) sub no minimal inside out).2 hm
  have all := sum_le_sum (s := Uᶜ) (fun _ hz => column20 G D common hm (mem_compl.mp hz))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,smul_eq_mul,
    card_compl,Fintype.card_fin] at all
  have cut := cut_short14 G D
  omega

end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.reject20
