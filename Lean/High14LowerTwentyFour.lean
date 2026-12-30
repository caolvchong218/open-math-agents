import High14LowerRatio
import High14Upper74Clean
import High14Upper74Three
namespace E151Next.Frontier14.Slope

open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.Outside.Counting E151Next.Outside.Joint
open E151Next.NearFlow (cross spill)
open scoped Classical
variable {n : ℕ} (G E : SimpleGraph (Fin n)) {U : Finset (Fin n)}

/-- At order 74 the support of a minimal obstruction cannot have size
twenty. Summing the column estimates against both global budgets
would give 1100 + 6 P ≤ 1096, where P is the total shortfall. -/
theorem reject20_74 (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 20)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u)
    (sub : E ≤ G) (no : ¬ HasHit E) (minimal : ∀ F, F < E → HasHit F)
    (inside : ∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ links G U u)
    (out : ∀ v ∉ U, N E v = ∅) : False := by
  obtain ⟨J,small⟩ := Sharp.small20 G E D (by omega) hm sub no minimal inside out
  have budget := clean_budget G D hn hm J lower point
  have walk := walk14 G D
  have cut := cut_short14 G D
  have size : (Uᶜ).card = 54 := by
    rw [card_compl,Fintype.card_fin,hm,hn]
  have eq := sum_congr (s₁ := Uᶜ) rfl (fun z _ => Clean.raw_eq G D J small z)
  have inc := sum_le_sum (s := Uᶜ) (fun z _ => card_le_card (received_sub G U z))
  have cols := sum_le_sum (s := Uᶜ) (fun z hz =>
    Clean.ratio_column G D J hm small (mem_compl.mp hz) (fun hd ht => by
      have := three_clean G D J (mem_compl.mp hz) hd ht
      omega))
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at cols budget
  rw [size,hm,eq] at walk
  rw [size] at cols
  rw [hm] at cut
  omega

end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.reject20_74
