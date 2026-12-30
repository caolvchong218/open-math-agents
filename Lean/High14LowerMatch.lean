import High14LowerMatchColumn
namespace E151Next.Frontier14.Slope.Patch
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside E151Next.Outside.Joint
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {u v : Fin n}

lemma single_mass (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card ≤ 21)
    (H : Single G U u v) : (∑ x ∈ U, bareCore G U x) ≤ 2 := by
  have hi (x : Fin n) (hx : x ∈ U) :
      bareCore G U x ≤ if x ∈ ({u,v} : Finset (Fin n)) then 1 else 0 := by
    split
    · exact match_cap G D hn hm hx
    next miss =>
      by_contra! pos
      obtain ⟨y,hy⟩ := card_pos.mp pos
      obtain ⟨ym,br⟩ := mem_filter.mp hy
      rcases H.test G hx (mem_inter.mp ym).2 br with ⟨x1,_⟩|⟨x1,_⟩ <;> simp [x1] at miss
  have sum := sum_le_sum hi
  rw [← card_filter] at sum
  have sub : (U.filter fun x => x ∈ ({u,v} : Finset (Fin n))) ⊆ ({u,v} : Finset (Fin n)) :=
    fun _ m => (mem_filter.mp m).2
  exact sum.trans ((card_le_card sub).trans (by rw [card_pair H.2.2.1.1.ne]))

theorem no_single (D : Frontier14.Data G U) (hn : n = 74)
    (hm : U.card = 21)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) :
    ¬ Single G U u v := by
  intro H
  have mass := single_mass G D hn hm.le H
  have budget := cash G D hn hm lower point
  have walk := walk14 G D
  have cut := cut_short14 G D
  have size : (Uᶜ).card + U.card = 74 := by simp [hn]
  have loss := Clear.shadow_bound G D
  have inc := sum_le_sum (s := Uᶜ) (fun z _ => card_le_card (received_sub G U z))
  have cols := sum_le_sum (s := Uᶜ) (fun z hz =>
    charge21 G D hn hm.le H (mem_compl.mp hz))
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at cols budget
  rw [hm] at walk
  omega


end E151Next.Frontier14.Slope.Patch
#print axioms E151Next.Frontier14.Slope.Patch.no_single
