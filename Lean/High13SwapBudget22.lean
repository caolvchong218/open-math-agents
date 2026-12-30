import High13SwapBudget21

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


lemma high_count22 (D : Data G U) (P : (∑ u ∈ U, outsideShort G U u) ≤ 9)
    {v : Fin n} (hv : v ∈ U) :
    4 ≤ (N G v ∩ U.filter (fun x => 11 ≤ (N G x).card)).card := by
  let L := U.filter fun x => ¬ 11 ≤ (N G x).card
  have low (x : Fin n) (hx : x ∈ L) : 2 ≤ outsideShort G U x := by
    obtain ⟨xu,xl⟩ := mem_filter.mp hx
    have := split_degree G U x
    have := inner_eight G D.core xu
    unfold outsideShort
    omega
  have bound := (sum_le_sum (s := L) low).trans
    ((sum_le_sum_of_subset (filter_subset _ _)).trans P)
  rw [sum_const,smul_eq_mul] at bound
  have inc : N G v ∩ U ⊆ N G v ∩ U.filter (fun x => 11 ≤ (N G x).card) ∪ L := by
    intro x hx
    obtain ⟨xn,xu⟩ := mem_inter.mp hx
    by_cases high : 11 ≤ (N G x).card
    · exact mem_union_left _ (mem_inter.mpr ⟨xn,mem_filter.mpr ⟨xu,high⟩⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨xu,high⟩)
  have := (inner_eight G D.core hv).trans ((card_le_card inc).trans (card_union_le _ _))
  omega

lemma cross_bound22 (D : Data G U) (P : (∑ u ∈ U, outsideShort G U u) ≤ 9) :
    4 * (∑ z ∈ Uᶜ, ((N G z ∩ U).filter (fun u => ¬ Bare G z u)).card) ≤
      ∑ x ∈ U.filter (fun x => 11 ≤ (N G x).card),
        ∑ v ∈ N G x ∩ U, (triangleDegree G v - 8) := by
  let H := U.filter fun x => 11 ≤ (N G x).card
  have flip : (∑ z ∈ Uᶜ, ((N G z ∩ U).filter (fun u => ¬ Bare G z u)).card) =
      ∑ v ∈ U, ∑ z ∈ N G v ∩ Uᶜ, if ¬ Bare G v z then 1 else 0 := by
    rw [reverse_edges G U Uᶜ (fun v z => if ¬ Bare G v z then 1 else 0)]
    simp only [card_filter]
    apply sum_congr rfl
    intro z _
    apply sum_congr rfl
    intro u _
    have eq : Bare G z u ↔ Bare G u z := ⟨bare_reverse G,bare_reverse G⟩
    simp only [eq]
  rw [flip]
  have b := sum_le_sum (s := U) (fun _ hv => triangle_cross G D hv)
  apply (Nat.mul_le_mul_left 4 b).trans
  rw [reverse_edges G H U (fun _ v => triangleDegree G v - 8),mul_sum]
  apply sum_le_sum
  intro v hv
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (high_count22 G D P hv)

theorem exterior_budget22 (D : Data G U) (lower : 24 * U.card ≤ ∑ u ∈ U, linkSum G u)
    (hn : n = 62) (_m : U.card = 22) (P : (∑ u ∈ U, outsideShort G U u) ≤ 9) :
    2 * (∑ z ∈ Uᶜ, (12 - (N G z).card) * (N G z ∩ U).card) +
    7 * (U.filter (fun u => ∃ x ∈ N G u ∩ U, Bare G u x)).card +
    3 * ((U.filter (fun u => ∃ x ∈ N G u ∩ U, Bare G u x)).filter
      (fun u => (N G u).card < 12)).card +
    4 * (∑ z ∈ Uᶜ, ((N G z ∩ U).filter (fun u => ¬ Bare G z u)).card) ≤
      4 * U.card + ∑ z ∈ Uᶜ, ∑ h ∈ N G z ∩ U, (slot G U z h).card := by
  have h := (sum_le_sum (s := U) (fun x hx => flow_pressure21 G D hn hx)).trans (cost_bound G D lower)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    ← card_filter,← card_filter,← sum_filter] at h
  rw [filter_filter]
  have main := exterior_incoming G D
  have cross := cross_bound22 G D P
  have small : 8 * (63 - n) * U.card = 8 * U.card := by
    have : 63 - n = 1 := by omega
    rw [this,mul_one]
  rw [small] at h
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.exterior_budget22
