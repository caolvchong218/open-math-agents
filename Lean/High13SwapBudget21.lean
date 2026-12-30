import High13SwapBudget

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


lemma flow_pressure21 (D : Data G U) (hn : n = 62) {x : Fin n} (hx : x ∈ U) :
    2 * (deficit G U x + 7 * (if ∃ y ∈ N G x ∩ U, Bare G x y then 1 else 0) +
      3 * (if (∃ y ∈ N G x ∩ U, Bare G x y) ∧ (N G x).card < 12 then 1 else 0) +
      (if 11 ≤ (N G x).card then ∑ v ∈ N G x ∩ U, (triangleDegree G v - 8) else 0)) ≤
        cost G U x := by
  by_cases high : 11 ≤ (N G x).card
  · rw [if_pos high]
    have limit := cost_high G D hx high
    have tax := triangle_lower G D.core x
    have bo := bare_indicator G U x
    unfold deficit
    by_cases low : (N G x).card < 12
    · simp only [low,and_true]
      have small : (if ∃ y ∈ N G x ∩ U, Bare G x y then (1 : ℕ) else 0) ≤ 1 := by split <;> omega
      omega
    simp only [low,and_false,if_false]
    omega
  rw [if_neg high]
  have h := low_cost G D hn hx high
  split <;> split <;> omega

lemma high_count21 (D : Data G U) (P : (∑ u ∈ U, outsideShort G U u) ≤ 6)
    {v : Fin n} (hv : v ∈ U) :
    5 ≤ (N G v ∩ U.filter (fun x => 11 ≤ (N G x).card)).card := by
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

lemma cross_bound21 (D : Data G U) (P : (∑ u ∈ U, outsideShort G U u) ≤ 6) :
    5 * ((Uᶜ).filter (fun z => 0 < ∑ x ∈ N G z ∩ U, c G x z)).card ≤
      ∑ x ∈ U.filter (fun x => 11 ≤ (N G x).card),
        ∑ v ∈ N G x ∩ U, (triangleDegree G v - 8) := by
  let H := U.filter fun x => 11 ≤ (N G x).card
  have a := sum_le_sum (s := Uᶜ) (fun z _ => cross_indicator G U z)
  rw [← card_filter,reverse_edges G Uᶜ U (fun z v => if ¬ Bare G v z then 1 else 0)] at a
  have b := sum_le_sum (s := U) (fun _ hv => triangle_cross G D hv)
  apply (Nat.mul_le_mul_left 5 (a.trans b)).trans
  rw [reverse_edges G H U (fun _ v => triangleDegree G v - 8),mul_sum]
  apply sum_le_sum
  intro v hv
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (high_count21 G D P hv)

theorem exterior_budget21 (D : Data G U) (lower : 24 * U.card ≤ ∑ u ∈ U, linkSum G u)
    (hn : n = 62) (_m : U.card ≤ 21) (P : (∑ u ∈ U, outsideShort G U u) ≤ 6) :
    2 * (∑ z ∈ Uᶜ, (12 - (N G z).card) * (N G z ∩ U).card) +
    7 * (U.filter (fun u => ∃ x ∈ N G u ∩ U, Bare G u x)).card +
    3 * ((U.filter (fun u => ∃ x ∈ N G u ∩ U, Bare G u x)).filter
      (fun u => (N G u).card < 12)).card +
    5 * ((Uᶜ).filter (fun z => 0 < ∑ x ∈ N G z ∩ U, c G x z)).card ≤
      4 * U.card + ∑ z ∈ Uᶜ, ∑ h ∈ N G z ∩ U, (slot G U z h).card := by
  have h := (sum_le_sum (s := U) (fun x hx => flow_pressure21 G D hn hx)).trans (cost_bound G D lower)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    ← card_filter,← card_filter,← sum_filter] at h
  rw [filter_filter]
  have main := exterior_incoming G D
  have cross := cross_bound21 G D P
  have small : 8 * (63 - n) * U.card = 8 * U.card := by
    have : 63 - n = 1 := by omega
    rw [this,mul_one]
  rw [small] at h
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.exterior_budget21
