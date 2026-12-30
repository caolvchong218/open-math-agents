import High13Swap61GlobalPlus

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}



/-- A bare core edge consumes no triangle incidence at its initial
vertex. Retaining this unit in each of two counts returns four units
to the combined estimate. -/
theorem strong_triangle (D : Data G U) {u : Fin n} (hu : u ∈ U) :
    4 * outerSpill G U u + 28 * gap G U u + 4 * bareCore G U u +
      2 * (∑ v ∈ N G u ∩ U, (triangleDegree G v - 8)) + 2 * cross G Uᶜ u ≤
      4 * extra G u + 4 * triangleLoss G U u := by
  have row (x : Fin n) (hx : x ∈ N G u) :
      cross G Uᶜ x + (if x ∈ U then 14 else 0) + (if ¬ Bare G u x then 2 else 0) +
        (if x ∈ U ∧ Bare G u x then 2 else 0) +
        (if x ∈ U then triangleDegree G x - 8 else 0) +
        (if x ∈ Uᶜ ∧ ¬ Bare G u x then 1 else 0) ≤ 2 * triangleDegree G x := by
    by_cases core : x ∈ U
    · have b := cross_le G D core
      have t := (D.core.eight x core).trans (triangle_degree_core G U x)
      by_cases br : Bare G u x <;> simp [br,core] <;> omega
    have c := cost_last G D hu hx
    by_cases br : Bare G u x
    · simp [core,br] at c ⊢
      omega
    have t := two_triangle G hx br
    simp [core,br] at c ⊢
    omega
  have tot := sum_le_sum (s := N G u) row
  simp only [sum_add_distrib,← sum_filter,← filter_filter,filter_mem_eq_inter,
    sum_const,smul_eq_mul,mul_one,← mul_sum] at tot
  have id := triangle_loss_eq G D.core u
  have eq := gap_card G U u
  have aux : (∑ x ∈ N G u, cross G Uᶜ x) + 14 * gap G U u + 2 * bareCore G U u +
      (∑ v ∈ N G u ∩ U, (triangleDegree G v - 8)) + cross G Uᶜ u ≤
      2 * triangleLoss G U u := by
    unfold triangleDegree at tot id ⊢
    unfold bareCore cross
    unfold cross at tot
    omega
  have h := sum_le_sum (s := Uᶜ \ N G u) (fun z _ => spill_row G u z)
  rw [← mul_sum,sum_add_distrib] at h
  have a : (∑ z ∈ Uᶜ \ N G u, (c G u z + ((N G u).filter (Bare G z)).card - 4)) ≤ extra G u :=
    sum_le_sum_of_subset (spill_sub G hu)
  have b : (∑ z ∈ Uᶜ \ N G u, ((N G u).filter (fun x => G.Adj x z ∧ ¬ Bare G x z)).card) ≤
      ∑ x ∈ N G u, cross G Uᶜ x := by
    refine le_trans (sum_le_sum_of_subset sdiff_subset) (le_of_eq ?_)
    unfold cross
    have eq (x : Fin n) :
        ((N G x ∩ Uᶜ).filter fun z => ¬ Bare G x z) =
        (Uᶜ).filter (fun z => G.Adj x z ∧ ¬ Bare G x z) := by
      ext z
      simp [memN,and_left_comm,and_comm]
    simp only [eq,card_filter]
    rw [sum_comm]

  unfold outerSpill
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.strong_triangle
