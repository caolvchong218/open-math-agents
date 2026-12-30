import High13Swap61GlobalPlus
import High14UpperBase

namespace E151Next.Frontier14
open E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}



private lemma inner_cost (D : Frontier14.Data G U) {x : Fin n} (hx : x ∈ U) (u : Fin n) :
    cross G (Uᶜ \ N G u) x + 8 ≤ triangleDegree G x := by
  let A := (N G x ∩ (Uᶜ \ N G u)).filter fun y => ¬ Bare G x y
  have sub : A ∪ links G U x ⊆ (N G x).filter fun y => ¬ Bare G x y := by
    intro y hy
    rcases mem_union.mp hy with a|l
    · exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp a).1).1,(mem_filter.mp a).2⟩
    obtain ⟨z,hz,yz⟩ := (mem_filter.mp l).2
    exact mem_filter.mpr ⟨links_sub G U x l,fun b => b.2 z (mem_filter.mp hz).2 yz⟩
  have dis : Disjoint A (links G U x) := by
    refine Finset.disjoint_left.mpr (fun y a l => ?_)
    exact mem_compl.mp (mem_sdiff.mp (mem_inter.mp (mem_filter.mp a).1).2).1 (links_core G U x l)
  have le := card_le_card sub
  rw [card_union_of_disjoint dis] at le
  exact (Nat.add_le_add_left (D.core.eight x hx) _).trans le

private lemma outer_cost {u x : Fin n} (hu : u ∈ U) (hx : x ∈ N G u) :
    cross G (Uᶜ \ N G u) x + (if ¬ Bare G u x then 2 else 0) ≤ triangleDegree G x := by
  let A := (N G x ∩ (Uᶜ \ N G u)).filter fun y => ¬ Bare G x y
  let T := (N G x).filter fun y => ¬ Bare G x y
  have sub : A ⊆ T :=
    fun _ h => mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  by_cases br : Bare G u x
  · rw [if_neg (not_not.mpr br),add_zero]
    exact card_le_card sub
  have ux := (memN G).mp hx
  obtain ⟨y,uy,xy⟩ : ∃ y, G.Adj u y ∧ G.Adj x y := by
    by_contra! no
    exact br ⟨ux,no⟩
  have ut : u ∈ T := mem_filter.mpr ⟨(memN G).mpr ux.symm,fun b => b.2 y xy uy⟩
  have yt : y ∈ T := mem_filter.mpr ⟨(memN G).mpr xy,fun b => b.2 u ux.symm uy.symm⟩
  have ua : u ∉ A := fun h =>
    mem_compl.mp (mem_sdiff.mp (mem_inter.mp (mem_filter.mp h).1).2).1 hu
  have ya : y ∉ A := fun h =>
    (mem_sdiff.mp (mem_inter.mp (mem_filter.mp h).1).2).2 ((memN G).mpr uy)
  have le := card_le_card (insert_subset ut (insert_subset yt sub))
  rw [card_insert_of_notMem (by simp [uy.ne,ua]),card_insert_of_notMem ya] at le
  rw [if_pos br]
  exact le

/-- Keep only the exterior spill targets not adjacent to u. A triangle
through ux now saves the two distinct incidences to u and its third vertex. -/
theorem strong_triangle (D : Frontier14.Data G U) {u : Fin n} (hu : u ∈ U) :
    4 * outerSpill G U u + 28 * gap G U u + 4 * bareCore G U u +
      2 * (∑ v ∈ N G u ∩ U, (triangleDegree G v - 8)) + 4 * cross G Uᶜ u ≤
      4 * extra G u + 4 * triangleLoss G U u := by
  have row (x : Fin n) (hx : x ∈ N G u) :
      cross G (Uᶜ \ N G u) x + (if x ∈ U then 14 else 0) + (if ¬ Bare G u x then 2 else 0) +
        (if x ∈ U ∧ Bare G u x then 2 else 0) +
        (if x ∈ U then triangleDegree G x - 8 else 0) +
        (if x ∈ Uᶜ ∧ ¬ Bare G u x then 2 else 0) ≤ 2 * triangleDegree G x := by
    by_cases core : x ∈ U
    · have b := inner_cost G D core u
      have t := (D.core.eight x core).trans (triangle_degree_core G U x)
      by_cases br : Bare G u x <;> simp [br,core] <;> omega
    have c := outer_cost G hu hx
    by_cases br : Bare G u x
    · simp [core,br] at c ⊢
      omega
    simp [core,br] at c ⊢
    omega
  have tot := sum_le_sum (s := N G u) row
  simp only [sum_add_distrib,← sum_filter,← filter_filter,filter_mem_eq_inter,
    sum_const,smul_eq_mul,mul_one,← mul_sum] at tot
  have id := triangle_loss_eq G D.core u
  have eq := gap_card G U u
  have aux : (∑ x ∈ N G u, cross G (Uᶜ \ N G u) x) + 14 * gap G U u + 2 * bareCore G U u +
      (∑ v ∈ N G u ∩ U, (triangleDegree G v - 8)) + 2 * cross G Uᶜ u ≤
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
      ∑ x ∈ N G u, cross G (Uᶜ \ N G u) x := by
    apply le_of_eq
    unfold cross
    have eq (x : Fin n) :
        ((N G x ∩ (Uᶜ \ N G u)).filter fun z => ¬ Bare G x z) =
        (Uᶜ \ N G u).filter (fun z => G.Adj x z ∧ ¬ Bare G x z) := by
      ext z
      simp [memN,and_left_comm,and_comm,and_assoc]
    simp only [eq,card_filter]
    rw [sum_comm]

  unfold outerSpill
  omega

end E151Next.Frontier14
#print axioms E151Next.Frontier14.strong_triangle
