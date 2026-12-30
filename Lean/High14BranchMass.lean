import High14BranchCut
import High14LowerCritical

namespace E151Next.Frontier14.Slope.Single
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Flexible14
open E151Next.NearFlow (bareCore spill cross rough)
open E151Next.NearFlow.Press22 (spokes spokes_ind spokes_link)
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U W : Finset (Fin n)}
    {z h k a b w v x y : Fin n}
open Doubled (doubles)
open E151Next.Outside.Joint
open E151Next.NearFlow (reverse_edges)



theorem twice (U : Finset (Fin n)) (u : Fin n) :
    2 * rough G U u ≤ ∑ x ∈ U, bareCore G U x := by
  let S := N G u ∩ U
  let L := U \ S
  have su : S ⊆ U := inter_subset_right
  have l (x : Fin n) (xm : x ∈ S) :
      bareCore G U x = ∑ y ∈ N G x ∩ L, if Bare G x y then 1 else 0 := by
    rw [←card_filter]
    unfold bareCore
    congr 1
    ext y
    constructor
    · intro hy
      obtain ⟨m,b⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp m).1,mem_sdiff.mpr ⟨(mem_inter.mp m).2,
        fun ys => b.2 u ((memN G).mp (mem_inter.mp xm).1).symm
          ((memN G).mp (mem_inter.mp ys).1).symm⟩⟩,b⟩
    intro hy
    obtain ⟨m,b⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp m).1,(mem_sdiff.mp (mem_inter.mp m).2).1⟩,b⟩
  have le : (∑ x ∈ S, bareCore G U x) ≤ ∑ y ∈ L, bareCore G U y := by
    rw [sum_congr rfl l,reverse_edges G S L (fun x y => if Bare G x y then 1 else 0)]
    apply sum_le_sum
    intro y _
    rw [←card_filter]
    exact card_le_card fun x hx => mem_filter.mpr
      ⟨mem_inter.mpr ⟨(mem_inter.mp (mem_filter.mp hx).1).1,su (mem_inter.mp (mem_filter.mp hx).1).2⟩,
        bare_reverse G (mem_filter.mp hx).2⟩
  have sp : (∑ y ∈ L, bareCore G U y) + (∑ x ∈ S, bareCore G U x) = ∑ x ∈ U, bareCore G U x :=
    sum_sdiff su
  change 2 * (∑ x ∈ S, bareCore G U x) ≤ _
  omega

theorem rough_cap (five : (∑ x ∈ U, bareCore G U x) ≤ 5) (u : Fin n) :
    rough G U u ≤ 2 := by
  have := twice G U u
  omega

theorem spoke_floor (au : a ∈ U) (ah : G.Adj a h) :
    (∑ x ∈ spokes G U a h, bareCore G U x) + bareCore G U a ≤ rough G U a := by
  let B := (N G a ∩ U).filter (Bare G a)
  have lim : bareCore G U a ≤ ∑ x ∈ B, bareCore G U x := by
    have q : (∑ x ∈ B, (1:ℕ)) ≤ ∑ x ∈ B, bareCore G U x := by
      apply sum_le_sum
      intro x xb
      have xa := bare_reverse G (mem_filter.mp xb).2
      exact card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr xa.1,au⟩,xa⟩⟩
    rw [sum_const,smul_eq_mul,mul_one] at q
    exact q
  have d : Disjoint (spokes G U a h) B := disjoint_left.mpr fun x xs xb =>
    (mem_filter.mp xb).2.2 h ah (mem_filter.mp xs).2.1.symm
  have li : spokes G U a h ⊆ N G a ∩ U := fun x xs =>
    mem_inter.mpr ⟨(memN G).mpr (mem_filter.mp xs).2.2.1,(mem_filter.mp xs).1⟩
  have le := sum_le_sum_of_subset (f := bareCore G U)
    (union_subset li (show B ⊆ N G a ∩ U from filter_subset _ _))
  rw [sum_union d] at le
  exact (Nat.add_le_add_left lim _).trans le

theorem spoke_one (five : (∑ x ∈ U, bareCore G U x) ≤ 5) (au : a ∈ U)
    (ba : bareCore G U a = 1) (ah : G.Adj a h) :
    (∑ x ∈ spokes G U a h, bareCore G U x) ≤ 1 := by
  have := rough_cap G five a
  have := spoke_floor G au ah
  omega

end E151Next.Frontier14.Slope.Single
#print axioms E151Next.Frontier14.Slope.Single.rough_cap
#print axioms E151Next.Frontier14.Slope.Single.spoke_one
