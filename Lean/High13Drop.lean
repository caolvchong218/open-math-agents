import High13OutsideTotals

namespace E151Next.Outside.Joint

open SimpleGraph Finset E151Bounded HighSwap Labels Counting OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

/-- A discarded single arrival is charged to its starting point.
Reversing the path limits the charge for each distinct intermediary. -/
theorem loss_bound (bad : ¬ G.cliqueTransversalNumber ≤ n - 13)
    (U H : Finset (Fin n)) :
    (∑ z ∈ Uᶜ, ∑ h ∈ N G z ∩ U,
      ((U \ N G z).filter (fun u => (N G z).filter (G.Adj u) = {h})).card) ≤
    (∑ z ∈ Uᶜ, ∑ h ∈ N G z ∩ U,
      (((U \ H) \ N G z).filter (fun u => (N G z).filter (G.Adj u) = {h})).card) +
      ∑ x ∈ H, (N G x ∩ U).card * (13 - (N G x).card) := by
  refine le_trans ?_ (Nat.add_le_add_left (slot_bound G bad Uᶜ H U) _)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro z _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro h _
  change (slot G U z h).card ≤ (slot G (U \ H) z h).card + (slot G H z h).card
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x hx
  obtain ⟨m,e⟩ := mem_filter.mp hx
  obtain ⟨xu,xn⟩ := mem_sdiff.mp m
  apply mem_union.mpr
  by_cases xh : x ∈ H
  · exact Or.inr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨xh,xn⟩,e⟩)
  exact Or.inl (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨xu,xh⟩,xn⟩,e⟩)

theorem no_bare_left (U : Finset (Fin n)) :
    ∀ x ∈ U \ U.filter (fun u => ∃ y ∈ N G u ∩ U, Bare G u y),
      ∀ y ∈ U, ¬ Bare G x y := by
  intro x hx y hy b
  obtain ⟨xu,nh⟩ := mem_sdiff.mp hx
  exact nh (mem_filter.mpr ⟨xu,y,mem_inter.mpr ⟨(memN G).mpr b.1,hy⟩,b⟩)

end E151Next.Outside.Joint

#print axioms E151Next.Outside.Joint.loss_bound
#print axioms E151Next.Outside.Joint.no_bare_left
