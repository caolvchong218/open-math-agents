import Threshold12

namespace E151Next
open SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open scoped Classical

/-- Adding an isolated vertex increases the guaranteed independence number
by at most one. This lets us settle order 53 with just the 52-point witness. -/
theorem step_bound (n : ℕ) : Erdos151.H (n+1) ≤ Erdos151.H n + 1 := by
  by_cases hn : n = 0
  · have := H_le (n+1)
    omega
  let _ : NeZero n := ⟨hn⟩
  let family : Set ℕ :=
    {k | ∀ F : SimpleGraph (Fin n), F.CliqueFree 3 → ∃ s, F.IsNIndepSet k s}
  have hb : BddAbove family := by
    refine ⟨n,fun k h => ?_⟩
    obtain ⟨s,hs⟩ := h (⊥ : SimpleGraph (Fin n)) (cliqueFree_bot (by decide))
    simpa only [hs.card_eq,card_univ,Fintype.card_fin] using card_le_univ s
  suffices hh : Erdos151.H (n+1) - 1 ∈ family by
    have h : Erdos151.H (n+1) - 1 ≤ Erdos151.H n := le_csSup hb hh
    omega
  intro F tf
  let f : Fin n ↪ Fin (n+1) := ⟨Fin.castSucc,Fin.castSucc_injective n⟩
  obtain ⟨s,hs⟩ := H_attained (F.map f) (cliqueFree_map_iff.mpr tf)
  let t := univ.filter fun v => f v ∈ s
  have hi : F.IsIndepSet ↑t := by
    intro a ha b hb' ne adj
    exact hs.isIndepSet (mem_filter.mp ha).2 (mem_filter.mp hb').2
      (f.injective.ne ne) (map_adj_apply.mpr adj)
  have sub : s ⊆ insert (Fin.last n) (t.image f) := by
    intro x
    refine Fin.lastCases ?_ (fun v => ?_) x
    · exact fun _ => mem_insert_self _ _
    · intro h
      exact mem_insert_of_mem (mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)
  have hl := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_image_of_injective _ f.injective,hs.card_eq] at hl
  obtain ⟨r,hr,sz⟩ := exists_subset_card_eq (s:=t)
    (show Erdos151.H (n+1) - 1 ≤ t.card by omega)
  exact ⟨r,⟨fun _ a _ b => hi (hr a) (hr b),sz⟩⟩

theorem through53 {n : ℕ} (hn : n ≤ 53) (G : SimpleGraph (Fin n)) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  by_cases low : n ≤ 52
  · exact through52 low G
  have : n = 53 := by omega
  subst n
  exact at_most_twelve ((step_bound 52).trans
    (Nat.add_le_add_right (witness52Bound (le_refl 52)) 1)) G

end E151Next
#check @E151Next.through53
#print axioms E151Next.step_bound
#print axioms E151Next.through53
