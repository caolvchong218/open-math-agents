import High13Around

namespace E151Next.Swap63
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {E : SimpleGraph (Fin n)} {U : Finset (Fin n)}

theorem core_clique_free (D : Exact G U) (sub : E ≤ G) (no : ¬ HasHit E)
    (minimal : ∀ F, F < E → HasHit F)
    (reg : ∀ u ∈ U, (N E u).card = 8 ∧ N E u = (N G u) ∩ U)
    (out : ∀ v ∉ U, N E v = ∅) : E.CliqueFree 4 := by
  apply Dense.equality_free E no minimal
  refine le_antisymm (Dense.triangles E no minimal) ?_
  have hsum : (∑ x, (N E x).card) = 8 * U.card := by
    calc
      _ = ∑ x ∈ U, (N E x).card := by
        symm
        apply sum_subset (subset_univ _)
        intro x _ hx
        simp [out x hx]
      _ = ∑ _x ∈ U, 8 := sum_congr rfl (fun x hx => (reg x hx).1)
      _ = _ := by simp [Nat.mul_comm]
  have he (x : Fin n) : (N E x).card = E.degree x := by
    rw [← E.card_neighborFinset_eq_degree]
    congr 1
    ext y
    simp [memN]
  simp only [he,E.sum_degrees_eq_twice_card_edges] at hsum
  have ub : (∑ x, linkSum E x) ≤ 24 * U.card := by
    rw [← D.tot]
    have outsum : (∑ x ∈ U, linkSum E x) = ∑ x, linkSum E x := by
      apply sum_subset (subset_univ _)
      intro x _ hx
      simp [linkSum,out x hx]
    rw [← outsum]
    refine sum_le_sum fun x _ => ?_
    have hsub : N E x ⊆ N G x := fun _ h => (memN G).mpr (sub ((memN E).mp h))
    unfold linkSum
    refine (sum_le_sum (g := c G x) ?_).trans (sum_le_sum_of_subset hsub)
    intro v _
    apply card_le_card
    exact fun _ hy => mem_filter.mpr ⟨hsub (mem_filter.mp hy).1,sub (mem_filter.mp hy).2⟩
  rw [sum_links_eq_six] at ub
  omega

theorem sparse_link (D : Exact G U) (sub : E ≤ G) (k4 : E.CliqueFree 4)
    (reg : ∀ u ∈ U, (N E u).card = 8 ∧ N E u = (N G u) ∩ U)
    (u : Fin n) (hu : u ∈ U) (x : Fin n) (hx : x ∈ N E u) (y : Fin n)
    (hy : y ∈ N E u) (ne : x ≠ y) :
    (((N E u).filter (E.Adj x)).filter (E.Adj y)).card ≤ 2 := by
  have ux := (memN E).mp hx
  have uy := (memN E).mp hy
  have xU : x ∈ U := (mem_inter.mp ((reg u hu).2 ▸ hx : x ∈ (N G u) ∩ U)).2
  have yU : y ∈ U := (mem_inter.mp ((reg u hu).2 ▸ hy : y ∈ (N G u) ∩ U)).2
  by_cases join : G.Adj x y
  · have xy : E.Adj x y := by
      apply (memN E).mp
      rw [(reg x xU).2]
      exact mem_inter.mpr ⟨(memN G).mpr join,yU⟩
    by_contra! big
    obtain ⟨z,hz⟩ := card_pos.mp (lt_trans (by decide : 0 < 2) big)
    obtain ⟨hz',yz⟩ := mem_filter.mp hz
    obtain ⟨hz'',xz⟩ := mem_filter.mp hz'
    have uz := (memN E).mp hz''
    have tri : E.IsNClique 3 {x,y,z} := is3Clique_iff.mpr ⟨x,y,z,xy,xz,yz,rfl⟩
    apply k4 {u,x,y,z}
    refine ⟨?_,?_⟩
    · rw [coe_insert]
      apply tri.isClique.insert
      intro w hw _
      simp only [mem_coe,mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl|rfl
      · exact ux
      · exact uy
      · exact uz
    · simp [ux.ne,uy.ne,uz.ne,xy.ne,xz.ne,yz.ne]
  have oy : y ∈ outer G x := mem_filter.mpr ⟨mem_univ _,ne.symm,join⟩
  refine le_trans (card_le_card ?_) (three_around G D xU oy (sub ux) (sub uy))
  intro z hz
  obtain ⟨h,yz⟩ := mem_filter.mp hz
  obtain ⟨i,xz⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨(memN G).mpr (sub ((memN E).mp i)),sub xz⟩,sub yz⟩

end E151Next.Swap63
#print axioms E151Next.Swap63.core_clique_free
#print axioms E151Next.Swap63.sparse_link
