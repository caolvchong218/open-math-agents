import High14Upper74BendCross
namespace E151Next.Frontier14.Slope.Bend
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Flexible14
open E151Next.NearFlow (bareCore spill cross rough)
open E151Next.NearFlow.Press22 (spokes spokes_ind spokes_link)
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U W : Finset (Fin n)}
    {z h k a b w v x y : Fin n}
open Doubled (doubles)




private lemma drop_one (U : Finset (Fin n)) (h x : Fin n) :
    (N G h ∩ U).card ≤ (N G h ∩ U.erase x).card + 1 := by
  have inc : N G h ∩ U ⊆ insert x (N G h ∩ U.erase x) := by
    intro v vm
    by_cases eq : v = x
    · exact mem_insert.mpr (.inl eq)
    exact mem_insert_of_mem (mem_inter.mpr
      ⟨(mem_inter.mp vm).1,mem_erase.mpr ⟨eq,(mem_inter.mp vm).2⟩⟩)
  exact (card_le_card inc).trans (card_insert_le _ _)

private lemma no_drop (U : Finset (Fin n)) (h x : Fin n) (miss : ¬ G.Adj h x) :
    (N G h ∩ U).card ≤ (N G h ∩ U.erase x).card := by
  apply card_le_card
  intro v vm
  exact mem_inter.mpr ⟨(mem_inter.mp vm).1,mem_erase.mpr
    ⟨fun eq => miss (eq ▸ (memN G).mp (mem_inter.mp vm).1),(mem_inter.mp vm).2⟩⟩


lemma clean_at {r : Fin n} (ub : b ∈ U) (ur : bareCore G U r ≤ 1)
    (ct : bareCore G U r = 0 ∨ Bare G r b) :
    ∀ y ∈ U.erase b, ¬ Bare G r y := by
  intro y yw by'
  have mem : y ∈ (N G r ∩ U).filter (Bare G r) :=
    mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr by'.1,mem_of_mem_erase yw⟩,by'⟩
  rcases ct with nl|br
  · have pos : 0 < bareCore G U r := card_pos.mpr ⟨y,mem⟩
    omega
  exact (mem_erase.mp yw).1 (card_le_one.mp ur _ mem _
    (mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr br.1,ub⟩,br⟩))

/-- With at most two bare edges in the core, a one-incidence column
forces two disjoint bare edges. One joins the two label neighbourhoods,
and both label links have exactly eight vertices. -/
theorem double (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 12)
    (ht : (N G z ∩ U).card = 2) (e : spill G U z = 0) (p : cross G U z = 0)
    (aa : a ∈ active G U z) (lab : (N G z).filter (G.Adj a) = {h})
    (small : bareCore G U a + rough G U z ≤ 1)
    (wit : NearFlow.Witness22 G U) (five : (∑ x ∈ U, bareCore G U x) ≤ 5) :
    ∃ k ∈ N G z ∩ U, k ≠ h ∧ bareCore G U h = 0 ∧
      (links G U h).card = 8 ∧ (links G U k).card = 8 ∧
      (N G h ∩ U).card = 8 ∧ (N G k ∩ U).card = 8 + bareCore G U k ∧
      ∃ b ∈ U,
        ((bareCore G U a = 1 ∧ bareCore G U k = 0 ∧ b ∈ links G U k ∧ Bare G a b) ∨
         (bareCore G U a = 0 ∧ bareCore G U k = 1 ∧ b ∈ links G U h ∧ Bare G k b)) ∧
        ∃ x ∈ U.erase b, ∃ y ∈ U.erase b, Bare G x y ∧ G.Adj h x ∧ G.Adj k y := by
  obtain ⟨k,kt,kh,bh,local'⟩ := consequence G D hz hd ht e p aa lab small wit five
  obtain ⟨am,i,hh,_,ax⟩ := active_in G aa
  have hEq := singleton_injective (ax.symm.trans lab)
  subst i
  have au := (mem_sdiff.mp am).1
  have hu := (mem_inter.mp hh).2
  have ku := (mem_inter.mp kt).2
  have ah : G.Adj a h := (mem_filter.mp (show h ∈ (N G z).filter (G.Adj a) by rw [lab];simp)).2
  obtain ⟨b,bu,hit⟩ : ∃ b ∈ U,
        ((bareCore G U a = 1 ∧ bareCore G U k = 0 ∧ b ∈ links G U k ∧ Bare G a b) ∨
         (bareCore G U a = 0 ∧ bareCore G U k = 1 ∧ b ∈ links G U h ∧ Bare G k b)) := by
    rcases local' with ⟨ba,bk,b,bl,br⟩|⟨ba,bk,b,bl,br⟩
    · exact ⟨b,links_core G U k bl,.inl ⟨ba,bk,bl,br⟩⟩
    exact ⟨b,links_core G U h bl,.inr ⟨ba,bk,bl,br⟩⟩
  have kb : G.Adj k b := hit.elim (fun t => (memN G).mp (links_sub G U k t.2.2.1))
    (fun t => t.2.2.2.1)
  have hb : h ≠ b := by
    intro eq
    exact (show Bare G z h from by
      by_contra no
      have : 0 < cross G U z := card_pos.mpr ⟨h,mem_filter.mpr ⟨hh,no⟩⟩
      omega).2 k ((memN G).mp (mem_inter.mp kt).1) (eq.symm ▸ kb.symm)
  have ab : a ≠ b := fun eq => kh (mem_singleton.mp (show k ∈ ({h} : Finset (Fin n)) by
    rw [← lab]
    exact mem_filter.mpr ⟨(mem_inter.mp kt).1,eq.symm ▸ kb.symm⟩))
  have barebudget : (∑ x ∈ U.erase b, bareCore G (U.erase b) x) ≤ 3 := by
    rcases hit with ha|hk
    · have := peel G bu au (bare_reverse G ha.2.2.2)
      omega
    have := peel G bu ku (bare_reverse G hk.2.2.2)
    omega
  have clean : ∀ x ∈ U.erase b, ¬ Bare G h x ∧ ¬ Bare G k x ∧ ¬ Bare G a x := by
    intro x xw
    refine ⟨clean_at G bu (by omega : bareCore G U h ≤ 1) (.inl bh) x xw,?_,?_⟩
    · exact clean_at G bu (r := k) (by rcases hit with q|q <;> omega)
        (hit.elim (fun q => .inl q.2.1) (fun q => .inr q.2.2.2)) x xw
    exact clean_at G bu (r := a) (by rcases hit with q|q <;> omega)
      (hit.elim (fun q => .inr q.2.2.2) (fun q => .inl q.1)) x xw
  have li := D.core.eight h hu
  have lj := D.core.eight k ku
  have ih := NearFlow.gap_card G U h
  have ik := NearFlow.gap_card G U k
  have brk := NearFlow.bare_gap G U k
  have kdrop := drop_one G U k b
  have hdrop : (N G h ∩ U).card ≤ (N G h ∩ U.erase b).card + bareCore G U k := by
    rcases hit with ha|hk
    · have miss : ¬ G.Adj h b := fun hm => ha.2.2.2.2 h ah hm.symm
      exact (no_drop G U h b miss).trans (Nat.le_add_right _ _)
    rw [hk.2.1]
    exact drop_one G U h b
  obtain ⟨size,xy⟩ := crossing G D hz hd ht e p aa lab kt kh (erase_subset b U)
    (mem_erase.mpr ⟨hb,hu⟩) (mem_erase.mpr ⟨kb.ne,ku⟩) (mem_erase.mpr ⟨ab,au⟩)
    clean (by omega) barebudget
  exact ⟨k,kt,kh,bh,by omega,by omega,by omega,by omega,b,bu,hit,xy⟩

end E151Next.Frontier14.Slope.Bend
#print axioms E151Next.Frontier14.Slope.Bend.double
