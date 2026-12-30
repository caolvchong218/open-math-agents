import High13WideLower21

namespace E151Next.NearFlow.Cost21
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Wide21
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U W : Finset (Fin n)}
    {z h k a b : Fin n}


/-- One excess path does not ruin the column estimate. A row seeing
both labels and a single exterior witness can still be used once. -/
theorem hot (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 11)
    (ht : (N G z ∩ U).card = 2) (sz : (active G U z).card = 2)
    (p : cross G U z = 0) (e : spill G U z = 1) (r : rough G U z = 0)
    (aa : a ∈ active G U z) (beta : bareCore G U a = 1) : hot22 G U z a := by
  obtain ⟨b,bb⟩ := card_pos.mp (show 0 < ((active G U z).erase a).card by
    rw [card_erase_of_mem aa,sz]; decide)
  obtain ⟨ba,ba'⟩ := mem_erase.mp bb
  have ab := ba.symm
  have out (v : Fin n) (hv : v ∈ N G z ∩ U) : Bare G z v := by
    by_contra no
    have pos : 0 < cross G U z := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,no⟩⟩
    omega
  obtain ⟨am,h,hh,hl,lab⟩ := active_in G aa
  obtain ⟨bm,j,hj,_,bx⟩ := active_in G ba'
  have pos : 0 < ((N G z ∩ U).erase h).card := by rw [card_erase_of_mem hh]; omega
  obtain ⟨k,ke⟩ := card_pos.mp pos
  obtain ⟨kh,kt⟩ := mem_erase.mp ke
  have pair : N G z ∩ U = {h,k} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset hh (singleton_subset_iff.mpr kt)) ?_
    simp [kh.symm,ht]
  let W := kept G U z
  have wu : W ⊆ U := filter_subset _ _
  have pairW : N G z ∩ W = N G z ∩ U := by
    refine Finset.Subset.antisymm (inter_subset_inter (Subset.refl _) wu) ?_
    intro x hx
    have no : (N G z \ U).filter (G.Adj x) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨yr,xy⟩ := mem_filter.mp hy
      exact (out x hx).2 y ((memN G).mp (mem_sdiff.mp yr).1) xy
    exact mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_filter.mpr ⟨(mem_inter.mp hx).2,
      by unfold countExt; rw [no,card_empty]; decide⟩⟩
  have extEq : N G z \ W = N G z \ U := by
    ext x
    have same : x ∈ N G z ∩ W ↔ x ∈ N G z ∩ U := by rw [pairW]
    simp only [mem_inter,mem_sdiff] at same ⊢
    tauto
  have keep (x : Fin n) (m : x ∈ U \ N G z) (i : Fin n)
      (eq : (N G z).filter (G.Adj x) = {i}) : x ∈ slot G W z i := by
    have lim := card_le_card (filter_subset_filter (G.Adj x)
      (show N G z \ U ⊆ N G z from sdiff_subset))
    rw [eq,card_singleton] at lim
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp m).1,lim⟩,
      (mem_sdiff.mp m).2⟩,eq⟩
  have aslot := keep a am h lab
  have bslot := keep b bm j bx
  have clean (x : Fin n) (hx : x ∈ W) (v : Fin n) (hv : v ∈ N G z ∩ W) : ¬ Bare G x v := by
    intro bare
    have hv' : v ∈ N G z ∩ U := pairW ▸ hv
    have pos : 0 < bareCore G U v := card_pos.mpr ⟨x,mem_filter.mpr
      ⟨mem_inter.mpr ⟨(memN G).mpr bare.1.symm,wu hx⟩,bare_reverse G bare⟩⟩
    have le : bareCore G U v ≤ rough G U z :=
      single_le_sum (f := bareCore G U) (fun _ _ => Nat.zero_le _) hv'
    omega
  have zw : z ∉ W := fun m => hz (wu m)
  have bf := slot_free_local G zw (Subset.refl W) clean (show j ∈ N G z ∩ W by rwa [pairW]) bslot
  have af := slot_free_local G zw (Subset.refl W) clean (show h ∈ N G z ∩ W by rwa [pairW]) aslot
  have cov : ∀ x ∈ W, x ∈ freeSet G z → x = a ∨ x = b := by
    have hc : c G z a = 1 := by unfold c; rw [lab,card_singleton]
    have top := free_sperner G (d := 11) D.fail hd af
    rw [hc] at top
    have eq : ({a,b} : Finset (Fin n)) = freeSet G z := by
      refine eq_of_subset_of_card_le (insert_subset af (singleton_subset_iff.mpr bf)) ?_
      simpa [ab] using top
    intro x _ m
    simpa [← eq] using m
  have T : Setup G W z h k a b :=
    ⟨D.fail,zw,clean,hd,pairW.trans pair,kh.symm,fun v hv => out v (pairW ▸ hv),
     aslot,cov,by
       intro x hx _ _ _
       rw [extEq]
       exact (mem_filter.mp (mem_sdiff.mp hx).1).2⟩
  let F := winners G W a b h k
  have cnt : 16 ≤ 11 + F.card + spill G U z := lower G D T rfl pairW extEq ab bslot
  have bnot : b ∉ F := by
    intro m
    rcases mem_union.mp (mem_filter.mp m).1 with l|l <;>
      exact (mem_sdiff.mp l).2 (by simp)
  let X := Press22.spokes G U a h
  let B := (N G a ∩ U).filter (Bare G a)
  have inc : insert b F ⊆ X ∪ B := by
    intro x hx
    have good (xu : x ∈ U) (pr : prize G a h x) : x ∈ X ∪ B := by
      rcases pr with bare|win
      · exact mem_union_right _ (mem_filter.mpr
          ⟨mem_inter.mpr ⟨(memN G).mpr bare.1,xu⟩,bare⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨xu,win⟩)
    rcases mem_insert.mp hx with xb|xf
    · subst x
      apply good (mem_sdiff.mp bm).1
      by_cases br : Bare G a b
      · exact .inl br
      obtain ⟨q,hq,sub,aq,bq⟩ := free_clique G (d := 11) D.fail hd T.afree bf ab
      obtain ⟨u,uq,ua,ub⟩ := extra_vertex G hq aq bq ab br
      have un := (mem_insert.mp ((mem_insert.mp (sub uq)).resolve_left ua)).resolve_left ub
      have uh := slot_own G aslot un (hq.1.1 aq uq ua.symm)
      subst u
      refine .inr ⟨hq.1.1 uq bq ub,hq.1.1 aq bq ab,?_⟩
      intro v va vh vb
      obtain ⟨r,rq,miss⟩ := escapes_neighbor G v q hq
      rcases mem_insert.mp (sub rq) with rfl|rt
      · exact miss va
      rcases mem_insert.mp rt with rfl|rn
      · exact miss vb
      have ra : r ≠ a := fun e => miss (e.symm ▸ va)
      exact miss ((slot_own G aslot rn (hq.1.1 aq rq ra.symm)).symm ▸ vh)
    obtain ⟨xm,pr⟩ := mem_filter.mp xf
    apply good _ pr
    rcases mem_union.mp xm with l|l <;> exact wu (mem_inter.mp (mem_sdiff.mp l).1).2
  have lim := (card_le_card inc).trans (card_union_le _ _)
  rw [card_insert_of_notMem bnot] at lim
  change F.card + 1 ≤ (Press22.spokes G U a h).card + bareCore G U a at lim
  exact ⟨h,hl,lab,by omega⟩

end E151Next.NearFlow.Cost21
#print axioms E151Next.NearFlow.Cost21.hot
