import High13Double22
import High13Hubs22

namespace E151Next.NearFlow.Twin22
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Flexible
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U W : Finset (Fin n)}
    {z h k a b : Fin n}

noncomputable def kept (U : Finset (Fin n)) (z : Fin n) :=
  U.filter fun y => (∀ v ∈ N G z ∩ U, ¬ Bare G y v) ∧ (y ∉ N G z → c G z y ≤ 2)

private lemma keep_link (D : Data G U) (ht : h ∈ N G z ∩ U)
    (pair : N G z ∩ U = {h,k}) :
    8 ≤ (N G h ∩ kept G U z).card + spill G U z +
      bareCore G U k := by
  let L := U.filter (fun y => ∀ v ∈ N G z ∩ U, ¬ Bare G y v)
  have inc : links G U h ⊆ (N G h ∩ L) ∪ ((N G k ∩ U).filter (Bare G k)) := by
    intro y hy
    have yu := links_core G U h hy
    by_cases br : Bare G y k
    · exact mem_union_right _ (mem_filter.mpr
        ⟨mem_inter.mpr ⟨(memN G).mpr br.1.symm,yu⟩,bare_reverse G br⟩)
    refine mem_union_left _ (mem_inter.mpr ⟨links_sub G U h hy,mem_filter.mpr ⟨yu,?_⟩⟩)
    intro v hv
    rw [pair,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · obtain ⟨x,hx,yx⟩ := (mem_filter.mp hy).2
      exact fun e => e.2 x yx (mem_filter.mp hx).2
    exact br
  have pre := (D.core.eight h (mem_inter.mp ht).2).trans
    ((card_le_card inc).trans (card_union_le _ _))

  let J := (N G h ∩ L) \ (N G h ∩ kept G U z)
  have high (x : Fin n) (hx : x ∈ J) : x ∈ U \ N G z ∧ 1 ≤ c G x z - 2 := by
    obtain ⟨xL,xo⟩ := mem_sdiff.mp hx
    obtain ⟨xh,xl⟩ := mem_inter.mp xL
    obtain ⟨xu,good⟩ := mem_filter.mp xl
    have bad : ¬ (x ∉ N G z → c G z x ≤ 2) :=
      fun e => xo (mem_inter.mpr ⟨xh,mem_filter.mpr ⟨xu,good,e⟩⟩)
    push Not at bad
    rw [cc G x z]
    exact ⟨mem_sdiff.mpr ⟨xu,bad.1⟩,by omega⟩
  have lim := sum_le_sum (s := J) (f := fun _ => (1 : ℕ)) (fun x hx => (high x hx).2)
  rw [sum_const,smul_eq_mul,mul_one] at lim
  have cap : J.card ≤ spill G U z := lim.trans (sum_le_sum_of_subset fun x hx => (high x hx).1)
  have cov : N G h ∩ L ⊆ J ∪ (N G h ∩ kept G U z) := by
    intro x hx
    by_cases ex : x ∈ N G h ∩ kept G U z
    · exact mem_union_right _ ex
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,ex⟩)
  have le := (card_le_card cov).trans (card_union_le _ _)
  unfold bareCore
  omega

private lemma row_count (T : Setup G W z h k a b) (bj : b ∈ slot G W z h) (ab : a ≠ b) :
    (N G h ∩ W).card + (N G k ∩ W).card ≤ 11 + (Setup.debits G W a b h k).card := by
  have bare (v : Fin n) (hv : v ∈ N G z ∩ W) :
      (N G v ∩ W).card ≤ (rows G W a b v).card +
        (({a,b} : Finset (Fin n)).filter (G.Adj v)).card := by
    have inc : N G v ∩ W ⊆ rows G W a b v ∪ (({a,b} : Finset (Fin n)).filter (G.Adj v)) := by
      intro x hx
      by_cases ex : x ∈ ({a,b} : Finset (Fin n))
      · exact mem_union_right _ (mem_filter.mpr ⟨ex,(memN G).mp (mem_inter.mp hx).1⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx,ex⟩)
    exact (card_le_card inc).trans (card_union_le _ _)
  have ha := (slot_adj G T.ax).symm
  have ka : ¬ G.Adj k a := fun e => T.hk (slot_own G T.ax (mem_inter.mp T.kmem).1 e.symm).symm
  have atmost : ¬ G.Adj h b ∨ ¬ G.Adj k b := by
    by_contra! e
    exact T.hk ((slot_own G bj (mem_inter.mp T.hmem).1 e.1.symm).trans
      (slot_own G bj (mem_inter.mp T.kmem).1 e.2.symm).symm)
  have first := bare h T.hmem
  have second := bare k T.kmem
  have tot := T.double_tally bj ab
  have sum : (({a,b} : Finset (Fin n)).filter (G.Adj h)).card +
      (({a,b} : Finset (Fin n)).filter (G.Adj k)).card ≤ 2 := by
    rw [card_filter,card_filter, sum_pair ab, sum_pair ab]
    split_ifs <;> first | omega | tauto
  omega

theorem paired (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 11)
    (ht : (N G z ∩ U).card = 2) (p : cross G U z = 0)
    (aa : a ∈ active G U z) (ba' : b ∈ active G U z) (ab : a ≠ b) :
    (1 ≤ bareCore G U a ∧ 1 ≤ bareCore G U b) ∨
    5 ≤ bareCore G U a + bareCore G U b + rough G U z + 2 * spill G U z := by
  have out (v : Fin n) (hv : v ∈ N G z ∩ U) : Bare G z v := by
    by_contra no
    have pos : 0 < cross G U z := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,no⟩⟩
    omega
  obtain ⟨am,h,hh,_,ax⟩ := active_in G aa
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
    refine mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_filter.mpr ⟨(mem_inter.mp hx).2,?_,
      fun f => (f (mem_inter.mp hx).1).elim⟩⟩
    intro v hv br
    exact (out x hx).2 v ((memN G).mp (mem_inter.mp hv).1) br.1
  have aslot : a ∈ slot G W z h := mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp am).1,active_clean G aa,
      fun _ => by unfold c; rw [ax,card_singleton]; decide⟩,(mem_sdiff.mp am).2⟩,ax⟩
  have bslot : b ∈ slot G W z j := mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp bm).1,active_clean G ba',
      fun _ => by unfold c; rw [bx,card_singleton]; decide⟩,(mem_sdiff.mp bm).2⟩,bx⟩
  have clean (x : Fin n) (hx : x ∈ W) (v : Fin n) (hv : v ∈ N G z ∩ W) : ¬ Bare G x v :=
    (mem_filter.mp hx).2.1 v (pairW ▸ hv)
  have zw : z ∉ W := fun m => hz (wu m)
  have bf := slot_free_local G zw (Subset.refl W) clean (show j ∈ N G z ∩ W by rwa [pairW]) bslot
  have af := slot_free_local G zw (Subset.refl W) clean (show h ∈ N G z ∩ W by rwa [pairW]) aslot
  by_cases same : h = j
  · subst j
    right
    have cov : ∀ x ∈ W, x ∈ freeSet G z → x = a ∨ x = b := by
      have hc : c G z a = 1 := by unfold c; rw [ax,card_singleton]
      have top := free_sperner G (d := 11) D.fail hd af
      rw [hc] at top
      have eq : ({a,b} : Finset (Fin n)) = freeSet G z := by
        refine eq_of_subset_of_card_le (insert_subset af (singleton_subset_iff.mpr bf)) ?_
        simpa [ab] using top
      intro x _ m
      simpa [← eq] using m
    have T : Setup G W z h k a b :=
      ⟨D.fail,zw,clean,hd,pairW.trans pair,kh.symm,fun v hv => out v (pairW ▸ hv),
        aslot,cov,fun x hx => (mem_filter.mp (mem_sdiff.mp hx).1).2.2 (mem_sdiff.mp hx).2⟩
    have first : 8 ≤ (N G h ∩ W).card + spill G U z + bareCore G U k := keep_link G D hh pair
    have other : 8 ≤ (N G k ∩ W).card + spill G U z + bareCore G U h :=
      keep_link G D kt (by rw [pair,pair_comm])
    have count := row_count G T bslot ab
    have inc : Setup.debits G W a b h k ⊆
        ((N G a ∩ U).filter (Bare G a)) ∪ ((N G b ∩ U).filter (Bare G b)) := by
      intro x hx
      obtain ⟨r,pr⟩ := mem_filter.mp hx
      have xu : x ∈ U := by
        rcases mem_union.mp r with t|t <;> exact wu (mem_inter.mp (mem_sdiff.mp t).1).2
      rcases pr with br|br
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr br.1,xu⟩,br⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr br.1,xu⟩,br⟩)
    have pay : (Setup.debits G W a b h k).card ≤ bareCore G U a + bareCore G U b :=
      (card_le_card inc).trans (card_union_le _ _)
    have rs : rough G U z = bareCore G U h + bareCore G U k := by
      simp [rough,pair,kh.symm]
    omega
  left
  have bare : Bare G a b := by
    by_contra nope
    obtain ⟨q,hq,sub,aq,bq⟩ := free_clique G (d := 11) D.fail hd af bf ab
    obtain ⟨u,uq,ua,ub⟩ := extra_vertex G hq aq bq ab nope
    have un := (mem_insert.mp ((mem_insert.mp (sub uq)).resolve_left ua)).resolve_left ub
    exact same ((slot_own G aslot un (hq.1.1 aq uq ua.symm)).symm.trans
      (slot_own G bslot un (hq.1.1 bq uq ub.symm)))
  exact ⟨card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr bare.1,
    (mem_sdiff.mp bm).1⟩,bare⟩⟩,card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_inter.mpr
    ⟨(memN G).mpr bare.1.symm,(mem_sdiff.mp am).1⟩,bare_reverse G bare⟩⟩⟩

end E151Next.NearFlow.Twin22
#print axioms E151Next.NearFlow.Twin22.paired
