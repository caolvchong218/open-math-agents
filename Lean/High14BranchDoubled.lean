import High14LowerTagged
import High14BranchHardPair
namespace E151Next.Frontier14.Slope.Doubled
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow (bareCore cross spill rough hot22)
open E151Next.NearFlow.Press22 (spokes)
open E151Next.Outside E151Next.Outside.Flexible14 E151Next.Outside.Labels
open E151Next.Outside.Counting Clean
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}
    {z a b h k w v x y t : Fin n}


variable {W : Finset (Fin n)}
private lemma mono_edge (cap : ∀ u ∈ U, bareCore G U u ≤ 1)
    {i j l : Fin n} (iu : i ∈ U) (ju : j ∈ U) (lu : l ∈ U)
    (ij : Bare G i j) (il : Bare G i l) : j = l := by
  exact card_le_one.mp (cap i iu) j
    (mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr ij.1,ju⟩,ij⟩) l
    (mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr il.1,lu⟩,il⟩)

private lemma solo (T : Setup G W z h k a b)
    (hw : w ∈ N G z \ W) (hv : v ∈ N G z \ W)
    (xw : x ∈ pile G W a b h k w) (xv : x ∈ pile G W a b h k v) : w = v := by
  by_contra ne
  exact (mem_sdiff.mp hv).2 ((T.combined hw xw).2.2 v
    (mem_erase.mpr ⟨Ne.symm ne,(mem_sdiff.mp hv).1⟩) (T.combined hv xv).2.1.1)

private lemma gain (T : Setup G W z h k a b) (sub : W ⊆ U) (bu : b ∈ U)
    (edge : Bare G a b) (cap : ∀ u ∈ U, bareCore G U u ≤ 1) (hw : w ∈ N G z \ W) (sz : (pile G W a b h k w).card = 2) :
    ∃ x ∈ col G W a b h w, G.Adj a x ∧ ∀ y, G.Adj y a → G.Adj y h → ¬ G.Adj y x := by
  have sp : (pile G W a b h k w).card = (col G W a b h w).card + (col G W a b k w).card :=
    card_union_of_disjoint (T.disjoint_cols hw)
  have c := T.column hw
  obtain ⟨x,m⟩ := card_pos.mp (show 0 < ((winners G W a b h k).filter (G.Adj w)).card by omega)
  obtain ⟨xm,wx⟩ := mem_filter.mp m
  obtain ⟨r,pr⟩ := mem_filter.mp xm
  have xu : x ∈ W := by
    rcases mem_union.mp r with t|t <;> exact (mem_inter.mp (mem_sdiff.mp t).1).2
  have xb : x ≠ b := by
    intro eq
    have bn (t : Fin n) (m : x ∈ rows G W a b t) : False :=
      (mem_sdiff.mp m).2 (by simp [eq])
    exact (mem_union.mp r).elim (bn h) (bn k)
  have au := sub (mem_sdiff.mp (mem_filter.mp T.ax).1).1
  obtain ⟨hx,ax,alone⟩ := pr.resolve_left (fun br =>
    xb (mono_edge G cap au (sub xu) bu br edge))
  have first := (mem_union.mp r).resolve_right fun rk => T.k_misses hw (mem_filter.mpr ⟨rk,wx⟩) hx
  exact ⟨x,mem_filter.mpr ⟨first,wx⟩,ax,alone⟩


private lemma tagged (T : Setup G W z h k a b) (T' : Setup G W z k h b a)
    (sub : W ⊆ U) (edge : Bare G a b) (cap : ∀ u ∈ U, bareCore G U u ≤ 1)
    (hw : w ∈ N G z \ W) (sz : (pile G W a b h k w).card = 2)
    (px : x ∈ pile G W a b h k w) :
    ∃ t, tag G a b h k x t ∧ ∀ u ∈ (N G z).erase w, G.Adj x u → u = t := by
  have au := sub (mem_sdiff.mp (mem_filter.mp T.ax).1).1
  have bu := sub (mem_sdiff.mp (mem_filter.mp T'.ax).1).1
  obtain ⟨i,ih,ai,ph⟩ := gain G T sub bu edge cap hw sz
  have rev : (pile G W b a k h w).card = 2 := by
    unfold pile col rows
    rw [pair_comm b a,union_comm]
    exact sz
  obtain ⟨j,jk,bj,pk⟩ := gain G T' sub au (bare_reverse G edge) cap hw rev
  unfold col rows at jk
  rw [pair_comm b a] at jk
  have ne : i ≠ j := fun e => Finset.disjoint_left.mp (T.disjoint_cols hw) ih (e.symm ▸ jk)
  have pair : ({i,j} : Finset (Fin n)) = pile G W a b h k w :=
    eq_of_subset_of_card_le (insert_subset (mem_union_left _ ih)
      (singleton_subset_iff.mpr (mem_union_right _ jk))) (by rw [sz,card_pair ne])
  rw [← pair,mem_insert,mem_singleton] at px
  rcases px with rfl|rfl
  · exact ⟨h,⟨Or.inl rfl,(memN G).mp (mem_inter.mp (mem_sdiff.mp (mem_filter.mp ih).1).1).1,
      fun _ => ⟨ai,ph⟩,fun e => (T.hk e).elim⟩,(T.col_fact T.hmem hw ih).2.2⟩
  exact ⟨k,⟨Or.inr rfl,(memN G).mp (mem_inter.mp (mem_sdiff.mp (mem_filter.mp jk).1).1).1,
    fun e => (T.hk e.symm).elim,fun _ => ⟨bj,pk⟩⟩,(T.col_fact T.kmem hw jk).2.2⟩

noncomputable def doubles (W : Finset (Fin n)) (z h k a b : Fin n) :=
  (N G z \ W).filter fun w => (pile G W a b h k w).card = 2

private lemma occupancy (T : Setup G W z h k a b) :
    (rows G W a b h).card + (rows G W a b k).card ≤
      10 + (doubles G W z h k a b).card := by
  let L := N G z \ W
  have size : L.card = 10 := by
    unfold L
    rw [card_sdiff,T.hd,inter_comm W,T.pair]
    simp [T.hk]
  have colCost (w : Fin n) (hw : w ∈ L) :
      (col G W a b h w).card + (col G W a b k w).card ≤
      1 + if (pile G W a b h k w).card = 2 then 1 else 0 := by
    have d : Disjoint (pile G W a b h k w) ((N G z).erase w) :=
      Finset.disjoint_left.mpr fun _ p r =>
        (mem_sdiff.mp (T.combined hw p).1).2 (mem_of_mem_erase r)
    have lim : (pile G W a b h k w).card ≤ 2 := by
      by_contra! large
      have sz : 14 ≤ (pile G W a b h k w ∪ (N G z).erase w).card := by
        rw [card_union_of_disjoint d,card_erase_of_mem (mem_sdiff.mp hw).1,T.hd]; omega
      obtain ⟨q,hq,sq⟩ := large_set G (d := 13) T.bad _ sz
      exact JointColumns.block_safe G (T.block hw) q hq sq
    have eq : (pile G W a b h k w).card = (col G W a b h w).card + (col G W a b k w).card :=
      card_union_of_disjoint (T.disjoint_cols hw)
    split <;> omega
  have tot := sum_le_sum (s := L) colCost
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,← card_filter,size] at tot
  exact (Nat.add_le_add (T.row_bound T.hmem) (T.row_bound T.kmem)).trans tot

private lemma keep_link
    (pair : N G z ∩ U = {h,k}) :
    (links G U h).card ≤ (N G h ∩ U.filter (fun y => ∀ v ∈ N G z ∩ U, ¬ Bare G y v)).card +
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
  exact (card_le_card inc).trans (card_union_le _ _)

private lemma matchCost (T : Setup G W z h k a b) (T' : Setup G W z k h b a)
    (sub : W ⊆ U) (edge : Bare G a b) (cap : ∀ u ∈ U, bareCore G U u ≤ 1)
    (wd : w ∈ doubles G W z h k a b) :
    (doubles G W z h k a b).card ≤
      ((pile G W a b h k w).filter (fun x => 1 ≤ bareCore G U x)).card + 1 := by
  let C := doubles G W z h k a b
  let P := pile G W a b h k
  let Y := (P w).filter (fun x => 1 ≤ bareCore G U x)
  obtain ⟨hw,sw⟩ := mem_filter.mp wd
  have crossEdge (v : Fin n) (vv : v ∈ C.erase w) :
      ∃ x ∈ P w, ∃ y ∈ P v, Bare G x y := by
    obtain ⟨vw,vd⟩ := mem_erase.mp vv
    obtain ⟨hv,sv⟩ := mem_filter.mp vd
    apply collide T hw hv sw sv vw.symm
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨t,tagX,only⟩ := tagged G T T' sub edge cap hw sw hx
      exact ⟨t,tagX,fun u hu => only u (mem_of_mem_erase hu)⟩
    obtain ⟨t,tagX,only⟩ := tagged G T T' sub edge cap hv sv hx
    exact ⟨t,tagX,fun u hu => only u (mem_erase.mpr
      ⟨(mem_erase.mp hu).1,mem_of_mem_erase (mem_of_mem_erase hu)⟩)⟩
  have memU {i x : Fin n} (hi : i ∈ C) (hx : x ∈ P i) : x ∈ U :=
    sub (mem_sdiff.mp (T.combined (mem_filter.mp hi).1 hx).1).1
  have select (v : Fin n) (vv : v ∈ C.erase w) : ∃ x ∈ Y, ∃ y ∈ P v, Bare G x y := by
    obtain ⟨x,xw,y,yv,br⟩ := crossEdge v vv
    have pos : 1 ≤ bareCore G U x :=
      card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_inter.mpr
        ⟨(memN G).mpr br.1,memU (mem_of_mem_erase vv) yv⟩,br⟩⟩
    exact ⟨x,mem_filter.mpr ⟨xw,pos⟩,y,yv,br⟩
  let _ : Nonempty (Fin n) := ⟨z⟩
  choose! f hf rel using select
  have inj : Set.InjOn f (↑(C.erase w) : Set (Fin n)) := by
    intro i hi j hj eq
    obtain ⟨x,xi,ix⟩ := rel i hi
    obtain ⟨y,yj,jy⟩ := rel j hj
    rw [eq] at ix
    have iC := mem_of_mem_erase hi
    have jC := mem_of_mem_erase hj
    have xy := mono_edge G cap (memU wd (mem_filter.mp (hf j hj)).1)
      (memU iC xi) (memU jC yj) ix jy
    exact solo G T (mem_filter.mp iC).1 (mem_filter.mp jC).1 xi (xy.symm ▸ yj)
  have le : (C.erase w).card ≤ Y.card := card_le_card_of_injOn f (fun _ hi => hf _ hi) inj
  have sz := card_erase_add_one (show w ∈ C from wd)
  change C.card ≤ Y.card + 1
  omega

private lemma matched (T : Setup G W z h k a b) (T' : Setup G W z k h b a)
    (sub : W ⊆ U) (edge : Bare G a b) (cap : ∀ u ∈ U, bareCore G U u ≤ 1)
    (big : 3 ≤ (doubles G W z h k a b).card) :
    (doubles G W z h k a b).card ≤ 3 ∧
    3 ≤ ((spokes G U a h).filter (fun u => 1 ≤ bareCore G U u)).card := by
  let C := doubles G W z h k a b
  let Red := (spokes G U a h).filter (fun u => 1 ≤ bareCore G U u)
  have red (w : Fin n) (wd : w ∈ C) : C.card ≤ 3 ∧ ∃ x ∈ Red, x ∈ pile G W a b h k w := by
    have count := matchCost G T T' sub edge cap wd
    obtain ⟨hw,sw⟩ := mem_filter.mp wd
    have le := card_le_card (filter_subset (fun x => 1 ≤ bareCore G U x) (pile G W a b h k w))
    have eq := eq_of_subset_of_card_le
      (filter_subset (fun x => 1 ≤ bareCore G U x) (pile G W a b h k w)) (by omega)
    obtain ⟨x,cx,ax,pr⟩ := gain G T sub (sub (mem_sdiff.mp (mem_filter.mp T'.ax).1).1)
      edge cap hw sw
    obtain ⟨hx,xu⟩ := mem_inter.mp (mem_sdiff.mp (mem_filter.mp cx).1).1
    have xp : x ∈ pile G W a b h k w := mem_union_left _ cx
    have pos : 1 ≤ bareCore G U x :=
      (mem_filter.mp (show x ∈ (pile G W a b h k w).filter (fun x => 1 ≤ bareCore G U x)
        from eq.symm ▸ xp)).2
    exact ⟨by unfold C; omega,x,mem_filter.mpr
      ⟨mem_filter.mpr ⟨sub xu,(memN G).mp hx,ax,pr⟩,pos⟩,xp⟩
  obtain ⟨w,wd⟩ := card_pos.mp (show 0 < C.card from Nat.lt_of_lt_of_le (by decide : 0 < 3) big)
  refine ⟨(red w wd).1,big.trans ?_⟩
  let _ : Nonempty (Fin n) := ⟨z⟩
  choose! f hf rel using (fun w hw => (red w hw).2)
  apply card_le_card_of_injOn f (fun _ hi => hf _ hi)
  intro i hi j hj e
  exact solo G T (mem_filter.mp hi).1 (mem_filter.mp hj).1 (rel i hi) (e.symm ▸ rel j hj)

/-- With internal bare edges forming a matching, two active rows
force a bare endpoint at a label. In the equality case at least three
distinct private spokes of each row must themselves be bare endpoints. -/
theorem force (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 12)
    (ht : (N G z ∩ U).card = 2) (p : cross G U z = 0) (e : spill G U z = 0)
    (aa : a ∈ active G U z) (bb : b ∈ active G U z) (ab : a ≠ b)
    (ax : (N G z).filter (G.Adj a) = {h}) (bx : (N G z).filter (G.Adj b) = {k})
    (cap : ∀ u ∈ U, bareCore G U u ≤ 1) :
    1 ≤ bareCore G U h + bareCore G U k ∧
      (bareCore G U h + bareCore G U k = 1 →
        3 ≤ ((spokes G U a h).filter (fun u => 1 ≤ bareCore G U u)).card) := by
  have ca := cap a (active_sub G aa)
  have cb := cap b (active_sub G bb)
  have edge : Bare G a b := (HardPair.block G D hz hd ht p aa bb ab).resolve_right (by omega)
  have hk : h ≠ k := by
    rintro rfl
    have := Pair.same_bound G D hz hd ht p aa bb ab ax bx
    omega
  obtain ⟨am,i,hh,_,la⟩ := active_in G aa
  obtain ⟨bm,j,kk,_,lb⟩ := active_in G bb
  have eh := singleton_injective (la.symm.trans ax)
  have ek := singleton_injective (lb.symm.trans bx)
  subst i
  subst j
  have out (v : Fin n) (hv : v ∈ N G z ∩ U) : Bare G z v := by
    by_contra no
    have pos : 0 < cross G U z := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,no⟩⟩
    omega
  have small (x : Fin n) (hx : x ∈ U \ N G z) : c G z x ≤ 2 := by
    have le : c G x z - 2 ≤ spill G U z := single_le_sum (f := fun u => c G u z - 2)
      (fun _ _ => Nat.zero_le _) hx
    rw [cc G x z] at le
    omega
  have pair : N G z ∩ U = {h,k} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset hh (singleton_subset_iff.mpr kk)) ?_
    simp [hk,ht]
  let W := U.filter (fun y => ∀ v ∈ N G z ∩ U, ¬ Bare G y v)
  have wu : W ⊆ U := filter_subset _ _
  have pairW : N G z ∩ W = N G z ∩ U := by
    refine Finset.Subset.antisymm (inter_subset_inter (Subset.refl _) wu) ?_
    intro x hx
    refine mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_filter.mpr ⟨(mem_inter.mp hx).2,?_⟩⟩
    intro v hv br
    exact (out x hx).2 v ((memN G).mp (mem_inter.mp hv).1) br.1
  have aslot : a ∈ slot G W z h := mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp am).1,active_clean G aa⟩,(mem_sdiff.mp am).2⟩,ax⟩
  have clean (x : Fin n) (hx : x ∈ W) (v : Fin n) (hv : v ∈ N G z ∩ W) : ¬ Bare G x v :=
    (mem_filter.mp hx).2 v (pairW ▸ hv)
  have zw : z ∉ W := fun m => hz (wu m)
  have af := slot_free_local G zw (Subset.refl W) clean (show h ∈ N G z ∩ W by rwa [pairW]) aslot

  have bslot : b ∈ slot G W z k := mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp bm).1,active_clean G bb⟩,(mem_sdiff.mp bm).2⟩,bx⟩
  have bf := slot_free_local G zw (Subset.refl W) clean (show k ∈ N G z ∩ W by rwa [pairW]) bslot
  have cov : ∀ x ∈ W, x ∈ freeSet G z → x = a ∨ x = b := by
    have hc : c G z a = 1 := by unfold c; rw [ax,card_singleton]
    have top := free_sperner G (d := 12) D.fail hd af
    rw [hc] at top
    have eq : ({a,b} : Finset (Fin n)) = freeSet G z := by
      refine eq_of_subset_of_card_le (insert_subset af (singleton_subset_iff.mpr bf)) ?_
      simpa [ab] using top
    intro x _ m
    simpa [← eq] using m
  have T : Setup G W z h k a b :=
    ⟨D.fail,zw,clean,hd,pairW.trans pair,hk,fun v hv => out v (pairW ▸ hv),
      aslot,cov,fun x hx => small x (mem_sdiff.mpr ⟨wu (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩)⟩
  have T' : Setup G W z k h b a :=
    ⟨D.fail,zw,clean,hd,by rw [pairW,pair,pair_comm],hk.symm,T.out,bslot,
      fun x hx xf => (cov x hx xf).symm,T.cap⟩
  have first : (links G U h).card ≤ (N G h ∩ W).card + bareCore G U k := keep_link G pair
  have other : (links G U k).card ≤ (N G k ∩ W).card + bareCore G U h :=
    keep_link G (by rw [pair,pair_comm])
  have missH : b ∉ N G h := fun t =>
    hk (slot_own G bslot (mem_inter.mp hh).1 ((memN G).mp t).symm)
  have missK : a ∉ N G k := fun t =>
    hk (slot_own G aslot (mem_inter.mp kk).1 ((memN G).mp t).symm).symm
  have row (v u r : Fin n) (m : r ∉ N G v) :
      (N G v ∩ W).card ≤ ((N G v ∩ W) \ {u,r}).card + 1 := by
    have inc : N G v ∩ W ⊆ insert u ((N G v ∩ W) \ {u,r}) := by
      intro q qm
      by_cases qu : q = u
      · exact mem_insert.mpr (.inl qu)
      have qr : q ≠ r := fun eq => m (eq ▸ (mem_inter.mp qm).1)
      exact mem_insert_of_mem (mem_sdiff.mpr ⟨qm,by simp [qu,qr]⟩)
    exact (card_le_card inc).trans (card_insert_le _ _)
  have r1 : (N G h ∩ W).card ≤ (rows G W a b h).card + 1 := row h a b missH
  have r2 : (N G k ∩ W).card ≤ (rows G W a b k).card + 1 := by
    unfold rows
    rw [pair_comm a b]
    exact row k b a missK
  have h8 := D.core.eight h (mem_inter.mp hh).2
  have k8 := D.core.eight k (mem_inter.mp kk).2
  have bill := occupancy G T
  by_cases smallR : bareCore G U h + bareCore G U k ≤ 1
  · have m := matched G T T' wu edge cap (by omega)
    exact ⟨by omega,fun _ => m.2⟩
  omega

end E151Next.Frontier14.Slope.Doubled
#print axioms E151Next.Frontier14.Slope.Doubled.force
