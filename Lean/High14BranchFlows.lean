import High14BranchDoubled
import High14BranchHardPair
namespace E151Next.Frontier14.Slope.Flows
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow (bareCore cross spill rough hot22)
open E151Next.NearFlow.Press22 (spokes)
open E151Next.Outside E151Next.Outside.Flexible14 E151Next.Outside.Labels
open E151Next.Outside.Counting Clean
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}
    {z a b h k w v x y t : Fin n}


variable {W : Finset (Fin n)}
private lemma mono_edge {i j l : Fin n} (cap : bareCore G U i ≤ 1) (_iu : i ∈ U) (ju : j ∈ U) (lu : l ∈ U)
    (ij : Bare G i j) (il : Bare G i l) : j = l := by
  exact card_le_one.mp cap j
    (mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr ij.1,ju⟩,ij⟩) l
    (mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr il.1,lu⟩,il⟩)

private lemma solo (T : Setup G W z h k a b)
    (hw : w ∈ N G z \ W) (hv : v ∈ N G z \ W)
    (xw : x ∈ pile G W a b h k w) (xv : x ∈ pile G W a b h k v) : w = v := by
  by_contra ne
  exact (mem_sdiff.mp hv).2 ((T.combined hw xw).2.2 v
    (mem_erase.mpr ⟨Ne.symm ne,(mem_sdiff.mp hv).1⟩) (T.combined hv xv).2.1.1)

private lemma gain (T : Setup G W z h k a b) (sub : W ⊆ U) (bu : b ∈ U)
    (edge : Bare G a b) (ca : bareCore G U a ≤ 1) (hw : w ∈ N G z \ W) (sz : (pile G W a b h k w).card = 2) :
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
    xb (mono_edge G ca au (sub xu) bu br edge))
  have first := (mem_union.mp r).resolve_right fun rk => T.k_misses hw (mem_filter.mpr ⟨rk,wx⟩) hx
  exact ⟨x,mem_filter.mpr ⟨first,wx⟩,ax,alone⟩


private lemma tagged (T : Setup G W z h k a b) (T' : Setup G W z k h b a)
    (sub : W ⊆ U) (edge : Bare G a b) (ca : bareCore G U a ≤ 1) (cb : bareCore G U b ≤ 1)
    (hw : w ∈ N G z \ W) (sz : (pile G W a b h k w).card = 2)
    (px : x ∈ pile G W a b h k w) :
    ∃ t, tag G a b h k x t ∧ ∀ u ∈ (N G z).erase w, G.Adj x u → u = t := by
  have au := sub (mem_sdiff.mp (mem_filter.mp T.ax).1).1
  have bu := sub (mem_sdiff.mp (mem_filter.mp T'.ax).1).1
  obtain ⟨i,ih,ai,ph⟩ := gain G T sub bu edge ca hw sz
  have rev : (pile G W b a k h w).card = 2 := by
    unfold pile col rows
    rw [pair_comm b a,union_comm]
    exact sz
  obtain ⟨j,jk,bj,pk⟩ := gain G T' sub au (bare_reverse G edge) cb hw rev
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


private lemma crossPair (T : Setup G W z h k a b) (T' : Setup G W z k h b a)
    (sub : W ⊆ U) (edge : Bare G a b) (ca : bareCore G U a ≤ 1) (cb : bareCore G U b ≤ 1)
    (wd : w ∈ doubles G W z h k a b) (vd : v ∈ doubles G W z h k a b) (wv : w ≠ v) :
    ∃ x ∈ spokes G U a h, ∃ y ∈ U, Bare G x y ∧
      ((x ∈ pile G W a b h k w ∧ y ∈ pile G W a b h k v) ∨
       (x ∈ pile G W a b h k v ∧ y ∈ pile G W a b h k w)) := by
  obtain ⟨hw,sw⟩ := mem_filter.mp wd
  obtain ⟨hv,sv⟩ := mem_filter.mp vd
  have cr : ∃ x ∈ pile G W a b h k w, ∃ y ∈ pile G W a b h k v, Bare G x y := by
    apply collide T hw hv sw sv wv
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨t,tagX,only⟩ := tagged G T T' sub edge ca cb hw sw hx
      exact ⟨t,tagX,fun u hu => only u (mem_of_mem_erase hu)⟩
    obtain ⟨t,tagX,only⟩ := tagged G T T' sub edge ca cb hv sv hx
    exact ⟨t,tagX,fun u hu => only u (mem_erase.mpr
      ⟨(mem_erase.mp hu).1,mem_of_mem_erase (mem_of_mem_erase hu)⟩)⟩
  obtain ⟨x,xw,y,yv,xy⟩ := cr
  have xu := sub (mem_sdiff.mp (T.combined hw xw).1).1
  have yu := sub (mem_sdiff.mp (T.combined hv yv).1).1
  obtain ⟨i,xi,_⟩ := tagged G T T' sub edge ca cb hw sw xw
  obtain ⟨j,yj,_⟩ := tagged G T T' sub edge ca cb hv sv yv
  rcases xi.1 with hi|ki
  · subst i
    exact ⟨x,mem_filter.mpr ⟨xu,xi.2.1,xi.2.2.1 rfl⟩,y,yu,xy,Or.inl ⟨xw,yv⟩⟩
  rcases yj.1 with hj|kj
  · subst j
    exact ⟨y,mem_filter.mpr ⟨yu,yj.2.1,yj.2.2.1 rfl⟩,x,xu,bare_reverse G xy,Or.inr ⟨yv,xw⟩⟩
  subst i
  subst j
  exact False.elim (xy.2 k xi.2.1.symm yj.2.1.symm)

theorem crossCost (T : Setup G W z h k a b) (T' : Setup G W z k h b a)
    (sub : W ⊆ U) (edge : Bare G a b) (ca : bareCore G U a ≤ 1) (cb : bareCore G U b ≤ 1) :
    (doubles G W z h k a b).card * ((doubles G W z h k a b).card-1) ≤
      2 * ∑ x ∈ spokes G U a h, bareCore G U x := by
  let C := doubles G W z h k a b
  let P := pile G W a b h k
  let S := C.sigma fun i => C.erase i
  let R := (spokes G U a h).sigma fun x => (N G x ∩ U).filter (Bare G x)
  let B := (univ : Finset Bool) ×ˢ R
  have get (q : (i : Fin n) × Fin n) (hq : q ∈ S) : ∃ e ∈ B,
      (if e.1 then (e.2.1 ∈ P q.1 ∧ e.2.2 ∈ P q.2) else
        (e.2.1 ∈ P q.2 ∧ e.2.2 ∈ P q.1)) := by
    obtain ⟨i,j⟩ := q
    obtain ⟨im,jm⟩ := mem_sigma.mp hq
    obtain ⟨ji,jm⟩ := mem_erase.mp jm
    obtain ⟨x,xs,y,yu,br,m⟩ := crossPair G T T' sub edge ca cb im jm ji.symm
    have r : (⟨x,y⟩ : (x : Fin n) × Fin n) ∈ R :=
      mem_sigma.mpr ⟨xs,mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr br.1,yu⟩,br⟩⟩
    rcases m with m|m
    · exact ⟨(true,⟨x,y⟩),mem_product.mpr ⟨mem_univ _,r⟩,by simpa [P] using m⟩
    exact ⟨(false,⟨x,y⟩),mem_product.mpr ⟨mem_univ _,r⟩,by simpa [P] using m⟩
  let _ : Nonempty (Fin n) := ⟨z⟩
  choose! f hf rel using get
  have inj : Set.InjOn f (↑S : Set ((i : Fin n) × Fin n)) := by
    rintro ⟨i,j⟩ ij ⟨r,s⟩ rs eq
    have p := rel _ ij
    have q := rel _ rs
    rw [eq] at p
    obtain ⟨iC,jm⟩ := mem_sigma.mp ij
    obtain ⟨rC,sm⟩ := mem_sigma.mp rs
    have jC := mem_of_mem_erase jm
    have sC := mem_of_mem_erase sm
    have ident {i j x : Fin n} (ii : i ∈ C) (jj : j ∈ C) (xi : x ∈ P i) (xj : x ∈ P j) :
        i = j := solo G T (mem_filter.mp ii).1 (mem_filter.mp jj).1 xi xj
    split_ifs at p q
    · have ir := ident iC rC p.1 q.1
      have js := ident jC sC p.2 q.2
      simp; exact ⟨ir,js⟩
    · have ir := ident iC rC p.2 q.2
      have js := ident jC sC p.1 q.1
      simp; exact ⟨ir,js⟩
  have bound : S.card ≤ B.card := card_le_card_of_injOn f (fun _ h => hf _ h) inj
  have sc : S.card = C.card * (C.card-1) := by
    unfold S
    rw [card_sigma,sum_congr rfl (fun _ hi => card_erase_of_mem hi),sum_const,smul_eq_mul]
  have bc : B.card = 2 * ∑ x ∈ spokes G U a h, bareCore G U x := by
    unfold B R
    rw [card_product,card_univ,Fintype.card_bool,card_sigma]
    rfl
  rw [sc,bc] at bound
  exact bound

theorem pressure (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 12)
    (ht : (N G z ∩ U).card = 2) (p : cross G U z = 0) (e : spill G U z = 0)
    (aa : a ∈ active G U z) (bb : b ∈ active G U z) (ab : a ≠ b)
    (ax : (N G z).filter (G.Adj a) = {h}) (bx : (N G z).filter (G.Adj b) = {k})
    (ca : bareCore G U a ≤ 1) (cb : bareCore G U b ≤ 1) :
    (bareCore G U h + bareCore G U k = 0 →
      6 ≤ ∑ x ∈ spokes G U a h, bareCore G U x) ∧
    (bareCore G U h + bareCore G U k = 1 →
      3 ≤ ∑ x ∈ spokes G U a h, bareCore G U x) := by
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
  have cost := crossCost G T T' wu edge ca cb
  constructor
  · intro zero
    have L : 4 ≤ (doubles G W z h k a b).card := by omega
    have := Nat.mul_le_mul L (show 3 ≤ (doubles G W z h k a b).card - 1 by omega)
    omega
  intro one
  have L : 3 ≤ (doubles G W z h k a b).card := by omega
  have := Nat.mul_le_mul L (show 2 ≤ (doubles G W z h k a b).card - 1 by omega)
  omega

end E151Next.Frontier14.Slope.Flows
#print axioms E151Next.Frontier14.Slope.Flows.pressure
