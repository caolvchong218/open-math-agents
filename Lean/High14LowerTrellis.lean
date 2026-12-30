import High14LowerCorridor
import High14BranchDoubled

namespace E151Next.Frontier14.Slope.Trellis
open E151Next.NearFlow (bareCore cross spill rough)
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Flexible14
open E151Next.Outside.JointColumns (block_safe)
open scoped Classical
open E151Next.Frontier14.Slope.Clean
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}
    {z h k a b w v x y : Fin n}

/-- A candidate with a single path has the first label. The second
free candidate meets both labels. -/
structure Rules (U : Finset (Fin n)) (z h k a b : Fin n) : Prop
    extends Setup G U z h k a b where
  clean : ∀ y ∈ U, ¬ Bare G a y
  bu : b ∈ U
  ab : a ≠ b
  bf : b ∈ freeSet G z
  bh : G.Adj b h
  bk : G.Adj b k
  both : (N G z).filter (G.Adj b) = {h,k}

namespace Rules
variable {G} (T : Rules G U z h k a b)
include T

lemma bn : b ∉ N G z :=
  fun m => (T.out h T.hmem).2 b ((memN G).mp m) T.bh.symm

lemma ha : G.Adj a h := slot_adj G T.ax

lemma size_column (hw : w ∈ N G z \ U) : (pile G U a b h k w).card ≤ 2 := by
  have d : Disjoint (pile G U a b h k w) ((N G z).erase w) :=
    Finset.disjoint_left.mpr fun _ p r =>
      (mem_sdiff.mp (T.combined hw p).1).2 (mem_of_mem_erase r)
  by_contra! large
  have sz : 14 ≤ (pile G U a b h k w ∪ (N G z).erase w).card := by
    rw [card_union_of_disjoint d,card_erase_of_mem (mem_sdiff.mp hw).1,T.hd]; omega
  obtain ⟨q,hq,sq⟩ := large_set G (d := 13) T.bad _ sz
  exact block_safe G (T.block hw) q hq sq

lemma miss (hx : x ∈ pile G U a b h k w) : x ≠ a ∧ x ≠ b := by
  have go : ∀ u, x ∈ col G U a b u w → x ≠ a ∧ x ≠ b := by
    intro u h
    have ne := (mem_sdiff.mp (mem_filter.mp h).1).2
    simpa only [mem_insert,mem_singleton,not_or] using ne
  exact (mem_union.mp hx).elim (go h) (go k)

/-- If two rows from the first group shared a column, dropping that
column together with the first label makes space for four rows. Only
the common candidate still touches the remaining neighbourhood. -/
lemma h_limit (hw : w ∈ N G z \ U) : (col G U a b h w).card ≤ 1 := by
  let C := col G U a b h w
  let P := insert a (insert b C)
  let R := ((N G z).erase w).erase h
  have hm := T.hmem
  have pos : h ∈ (N G z).erase w := mem_erase.mpr
    ⟨fun e => (mem_sdiff.mp hw).2 (e ▸ (mem_inter.mp hm).2),(mem_inter.mp hm).1⟩
  have nr : R.card = 10 := by
    unfold R
    rw [card_erase_of_mem pos,card_erase_of_mem (mem_sdiff.mp hw).1,T.hd]
  have ps (x : Fin n) (hx : x ∈ P) : x ∉ N G z ∧ G.Adj h x := by
    rcases mem_insert.mp hx with rfl|hx
    · exact ⟨(mem_sdiff.mp (mem_filter.mp T.ax).1).2,T.ha.symm⟩
    rcases mem_insert.mp hx with rfl|m
    · exact ⟨T.bn,T.bh.symm⟩
    exact ⟨(mem_sdiff.mp (T.col_fact hm hw m).1).2,
      (memN G).mp (mem_inter.mp (mem_sdiff.mp (mem_filter.mp m).1).1).1⟩
  have dis : Disjoint P R := Finset.disjoint_left.mpr fun x xp xr =>
    (ps x xp).1 (mem_of_mem_erase (mem_of_mem_erase xr))
  have rs : R ⊆ N G z := (erase_subset _ _).trans (erase_subset _ _)
  have ac : a ∉ C := fun m => (mem_sdiff.mp (mem_filter.mp m).1).2 (by simp)
  have bc : b ∉ C := fun m => (mem_sdiff.mp (mem_filter.mp m).1).2 (by simp)
  have size : (P ∪ R).card = C.card + 12 := by
    rw [card_union_of_disjoint dis,nr]
    unfold P
    rw [card_insert_of_notMem (by simp [T.ab,ac]),card_insert_of_notMem bc]
  have only (x : Fin n) (xp : x ∈ P) (y : Fin n) (yr : y ∈ R) (xy : G.Adj x y) :
      x = b ∧ y = k := by
    rcases mem_insert.mp xp with rfl|xp
    · exact ((mem_erase.mp yr).1 (slot_own G T.ax (rs yr) xy)).elim
    rcases mem_insert.mp xp with rfl|m
    · have a := mem_filter.mpr ⟨rs yr,xy⟩
      rw [T.both,mem_insert,mem_singleton] at a
      exact ⟨rfl,a.resolve_left (mem_erase.mp yr).1⟩
    exact ((mem_erase.mp yr).1 ((T.col_fact hm hw m).2.2 y (mem_of_mem_erase yr) xy)).elim
  by_contra! many
  obtain ⟨q,hq,inc⟩ := large_set G (d := 13) T.bad (P ∪ R) (by unfold C at size; omega)
  obtain ⟨x,xq,zx⟩ := escapes_neighbor G z q hq
  obtain ⟨y,yq,hy⟩ := escapes_neighbor G h q hq
  have xp := (mem_union.mp (inc xq)).resolve_right fun xr => zx ((memN G).mp (rs xr))
  have yr := (mem_union.mp (inc yq)).resolve_left fun yp => hy (ps y yp).2
  have ne : x ≠ y := fun e => (ps x xp).1 (e.symm ▸ rs yr)
  obtain ⟨xb,yk⟩ := only x xp y yr (hq.1.1 xq yq ne)
  subst x
  subst y
  obtain ⟨u,uq,ub,uk⟩ := extra_vertex G hq xq yq ne (T.low _ T.bu k T.kmem)
  rcases mem_union.mp (inc uq) with up|ur
  · exact ub (only u up _ yr (hq.1.1 uq yq uk)).1
  exact uk (only _ xp u ur (hq.1.1 xq uq ub.symm)).2

lemma gain_h (hw : w ∈ N G z \ U) (sz : (pile G U a b h k w).card = 2) :
    ∃ x ∈ col G U a b h w, G.Adj a x ∧ ∀ y, G.Adj y a → G.Adj y h → ¬ G.Adj y x := by
  have sp : (pile G U a b h k w).card = (col G U a b h w).card + (col G U a b k w).card :=
    card_union_of_disjoint (T.disjoint_cols hw)
  have c := T.column hw
  obtain ⟨x,m⟩ := card_pos.mp (show 0 < ((winners G U a b h k).filter (G.Adj w)).card by omega)
  obtain ⟨xm,wx⟩ := mem_filter.mp m
  obtain ⟨r,pr⟩ := mem_filter.mp xm
  have xu : x ∈ U := by
    rcases mem_union.mp r with t|t <;> exact (mem_inter.mp (mem_sdiff.mp t).1).2
  obtain ⟨hx,ax,alone⟩ := pr.resolve_left
    (T.clean x xu)
  have first := (mem_union.mp r).resolve_right fun rk => T.k_misses hw (mem_filter.mpr ⟨rk,wx⟩) hx
  exact ⟨x,mem_filter.mpr ⟨first,wx⟩,ax,alone⟩

lemma gain_k (hw : w ∈ N G z \ U) (sz : (pile G U a b h k w).card = 2)
    (cx : x ∈ col G U a b h w)
    (alone : ∀ y, G.Adj y a → G.Adj y h → ¬ G.Adj y x) :
    ∃ y ∈ col G U a b k w, G.Adj b y ∧ ∀ v, G.Adj v b → G.Adj v k → ¬ G.Adj v y := by
  let P := pile G U a b h k w
  let R := (N G z).erase w
  have px : x ∈ P := mem_union_left _ cx
  have dis : Disjoint P R := Finset.disjoint_left.mpr fun _ p r =>
    (mem_sdiff.mp (T.combined hw p).1).2 (mem_of_mem_erase r)
  have miss : b ∉ P ∪ R := by
    intro mb
    rcases mem_union.mp mb with p|r
    · exact (T.miss p).2 rfl
    exact T.bn (mem_of_mem_erase r)
  have huge : 14 ≤ (insert b (P ∪ R)).card := by
    rw [card_insert_of_notMem miss,card_union_of_disjoint dis]
    unfold P R
    rw [sz,card_erase_of_mem (mem_sdiff.mp hw).1,T.hd]
  obtain ⟨q,hq,sub⟩ := large_set G (d := 13) T.bad _ huge
  have bq : b ∈ q := by
    by_contra m
    exact block_safe G (T.block hw) q hq (fun _ ha =>
      (mem_insert.mp (sub ha)).resolve_left (fun e => m (e ▸ ha)))
  obtain ⟨y,yq,yp⟩ : ∃ y ∈ q, y ∈ P := by
    by_contra! no
    apply (mem_filter.mp T.bf).2
    refine ⟨q,hq,?_⟩
    intro y hy
    rcases mem_insert.mp (sub hy) with e|p
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (mem_of_mem_erase ((mem_union.mp p).resolve_left (no y hy)))
  have yb := (T.miss yp).2
  have by' := hq.1.1 bq yq yb.symm
  have yc : y ∈ col G U a b k w := by
    apply (mem_union.mp yp).resolve_left
    intro yh
    have yx := Finset.card_le_one.mp (T.h_limit hw) _ yh _ cx
    have ba := (free_adj G (d := 12) T.bad T.hd T.afree T.bf T.ab).symm
    exact alone b ba T.bh (yx ▸ by')
  obtain ⟨u,uq,ub,uy⟩ := extra_vertex G hq bq yq yb.symm
    (fun br => br.2 k T.bk ((memN G).mp (mem_inter.mp (mem_sdiff.mp (mem_filter.mp yc).1).1).1).symm)
  have dual {v : Fin n} (vq : v ∈ q) (vb : v ≠ b) (vy : v ≠ y) : v = k := by
    rcases mem_union.mp ((mem_insert.mp (sub vq)).resolve_left vb) with vp|vr
    · exact ((T.block hw).left v vp y yp (hq.1.1 vq yq vy)).elim
    exact (T.col_fact T.kmem hw yc).2.2 v vr (hq.1.1 yq vq vy.symm)
  have uk := dual uq ub uy
  refine ⟨y,yc,by',?_⟩
  intro t tb tk ty
  obtain ⟨v,vq,nv⟩ := escapes_neighbor G t q hq
  by_cases vb : v = b
  · exact nv (vb.symm ▸ tb)
  by_cases vy : v = y
  · exact nv (vy.symm ▸ ty)
  exact nv ((dual vq vb vy).symm ▸ tk)

lemma tagged (hw : w ∈ N G z \ U) (sz : (pile G U a b h k w).card = 2)
    (px : x ∈ pile G U a b h k w) :
    ∃ t, tag G a b h k x t ∧ ∀ u ∈ (N G z).erase w, G.Adj x u → u = t := by
  obtain ⟨i,ih,ai,ph⟩ := T.gain_h hw sz
  obtain ⟨j,jk,bj,pk⟩ := T.gain_k hw sz ih ph
  have ne : i ≠ j := fun e => Finset.disjoint_left.mp (T.disjoint_cols hw) ih (e.symm ▸ jk)
  have pair : ({i,j} : Finset (Fin n)) = pile G U a b h k w :=
    eq_of_subset_of_card_le (insert_subset (mem_union_left _ ih)
      (singleton_subset_iff.mpr (mem_union_right _ jk))) (by rw [sz,card_pair ne])
  rw [← pair,mem_insert,mem_singleton] at px
  rcases px with rfl|rfl
  · exact ⟨h,⟨Or.inl rfl,(memN G).mp (mem_inter.mp (mem_sdiff.mp (mem_filter.mp ih).1).1).1,
      fun _ => ⟨ai,ph⟩,fun e => (T.hk e).elim⟩,(T.col_fact T.hmem hw ih).2.2⟩
  exact ⟨k,⟨Or.inr rfl,(memN G).mp (mem_inter.mp (mem_sdiff.mp (mem_filter.mp jk).1).1).1,
    fun e => (T.hk e.symm).elim,fun _ => ⟨bj,pk⟩⟩,(T.col_fact T.kmem hw jk).2.2⟩


lemma ab_tri : G.Adj a b ∧ ∀ u, G.Adj u a → G.Adj u b → ¬G.Adj u h := by
  obtain ⟨q,hq,sub,aq,bq⟩ := free_clique G (d := 12) T.bad T.hd T.afree T.bf T.ab
  refine ⟨hq.1.1 aq bq T.ab,?_⟩
  intro v va vb vh
  obtain ⟨r,rq,miss⟩ := escapes_neighbor G v q hq
  rcases mem_insert.mp (sub rq) with rfl|rt
  · exact miss va
  rcases mem_insert.mp rt with rfl|rn
  · exact miss vb
  have ra : r ≠ a := fun e => miss (e.symm ▸ va)
  exact miss ((slot_own G T.ax rn (hq.1.1 aq rq ra.symm)).symm ▸ vh)

end Rules

open Doubled (doubles)
private lemma occupancy (T : Setup G U z h k a b) :
    (rows G U a b h).card + (rows G U a b k).card ≤
      10 + (doubles G U z h k a b).card := by
  let L := N G z \ U
  have size : L.card = 10 := by
    unfold L
    rw [card_sdiff,T.hd,inter_comm U,T.pair]
    simp [T.hk]
  have colCost (w : Fin n) (hw : w ∈ L) :
      (col G U a b h w).card + (col G U a b k w).card ≤
      1 + if (pile G U a b h k w).card = 2 then 1 else 0 := by
    have d : Disjoint (pile G U a b h k w) ((N G z).erase w) :=
      Finset.disjoint_left.mpr fun _ p r =>
        (mem_sdiff.mp (T.combined hw p).1).2 (mem_of_mem_erase r)
    have lim : (pile G U a b h k w).card ≤ 2 := by
      by_contra! large
      have sz : 14 ≤ (pile G U a b h k w ∪ (N G z).erase w).card := by
        rw [card_union_of_disjoint d,card_erase_of_mem (mem_sdiff.mp hw).1,T.hd]; omega
      obtain ⟨q,hq,sq⟩ := large_set G (d := 13) T.bad _ sz
      exact block_safe G (T.block hw) q hq sq
    have eq : (pile G U a b h k w).card = (col G U a b h w).card + (col G U a b k w).card :=
      card_union_of_disjoint (T.disjoint_cols hw)
    split <;> omega
  have tot := sum_le_sum (s := L) colCost
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,← card_filter,size] at tot
  exact (Nat.add_le_add (T.row_bound T.hmem) (T.row_bound T.kmem)).trans tot

private lemma mono_edge (cap : ∀ u ∈ U, bareCore G U u ≤ 1)
    {i j l : Fin n} (iu : i ∈ U) (ju : j ∈ U) (lu : l ∈ U)
    (ij : Bare G i j) (il : Bare G i l) : j = l := by
  exact card_le_one.mp (cap i iu) j
    (mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr ij.1,ju⟩,ij⟩) l
    (mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr il.1,lu⟩,il⟩)

private lemma solo (T : Setup G U z h k a b)
    (hw : w ∈ N G z \ U) (hv : v ∈ N G z \ U)
    (xw : x ∈ pile G U a b h k w) (xv : x ∈ pile G U a b h k v) : w = v := by
  by_contra ne
  exact (mem_sdiff.mp hv).2 ((T.combined hw xw).2.2 v
    (mem_erase.mpr ⟨Ne.symm ne,(mem_sdiff.mp hv).1⟩) (T.combined hv xv).2.1.1)


namespace Rules
variable {G} (T : Rules G U z h k a b)
include T

lemma wide (H : 8 ≤ (N G h ∩ U).card) (K : 8 ≤ (N G k ∩ U).card) :
    3 ≤ (doubles G U z h k a b).card := by
  have ah := card_sdiff_add_card_inter (N G h ∩ U) {a,b}
  have ak := card_sdiff_add_card_inter (N G k ∩ U) {a,b}
  have left := card_le_card (show (N G h ∩ U) ∩ {a,b} ⊆ ({a,b} : Finset (Fin n)) from inter_subset_right)
  have na : ¬ G.Adj a k := fun e => T.hk (slot_own G T.ax (mem_inter.mp T.kmem).1 e).symm
  have right := card_le_card (show (N G k ∩ U) ∩ {a,b} ⊆ ({b} : Finset (Fin n)) by
    intro x xm
    obtain ⟨xu,xp⟩ := mem_inter.mp xm
    exact (mem_insert.mp xp).resolve_left fun eq => na ((memN G).mp (eq ▸ (mem_inter.mp xu).1)).symm)
  rw [card_pair T.ab] at left
  rw [card_singleton] at right
  have n := occupancy G T.toSetup
  unfold rows at n
  omega

private lemma conflict (w : Fin n) (hw : w ∈ doubles G U z h k a b)
    (v : Fin n) (hv : v ∈ doubles G U z h k a b) (ne : w ≠ v) :
    ∃ x ∈ pile G U a b h k w, ∃ y ∈ pile G U a b h k v, Bare G x y := by
  obtain ⟨mw,cw⟩ := mem_filter.mp hw
  obtain ⟨mv,cv⟩ := mem_filter.mp hv
  apply Clean.collide T.toSetup mw mv cw cv ne
  intro x hx
  rcases mem_union.mp hx with xw|xv
  · obtain ⟨t,c,only⟩ := T.tagged mw cw xw
    exact ⟨t,c,fun _ m => only _ (mem_of_mem_erase m)⟩
  obtain ⟨t,c,only⟩ := T.tagged mv cv xv
  exact ⟨t,c,fun _ m => only _ (mem_erase.mpr
    ⟨(mem_erase.mp m).1,mem_of_mem_erase (mem_of_mem_erase m)⟩)⟩

lemma opposite (cap : ∀ i ∈ U, bareCore G U i ≤ 1)
    (size : 3 ≤ (doubles G U z h k a b).card)
    (hw : w ∈ doubles G U z h k a b) (yk : y ∈ col G U a b k w) :
    ¬ G.Adj a y := by
  intro ay
  let C := doubles G U z h k a b
  let P := pile G U a b h k
  obtain ⟨i,j,im,jm,ij⟩ := one_lt_card_iff.mp (show 1 < (C.erase w).card by
    unfold C;rw [card_erase_of_mem hw]; omega)
  obtain ⟨iw,ic⟩ := mem_erase.mp im
  obtain ⟨jw,jc⟩ := mem_erase.mp jm
  obtain ⟨x,xw,r,ri,xr⟩ := T.conflict w hw i ic iw.symm
  obtain ⟨v,vw,s,sj,vs⟩ := T.conflict w hw j jc jw.symm
  have ky := (memN G).mp (mem_inter.mp (mem_sdiff.mp (mem_filter.mp yk).1).1).1
  have free {l t : Fin n} (lc : l ∈ C) (tl : t ∈ P l) : ¬ Bare G y t := by
    obtain ⟨lm,cl⟩ := mem_filter.mp lc
    obtain ⟨u,tag,_⟩ := T.tagged lm cl tl
    intro br
    rcases tag.1 with rfl|rfl
    · exact br.2 a ay.symm (tag.2.2.1 rfl).1.symm
    exact br.2 _ ky.symm tag.2.1.symm
  have xy : x ≠ y := fun eq => free ic ri (eq ▸ xr)
  have vy : v ≠ y := fun eq => free jc sj (eq ▸ vs)
  have py : y ∈ P w := mem_union_right _ yk
  have low : (P w).card = 2 := (mem_filter.mp hw).2
  have xv := card_le_one.mp (show (P w \ {y}).card ≤ 1 by
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr py),low,card_singleton])
    _ (mem_sdiff.mpr ⟨xw,by simpa using xy⟩) _ (mem_sdiff.mpr ⟨vw,by simpa using vy⟩)
  subst v
  have mem {l t : Fin n} (lc : l ∈ C) (tl : t ∈ P l) : t ∈ U :=
    (mem_sdiff.mp (T.combined (mem_filter.mp lc).1 tl).1).1
  have rs := mono_edge G cap (mem hw xw) (mem ic ri) (mem jc sj) xr vs
  subst s
  exact ij (solo G T.toSetup (mem_filter.mp ic).1 (mem_filter.mp jc).1 ri sj)


theorem excess (W : NearFlow.Witness22 G U)
    (cap : ∀ i ∈ U, bareCore G U i ≤ 1)
    (H : 8 ≤ (N G h ∩ U).card) (K : 8 ≤ (N G k ∩ U).card)
    (size : (links G U b).card = 8) : False := by
  have wide := T.wide H K
  obtain ⟨J,js,jc⟩ := exists_subset_card_eq wide
  have get (i : Fin n) (im : i ∈ J) :
      ∃ y ∈ col G U a b k i, G.Adj b y ∧ ∀ t, G.Adj t b → G.Adj t k → ¬ G.Adj t y := by
    obtain ⟨wi,sz⟩ := mem_filter.mp (js im)
    obtain ⟨x,xh,_,alone⟩ := T.gain_h wi sz
    exact T.gain_k wi sz xh alone
  let _ : Nonempty (Fin n) := ⟨z⟩
  choose! f mf adj priv using get
  let L := J.image f
  have inj : Set.InjOn f (J : Set (Fin n)) := by
    intro i im j jm eq
    exact solo G T.toSetup (mem_filter.mp (js im)).1 (mem_filter.mp (js jm)).1
      (mem_union_right _ (mf i im)) (mem_union_right _ (eq.symm ▸ mf j jm))
  have lc : L.card = 3 := (card_image_of_injOn inj).trans jc
  have arms (y : Fin n) (ym : y ∈ L) : y ∈ U ∧ G.Adj b y ∧ G.Adj k y ∧
      ¬ G.Adj a y ∧ ¬ G.Adj h y ∧ ∀ t, G.Adj t b → G.Adj t k → ¬ G.Adj t y := by
    obtain ⟨i,im,rfl⟩ := mem_image.mp ym
    have row := mem_inter.mp (mem_sdiff.mp (mem_filter.mp (mf i im)).1).1
    exact ⟨row.2,adj i im,(memN G).mp row.1,T.opposite cap wide (js im) (mf i im),
      T.k_misses (mem_filter.mp (js im)).1 (mf i im),priv i im⟩
  have bf (i : Fin n) (iu : i ∈ U) (bi : G.Adj b i) : i ∈ U.filter (G.Adj b) :=
    mem_filter.mpr ⟨iu,bi⟩
  have ah := bf h (mem_inter.mp T.hmem).2 T.bh
  have aa := bf a (mem_sdiff.mp (mem_filter.mp T.ax).1).1 T.ab_tri.1.symm
  have kk := bf k (mem_inter.mp T.kmem).2 T.bk
  have al : a ∈ links G U b := mem_filter.mpr ⟨aa,h,ah,T.ha⟩
  have hl : h ∈ links G U b := mem_filter.mpr ⟨ah,a,aa,T.ha.symm⟩
  obtain ⟨i,im⟩ := card_pos.mp (show 0 < L.card by omega)
  have kl : k ∈ links G U b := mem_filter.mpr
    ⟨kk,i,bf i (arms i im).1 (arms i im).2.1,(arms i im).2.2.1⟩
  have ak : ¬ G.Adj a k := fun e => T.hk (slot_own G T.ax (mem_inter.mp T.kmem).1 e).symm
  have hk : ¬ G.Adj h k := (T.out h T.hmem).2 k ((memN G).mp (mem_inter.mp T.kmem).1)
  have ne : a ≠ k := fun e => (mem_sdiff.mp (mem_filter.mp T.ax).1).2 (e.symm ▸ (mem_inter.mp T.kmem).1)
  refine Corridor.no_corridor G W T.bu size al hl kl T.ha ne T.hk ak hk ?_ lc ?_ ?_ ?_ ?_
  · intro t tm at' ht
    exact T.ab_tri.2 t at'.symm ((memN G).mp (links_sub G U b tm)).symm ht.symm
  · intro j jm
    exact mem_filter.mpr ⟨bf j (arms j jm).1 (arms j jm).2.1,k,kk,(arms j jm).2.2.1.symm⟩
  · exact fun j jm => (arms j jm).2.2.2.1
  · exact fun j jm => (arms j jm).2.2.2.2.1
  exact fun j jm => ⟨(arms j jm).2.2.1,fun t tm kt jt =>
    (arms j jm).2.2.2.2.2 t ((memN G).mp (links_sub G U b tm)).symm kt.symm jt.symm⟩

end Rules
end E151Next.Frontier14.Slope.Trellis
#print axioms E151Next.Frontier14.Slope.Trellis.Rules.excess
