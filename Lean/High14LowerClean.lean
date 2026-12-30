import High14LowerSame
import High14LowerFull

namespace E151Next.Frontier14.Slope.Clean
open E151Next.NearFlow (bareCore cross spill rough)
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Flexible14
open E151Next.Outside.JointColumns (block_safe)
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}
    {z h k a b w v x y : Fin n}

/-- A candidate with a single path has the first label. The second
free candidate meets both labels. -/
structure Rules (U : Finset (Fin n)) (z h k a b : Fin n) : Prop
    extends Setup G U z h k a b where
  clean : ∀ x ∈ U, ∀ y ∈ U, ¬ Bare G x y
  bu : b ∈ U
  ab : a ≠ b
  bf : b ∈ freeSet G z
  bh : G.Adj b h
  bk : G.Adj b k
  both : (N G z).filter (G.Adj b) = {h,k}

noncomputable abbrev pile (U : Finset (Fin n)) (a b h k w : Fin n) :=
  col G U a b h w ∪ col G U a b k w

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
  obtain ⟨u,uq,ub,uk⟩ := extra_vertex G hq xq yq ne (T.clean _ T.bu _ (mem_inter.mp T.kmem).2)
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
    (T.clean _ (mem_sdiff.mp (mem_filter.mp T.ax).1).1 x xu)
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
    (T.clean _ T.bu _ (mem_sdiff.mp (T.combined hw yp).1).1)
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

end Rules
end E151Next.Frontier14.Slope.Clean
#print axioms E151Next.Frontier14.Slope.Clean.Rules.gain_k
