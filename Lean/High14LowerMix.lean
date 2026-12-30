import High14LowerThin

namespace E151Next.Frontier14.Slope.Mix
open E151Next.NearFlow (bareCore cross spill rough)
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Flexible14
open E151Next.Outside.JointColumns (block_safe)
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}
    {z h k a b w v x y : Fin n}


open E151Next.Frontier14.Slope.Clean

noncomputable def used (U : Finset (Fin n)) (z a b h : Fin n) :=
  (N G z \ U).filter (fun w => (col G U a b h w).Nonempty)

variable {G} (T : Setup G U z h k a b)
include T

private lemma hx_count :
    (rows G U a b h).card ≤ (used G U z a b h).card + 1 := by
  let V := used G U z a b h
  let A := insert a (rows G U a b h)
  let R := (N G z).erase h \ V
  have hm := (mem_inter.mp T.hmem).1
  have sub : V ⊆ (N G z).erase h := fun w hw =>
    mem_erase.mpr ⟨fun e => (mem_sdiff.mp (mem_filter.mp hw).1).2
      (e.symm ▸ (mem_inter.mp T.hmem).2),(mem_sdiff.mp (mem_filter.mp hw).1).1⟩
  have nr : R.card + V.card = 11 := by
    have lo := card_le_card sub
    unfold R
    rw [card_sdiff_of_subset sub,card_erase_of_mem hm,T.hd]
    rw [card_erase_of_mem hm,T.hd] at lo
    omega
  have ar : a ∉ rows G U a b h := fun m => (mem_sdiff.mp m).2 (by simp)
  have an : A ⊆ N G h := insert_subset ((memN G).mpr (slot_adj G T.ax).symm)
    (sdiff_subset.trans inter_subset_left)
  have rn : R ⊆ N G z := sdiff_subset.trans (erase_subset _ _)
  have dis : Disjoint A R := Finset.disjoint_left.mpr fun x ax xr =>
    (T.out h T.hmem).2 x ((memN G).mp (rn xr)) ((memN G).mp (an ax))
  by_contra! big
  have enough : 14 ≤ (A ∪ R).card := by
    rw [card_union_of_disjoint dis,show A.card = (rows G U a b h).card + 1 from
      card_insert_of_notMem ar]
    unfold V at nr
    omega
  obtain ⟨q,hq,sq⟩ := large_set G (d := 13) T.bad _ enough
  refine join G (neighbourhood G an) (neighbourhood G rn) ?_ q hq sq
  intro u um i im ui
  have ih := (mem_erase.mp (mem_sdiff.mp im).1).1
  rcases mem_insert.mp um with rfl|ur
  · exact ih (slot_own G T.ax (rn im) ui)
  obtain ⟨j,jm,_,eq⟩ := (T.reach T.hmem ur).2
  have ij := mem_filter.mpr ⟨rn im,ui⟩
  rw [eq,mem_insert,mem_singleton] at ij
  have iw : i ∈ N G z \ U := (ij.resolve_left ih).symm ▸ jm
  exact (mem_sdiff.mp im).2 (mem_filter.mpr
    ⟨iw,u,mem_filter.mpr ⟨ur,ui.symm⟩⟩)

private lemma winner (clean : ∀ x ∈ U, ∀ y ∈ U, ¬ Bare G x y)
    (hw : w ∈ N G z \ U)
    (two : 2 ≤ (col G U a b h w).card + (col G U a b k w).card) :
    ∃ x ∈ col G U a b h w, G.Adj a x ∧ ∀ u, G.Adj u a → G.Adj u h → ¬ G.Adj u x := by
  have pay := T.column hw
  obtain ⟨i,im⟩ := card_pos.mp (show 0 < ((winners G U a b h k).filter (G.Adj w)).card by omega)
  obtain ⟨m,wi⟩ := mem_filter.mp im
  obtain ⟨r,pr⟩ := mem_filter.mp m
  have iu : i ∈ U := by
    rcases mem_union.mp r with m|m <;> exact (mem_inter.mp (mem_sdiff.mp m).1).2
  have p := pr.resolve_left (clean a (mem_sdiff.mp (mem_filter.mp T.ax).1).1 i iu)
  have ri := (mem_union.mp r).resolve_right (fun l =>
    T.k_misses hw (mem_filter.mpr ⟨l,wi⟩) p.1)
  exact ⟨i,mem_filter.mpr ⟨ri,wi⟩,p.2⟩

private lemma at_most (hw : w ∈ N G z \ U) : (pile G U a b h k w).card ≤ 2 := by
  have d : Disjoint (pile G U a b h k w) ((N G z).erase w) :=
    Finset.disjoint_left.mpr fun _ p r =>
      (mem_sdiff.mp (T.combined hw p).1).2 (mem_of_mem_erase r)
  by_contra! large
  have sz : 14 ≤ (pile G U a b h k w ∪ (N G z).erase w).card := by
    rw [card_union_of_disjoint d,card_erase_of_mem (mem_sdiff.mp hw).1,T.hd]; omega
  obtain ⟨q,hq,sq⟩ := large_set G (d := 13) T.bad _ sz
  exact block_safe G (T.block hw) q hq sq

private lemma ky_count (clean : ∀ x ∈ U, ∀ y ∈ U, ¬ Bare G x y) :
    (rows G U a b k).card ≤ (used G U z a b k).card := by
  have bnd (w : Fin n) (hw : w ∈ N G z \ U) :
      (col G U a b k w).card ≤ if (col G U a b k w).Nonempty then 1 else 0 := by
    split
    · have lim := at_most T hw
      rw [show (pile G U a b h k w).card = _ from card_union_of_disjoint (T.disjoint_cols hw)] at lim
      by_contra! many
      obtain ⟨x,xm,_⟩ := winner T clean hw (by omega)
      have := card_pos.mpr (show (col G U a b h w).Nonempty from ⟨x,xm⟩)
      omega
    next emp => exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp emp)).le
  have h := sum_le_sum bnd
  rw [← card_filter] at h
  exact (T.row_bound T.kmem).trans h

private lemma proper (clean : ∀ x ∈ U, ∀ y ∈ U, ¬ Bare G x y)
    (hw : w ∈ used G U z a b h ∩ used G U z a b k) :
    (pile G U a b h k w).card = 2 ∧ (col G U a b k w).card = 1 ∧
    (∀ x ∈ col G U a b h w, G.Adj a x ∧ ∀ u, G.Adj u a → G.Adj u h → ¬ G.Adj u x) := by
  obtain ⟨hw',hh⟩ := mem_filter.mp (mem_inter.mp hw).1
  have kh := (mem_filter.mp (mem_inter.mp hw).2).2
  have c1 := card_pos.mpr hh
  have c2 := card_pos.mpr kh
  have lim := at_most T hw'
  have eq : (pile G U a b h k w).card =
      (col G U a b h w).card + (col G U a b k w).card := card_union_of_disjoint (T.disjoint_cols hw')
  obtain ⟨i,ic,pr⟩ := winner T clean hw' (by omega)
  refine ⟨by omega,by omega,?_⟩
  intro x xc
  have same : x = i := Finset.card_le_one.mp (by omega) x xc i ic
  exact same.symm ▸ pr

private lemma union_pair (clean : ∀ x ∈ U, ∀ y ∈ U, ¬ Bare G x y)
    (mw : w ∈ used G U z a b h ∩ used G U z a b k)
    (mv : v ∈ used G U z a b h ∩ used G U z a b k) (ne : w ≠ v)
    (yw : y ∈ col G U a b k w) (xv : x ∈ col G U a b k v) :
    G.Adj y x ∧ ∀ r, G.Adj r k → G.Adj r y → ¬ G.Adj r x := by
  have hw := (mem_filter.mp (mem_inter.mp mw).1).1
  have hv := (mem_filter.mp (mem_inter.mp mv).1).1
  obtain ⟨sw,kw,pw⟩ := proper T clean mw
  obtain ⟨sv,kv,pv⟩ := proper T clean mv
  let P := pile G U a b h k w ∪ pile G U a b h k v
  let R := ((N G z).erase w).erase v
  have rs : R ⊆ N G z := (erase_subset _ _).trans (erase_subset _ _)
  have dis : Disjoint (pile G U a b h k w) (pile G U a b h k v) := by
    apply Finset.disjoint_left.mpr
    intro u uw uv
    exact (mem_sdiff.mp hv).2 ((T.combined hw uw).2.2 v
      (mem_erase.mpr ⟨Ne.symm ne,(mem_sdiff.mp hv).1⟩) (T.combined hv uv).2.1.1)
  have info (u : Fin n) (up : u ∈ P) : u ∈ U \ N G z :=
    (mem_union.mp up).elim (fun e => (T.combined hw e).1) (fun e => (T.combined hv e).1)

  have one (u : Fin n) (up : u ∈ P) :
      (u = y ∨ u = x) ∧ (∀ i ∈ R, G.Adj u i → i = k) ∨
      (G.Adj a u ∧ ∀ t, G.Adj t a → G.Adj t h → ¬ G.Adj t u) ∧
        G.Adj h u ∧ (∀ i ∈ R, G.Adj u i → i = h) := by
    rcases mem_union.mp up with uw|uv
    · rcases mem_union.mp uw with uh|uk
      · exact .inr ⟨pw u uh,(memN G).mp (mem_inter.mp (mem_sdiff.mp (mem_filter.mp uh).1).1).1,
          fun _ m => (T.col_fact T.hmem hw uh).2.2 _ (mem_of_mem_erase m)⟩
      exact .inl ⟨.inl (Finset.card_le_one.mp kw.le u uk y yw),
        fun _ m => (T.col_fact T.kmem hw uk).2.2 _ (mem_of_mem_erase m)⟩
    rcases mem_union.mp uv with uh|uk
    · exact .inr ⟨pv u uh,(memN G).mp (mem_inter.mp (mem_sdiff.mp (mem_filter.mp uh).1).1).1,
        fun _ m => (T.col_fact T.hmem hv uh).2.2 _ (mem_erase.mpr ⟨(mem_erase.mp m).1,rs m⟩)⟩
    exact .inl ⟨.inr (Finset.card_le_one.mp kv.le u uk x xv),
      fun _ m => (T.col_fact T.kmem hv uk).2.2 _ (mem_erase.mpr ⟨(mem_erase.mp m).1,rs m⟩)⟩
  have apart : Disjoint P R :=
    Finset.disjoint_left.mpr fun u up ur => (mem_sdiff.mp (info u up)).2 (rs ur)
  have big : 14 ≤ (P ∪ R).card := by
    rw [card_union_of_disjoint apart]
    unfold P R
    rw [card_union_of_disjoint dis,sw,sv,card_erase_of_mem
      (mem_erase.mpr ⟨Ne.symm ne,(mem_sdiff.mp hv).1⟩),card_erase_of_mem (mem_sdiff.mp hw).1,T.hd]
  obtain ⟨q,hq,inc⟩ := large_set G (d := 13) T.bad _ big
  obtain ⟨i,iq,ni⟩ := escapes_neighbor G z q hq
  have ip := (mem_union.mp (inc iq)).resolve_right fun ir => ni ((memN G).mp (rs ir))

  have iu := (mem_sdiff.mp (info i ip)).1
  have core {j : Fin n} (jq : j ∈ q) (ji : j ≠ i) : j ∈ U := by
    rcases mem_union.mp (inc jq) with jp|jr
    · exact (mem_sdiff.mp (info j jp)).1
    rcases one i ip with il|il
    · exact (il.2 j jr (hq.1.1 iq jq ji.symm)).symm ▸ (mem_inter.mp T.kmem).2
    exact (il.2.2 j jr (hq.1.1 iq jq ji.symm)).symm ▸ (mem_inter.mp T.hmem).2
  obtain ⟨j,je⟩ := card_pos.mp (show 0 < (q.erase i).card by
    rw [card_erase_of_mem iq];have := hq.2;omega)
  obtain ⟨ji,jq⟩ := mem_erase.mp je
  obtain ⟨p,pq,pi,pj⟩ := extra_vertex G hq iq jq ji.symm (clean _ iu _ (core jq ji))
  have imm {d c : Fin n} (dq : d ∈ q) (cq : c ∈ q) (ne : d ≠ c)
      (colw : d ∈ pile G U a b h k w) (colw' : c ∈ pile G U a b h k w) : False :=
    (T.combined hw colw).2.1.2 c (hq.1.1 dq cq ne) (T.combined hw colw').2.1.1.symm
  have imm' {d c : Fin n} (dq : d ∈ q) (cq : c ∈ q) (ne : d ≠ c)
      (colv : d ∈ pile G U a b h k v) (colv' : c ∈ pile G U a b h k v) : False :=
    (T.combined hv colv).2.1.2 c (hq.1.1 dq cq ne) (T.combined hv colv').2.1.1.symm
  have done' {d c : Fin n} (dq : d ∈ q) (cq : c ∈ q)
      (di : d ≠ i) (ci : c ≠ i) (dc : d ≠ c) (dp : d ∈ P) (cr : c ∈ R) :
      G.Adj y x ∧ ∀ r, G.Adj r k → G.Adj r y → ¬ G.Adj r x := by
    have id' := hq.1.1 iq dq di.symm
    have ic := hq.1.1 iq cq ci.symm
    have de := hq.1.1 dq cq dc
    have triple : (i = y ∨ i = x) ∧ (d = y ∨ d = x) ∧ c = k := by
      rcases one i ip with il|il <;> rcases one d dp with dl|dl
      · exact ⟨il.1,dl.1,il.2 c cr ic⟩
      · exact (T.hk ((dl.2.2 c cr de).symm.trans (il.2 c cr ic))).elim
      · exact (T.hk ((il.2.2 c cr ic).symm.trans (dl.2 c cr de))).elim
      exact (il.1.2 d dl.1.1.symm dl.2.1.symm id'.symm).elim
    have yz : (i = y ∧ d = x) ∨ (i = x ∧ d = y) := by
      have l := triple.1
      have r := triple.2.1
      rcases l with l|l <;> rcases r with r|r <;>
        first | exact .inl ⟨l,r⟩ | exact .inr ⟨l,r⟩ | exact (di (r.trans l.symm)).elim
    constructor
    · rcases yz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact id'
      exact id'.symm
    intro r rk ry rx
    obtain ⟨u,uq,miss⟩ := escapes_neighbor G r q hq
    have ui : u ≠ i := fun eq => miss (eq.symm ▸ triple.1.elim
      (fun l => l.symm ▸ ry) (fun l => l.symm ▸ rx))
    have ud : u ≠ d := fun eq => miss (eq.symm ▸ triple.2.1.elim
      (fun l => l.symm ▸ ry) (fun l => l.symm ▸ rx))
    rcases mem_union.mp (inc uq) with up|ur
    · rcases mem_union.mp ip with iw|iv <;> rcases mem_union.mp dp with dw|dv <;>
        rcases mem_union.mp up with uw|uv <;>
        first | exact imm dq iq di dw iw | exact imm' dq iq di dv iv |
          exact imm uq iq ui uw iw | exact imm' uq iq ui uv iv |
          exact imm uq dq ud uw dw | exact imm' uq dq ud uv dv
    rcases one i ip with il|il
    · exact miss ((il.2 u ur (hq.1.1 iq uq ui.symm)).symm ▸ rk)
    exact T.hk ((il.2.2 c cr ic).symm.trans triple.2.2)
  rcases mem_union.mp (inc jq) with jp|jr <;> rcases mem_union.mp (inc pq) with pp|pr
  · rcases mem_union.mp ip with iw|iv <;> rcases mem_union.mp jp with jw|jv <;>
      rcases mem_union.mp pp with pw'|pv' <;>
      first | exact (imm jq iq ji jw iw).elim | exact (imm' jq iq ji jv iv).elim |
        exact (imm pq iq pi pw' iw).elim | exact (imm' pq iq pi pv' iv).elim |
        exact (imm pq jq pj pw' jw).elim | exact (imm' pq jq pj pv' jv).elim
  · exact done' jq pq ji pi pj.symm jp pr
  · exact done' pq jq pi ji pj pp jr
  rcases one i ip with il|il
  · exact (pj ((il.2 p pr (hq.1.1 iq pq pi.symm)).trans (il.2 j jr (hq.1.1 iq jq ji.symm)).symm)).elim
  exact (pj ((il.2.2 p pr (hq.1.1 iq pq pi.symm)).trans (il.2.2 j jr (hq.1.1 iq jq ji.symm)).symm)).elim

theorem count (clean : ∀ x ∈ U, ∀ y ∈ U, ¬ Bare G x y) :
    (rows G U a b h).card + (rows G U a b k).card ≤ 13 := by
  let H := used G U z a b h
  let K := used G U z a b k
  let B := H ∩ K
  have small : B.card ≤ 2 := by
    by_contra! many
    obtain ⟨i,ib⟩ := card_pos.mp (show 0 < B.card by omega)
    obtain ⟨j,l,jm,lm,jl⟩ := one_lt_card_iff.mp (show 1 < (B.erase i).card by
      rw [card_erase_of_mem ib];omega)
    obtain ⟨ji,jb⟩ := mem_erase.mp jm
    obtain ⟨li,lb⟩ := mem_erase.mp lm
    obtain ⟨x,xi⟩ := (mem_filter.mp (mem_inter.mp ib).2).2
    obtain ⟨y,yj⟩ := (mem_filter.mp (mem_inter.mp jb).2).2
    obtain ⟨r,rl⟩ := (mem_filter.mp (mem_inter.mp lb).2).2
    have ij := union_pair T clean ib jb ji.symm xi yj
    have ri := union_pair T clean lb ib li rl xi
    have rj := union_pair T clean lb jb jl.symm rl yj
    exact ij.2 r ((memN G).mp (mem_inter.mp (mem_sdiff.mp (mem_filter.mp rl).1).1).1).symm ri.1 rj.1
  have cover : H ∪ K ⊆ N G z \ U := union_subset (filter_subset _ _) (filter_subset _ _)
  have le := card_le_card cover
  rw [card_sdiff,T.hd,inter_comm U,T.pair,card_pair T.hk] at le
  have comb := card_union_add_card_inter H K
  have left := hx_count T
  have right := ky_count T clean
  unfold B H K at small
  unfold H K at le comb
  omega


/-- Keep the possible second free row on the h side. Any interaction
with the remaining neighbourhood can occur only through this row. -/
private lemma hx_all (bf : b ∈ freeSet G z) :
    (N G h ∩ U).card ≤ (used G U z a b h).card + 2 := by
  let V := used G U z a b h
  let A := N G h ∩ U
  let R := (N G z).erase h \ V
  have hm := (mem_inter.mp T.hmem).1
  have sub : V ⊆ (N G z).erase h := fun w hw =>
    mem_erase.mpr ⟨fun e => (mem_sdiff.mp (mem_filter.mp hw).1).2
      (e.symm ▸ (mem_inter.mp T.hmem).2),(mem_sdiff.mp (mem_filter.mp hw).1).1⟩
  have nr : R.card + V.card = 11 := by
    have lo := card_le_card sub
    unfold R
    rw [card_sdiff_of_subset sub,card_erase_of_mem hm,T.hd]
    rw [card_erase_of_mem hm,T.hd] at lo
    omega
  have rn : R ⊆ N G z := sdiff_subset.trans (erase_subset _ _)
  have dis : Disjoint A R := Finset.disjoint_left.mpr fun x ax xr =>
    (T.out h T.hmem).2 x ((memN G).mp (rn xr)) ((memN G).mp (mem_inter.mp ax).1)
  by_contra! big
  have enough : 14 ≤ (A ∪ R).card := by
    rw [card_union_of_disjoint dis]
    unfold V at nr
    unfold A
    omega
  obtain ⟨q,hq,sq⟩ := large_set G (d := 13) T.bad _ enough
  obtain ⟨i,iq,hi⟩ := escapes_neighbor G h q hq
  have im := (mem_union.mp (sq iq)).resolve_left fun ax => hi ((memN G).mp (mem_inter.mp ax).1)
  have ih := (mem_erase.mp (mem_sdiff.mp im).1).1
  apply (mem_filter.mp bf).2
  refine ⟨q,hq,?_⟩
  intro u uq
  rcases mem_union.mp (sq uq) with um|ur
  · have ui := hq.1.1 uq iq (fun e => Finset.disjoint_left.mp dis um (e.symm ▸ im))
    by_cases ub : u=b
    · exact mem_insert.mpr (.inl ub)
    have ua : u ≠ a := fun e => ih (slot_own G T.ax (rn im) (e ▸ ui))
    have row : u ∈ rows G U a b h := mem_sdiff.mpr ⟨um,by simp [ua,ub]⟩
    obtain ⟨j,jm,_,eq⟩ := (T.reach T.hmem row).2
    have ij := mem_filter.mpr ⟨rn im,ui⟩
    rw [eq,mem_insert,mem_singleton] at ij
    have iw : i ∈ N G z \ U := (ij.resolve_left ih).symm ▸ jm
    exact ((mem_sdiff.mp im).2 (mem_filter.mpr
      ⟨iw,u,mem_filter.mpr ⟨row,ui.symm⟩⟩)).elim
  exact mem_insert_of_mem (rn ur)

theorem shifted (bf : b ∈ freeSet G z) (clean : ∀ x ∈ U, ∀ y ∈ U, ¬ Bare G x y) :
    (N G h ∩ U).card + (rows G U a b k).card ≤ 14 := by
  let H := used G U z a b h
  let K := used G U z a b k
  let B := H ∩ K
  have small : B.card ≤ 2 := by
    by_contra! many
    obtain ⟨i,ib⟩ := card_pos.mp (show 0 < B.card by omega)
    obtain ⟨j,l,jm,lm,jl⟩ := one_lt_card_iff.mp (show 1 < (B.erase i).card by
      rw [card_erase_of_mem ib];omega)
    obtain ⟨ji,jb⟩ := mem_erase.mp jm
    obtain ⟨li,lb⟩ := mem_erase.mp lm
    obtain ⟨x,xi⟩ := (mem_filter.mp (mem_inter.mp ib).2).2
    obtain ⟨y,yj⟩ := (mem_filter.mp (mem_inter.mp jb).2).2
    obtain ⟨r,rl⟩ := (mem_filter.mp (mem_inter.mp lb).2).2
    have ij := union_pair T clean ib jb ji.symm xi yj
    have ri := union_pair T clean lb ib li rl xi
    have rj := union_pair T clean lb jb jl.symm rl yj
    exact ij.2 r ((memN G).mp (mem_inter.mp (mem_sdiff.mp (mem_filter.mp rl).1).1).1).symm ri.1 rj.1
  have cover : H ∪ K ⊆ N G z \ U := union_subset (filter_subset _ _) (filter_subset _ _)
  have le := card_le_card cover
  rw [card_sdiff,T.hd,inter_comm U,T.pair,card_pair T.hk] at le
  have comb := card_union_add_card_inter H K
  have left := hx_all T bf
  have right := ky_count T clean
  unfold B H K at small
  unfold H K at le comb
  omega

end E151Next.Frontier14.Slope.Mix
#print axioms E151Next.Frontier14.Slope.Mix.count

#print axioms E151Next.Frontier14.Slope.Mix.shifted
