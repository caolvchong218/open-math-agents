import High13ColumnJoint

namespace E151Next.Outside.EightColumns
open E151Next.Outside.JointColumns
open SimpleGraph Finset E151Bounded HighSwap Labels OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}
    {z a b h k w x v : Fin n}

/-- The remaining case for a degree-eleven exterior vertex z. Two
single rows a,b have the same internal witness h. Assume no core
row reaches z in three ways and derive a contradiction below. -/
structure Setup (U : Finset (Fin n)) (z h k a b : Fin n) : Prop where
  bad : ¬ G.cliqueTransversalNumber ≤ n - 13
  zo : z ∉ U
  low : ∀ x ∈ U, ∀ y ∈ N G z ∩ U, ¬ Bare G x y
  ac : ((N G a ∩ U).filter (Bare G a)).card ≤ 2
  bc : ∀ y ∈ U, ¬ Bare G b y
  hd : (N G z).card = 11
  pair : N G z ∩ U = {h,k}
  hk : h ≠ k
  first : 7 ≤ (N G h ∩ U).card
  second : 8 ≤ (N G k ∩ U).card
  out : ∀ v ∈ N G z ∩ U, Bare G z v
  ax : a ∈ slot G U z h
  bx : b ∈ slot G U z h
  ab : a ≠ b
  cap : ∀ x ∈ U \ N G z, c G z x ≤ 2

namespace Setup

variable {G} (D : Setup G U z h k a b)
include D

lemma hmem : h ∈ N G z ∩ U := by rw [D.pair]; simp
lemma kmem : k ∈ N G z ∩ U := by rw [D.pair]; simp

lemma right {r s : Fin n} (hr : r ∈ N G z ∩ U) (hs : s ∈ N G z ∩ U) :
    ¬ G.Adj r s := fun rs => (D.out r hr).2 s ((memN G).mp (mem_inter.mp hs).1) rs

lemma afree : a ∈ freeSet G z := slot_free_local G D.zo (Subset.refl U) D.low D.hmem D.ax
lemma bfree : b ∈ freeSet G z := slot_free_local G D.zo (Subset.refl U) D.low D.hmem D.bx

lemma exhaust : freeSet G z = {a,b} := by
  symm
  apply eq_of_subset_of_card_le (insert_subset D.afree (singleton_subset_iff.mpr D.bfree))
  have hc : c G z a = 1 := by unfold c; rw [(mem_filter.mp D.ax).2,card_singleton]
  have limit := free_sperner G (d := 11) D.bad D.hd D.afree
  rw [hc] at limit
  simpa [D.ab] using limit

lemma row_out (vx : G.Adj v x) (hv : v ∈ N G z ∩ U) (xu : x ∈ U) :
    x ∈ U \ N G z :=
  mem_sdiff.mpr ⟨xu,fun hx => D.right hv (mem_inter.mpr ⟨hx,xu⟩) vx⟩

/-- Every remaining core neighbour x of h or k has exactly one other
witness w, necessarily exterior, and xw is a maximal edge. -/
lemma second_witness (vx : G.Adj v x) (hv : v ∈ N G z ∩ U)
    (xu : x ∈ U) (xa : x ≠ a) (xb : x ≠ b) :
    ∃ w ∈ N G z \ U, Bare G x w ∧ (N G z).filter (G.Adj x) = {v,w} := by
  have xo := D.row_out vx hv xu
  have notFree : x ∉ freeSet G z := by simp [D.exhaust,xa,xb]
  have ho : x ∈ outer G z := mem_filter.mpr ⟨mem_univ _,fun e => D.zo (e ▸ xu),
    fun zx => (mem_sdiff.mp xo).2 ((memN G).mpr zx)⟩
  have live : ∃ q, G.IsBigMaximalClique q ∧ q ⊆ insert x (N G z) :=
    not_not.mp (fun e => notFree (mem_filter.mpr ⟨ho,e⟩))
  obtain ⟨q,hq,inc⟩ := live
  have xq : x ∈ q := by
    obtain ⟨y,yq,ny⟩ := escapes_neighbor G z q hq
    rcases mem_insert.mp (inc yq) with e|h
    · exact e ▸ yq
    exact (ny ((memN G).mp h)).elim
  have pos : (q.erase x).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem xq]
    have := hq.2
    omega
  obtain ⟨w,hw⟩ := pos
  obtain ⟨wx,wq⟩ := mem_erase.mp hw
  have xw := hq.1.1 xq wq wx.symm
  have wn := (mem_insert.mp (inc wq)).resolve_left wx
  have vb := D.out v hv
  have only : ∀ y ∈ q, y ≠ x → y = w := by
    intro y yq yx
    by_contra yw
    have yn := (mem_insert.mp (inc yq)).resolve_left yx
    have wy := hq.1.1 wq yq (Ne.symm yw)
    have vw : v ≠ w := by
      rintro rfl
      exact vb.2 y ((memN G).mp yn) wy
    have vy : v ≠ y := by
      rintro rfl
      exact vb.2 w ((memN G).mp wn) wy.symm
    have T : ({v,w,y} : Finset (Fin n)) ⊆ (N G z).filter (G.Adj x) :=
      insert_subset (mem_filter.mpr ⟨(mem_inter.mp hv).1,vx.symm⟩)
        (insert_subset (mem_filter.mpr ⟨wn,xw⟩) (singleton_subset_iff.mpr
          (mem_filter.mpr ⟨yn,hq.1.1 xq yq yx.symm⟩)))
    have hi := (card_le_card T).trans (D.cap x xo)
    simp [vw,vy,(Ne.symm yw)] at hi
  have bare : Bare G x w := by
    refine ⟨xw,?_⟩
    intro y xy wy
    obtain ⟨c,cq,nyc⟩ := escapes_neighbor G y q hq
    by_cases cx : c = x
    · exact nyc (cx.symm ▸ xy.symm)
    exact nyc ((only c cq cx).symm ▸ wy.symm)
  have wu : w ∉ U := fun hu => D.low x xu w (mem_inter.mpr ⟨wn,hu⟩) bare
  have vw : v ≠ w := fun e => wu (e ▸ (mem_inter.mp hv).2)
  refine ⟨w,mem_sdiff.mpr ⟨wn,wu⟩,bare,?_⟩
  symm
  refine eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨(mem_inter.mp hv).1,vx.symm⟩)
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨wn,xw⟩))) ?_
  simpa [vw,c] using D.cap x xo

end Setup
end E151Next.Outside.EightColumns
#print axioms E151Next.Outside.EightColumns.Setup.second_witness

namespace E151Next.Outside.EightColumns
open E151Next.Outside.JointColumns
open SimpleGraph Finset E151Bounded HighSwap Labels OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}
    {z a b h k w x v : Fin n}

noncomputable def rows (U : Finset (Fin n)) (a b v : Fin n) :=
  (N G v ∩ U) \ {a,b}

noncomputable def col (U : Finset (Fin n)) (a b v w : Fin n) :=
  (rows G U a b v).filter (G.Adj w)

namespace Setup
variable {G} (D : Setup G U z h k a b)
include D

lemma reach (hv : v ∈ N G z ∩ U) (hx : x ∈ rows G U a b v) :
    x ∈ U \ N G z ∧
    ∃ w ∈ N G z \ U, Bare G x w ∧ (N G z).filter (G.Adj x) = {v,w} := by
  obtain ⟨xm,nab⟩ := mem_sdiff.mp hx
  obtain ⟨vx,xu⟩ := mem_inter.mp xm
  simp only [mem_insert,mem_singleton,not_or] at nab
  exact ⟨D.row_out ((memN G).mp vx) hv xu,
    D.second_witness ((memN G).mp vx) hv xu nab.1 nab.2⟩

lemma col_fact (hv : v ∈ N G z ∩ U) (hw : w ∈ N G z \ U)
    (hx : x ∈ col G U a b v w) :
    x ∈ U \ N G z ∧ Bare G x w ∧
    (∀ y ∈ (N G z).erase w, G.Adj x y → y = v) := by
  obtain ⟨xr,wx⟩ := mem_filter.mp hx
  obtain ⟨xo,r,hr,xr',eq⟩ := D.reach hv xr
  have rw' : w = r := by
    have mem := mem_filter.mpr ⟨(mem_sdiff.mp hw).1,wx.symm⟩
    rw [eq,mem_insert,mem_singleton] at mem
    exact mem.resolve_left (fun e => (mem_sdiff.mp hw).2 (e.symm ▸ (mem_inter.mp hv).2))
  subst r
  refine ⟨xo,xr',?_⟩
  intro y hy xy
  have mem := mem_filter.mpr ⟨mem_of_mem_erase hy,xy⟩
  rw [eq,mem_insert,mem_singleton] at mem
  exact mem.resolve_right (mem_erase.mp hy).1

lemma row_bound (hv : v ∈ N G z ∩ U) :
    (rows G U a b v).card ≤ ∑ w ∈ N G z \ U, (col G U a b v w).card := by
  refine le_trans (card_le_card (show rows G U a b v ⊆ (N G z \ U).biUnion (col G U a b v) from ?_)) card_biUnion_le
  intro x hx
  obtain ⟨w,hw,bare,_⟩ := (D.reach hv hx).2
  exact mem_biUnion.mpr ⟨w,hw,mem_filter.mpr ⟨hx,bare.1.symm⟩⟩

lemma k_misses (hw : w ∈ N G z \ U) (hx : x ∈ col G U a b k w) :
    ¬ G.Adj h x := by
  intro hxx
  have he : h ∈ (N G z).erase w := mem_erase.mpr
    ⟨fun e => (mem_sdiff.mp hw).2 (e ▸ (mem_inter.mp D.hmem).2),(mem_inter.mp D.hmem).1⟩
  exact D.hk ((D.col_fact D.kmem hw hx).2.2 h he hxx.symm)

lemma disjoint_cols (hw : w ∈ N G z \ U) :
    Disjoint (col G U a b h w) (col G U a b k w) := by
  apply Finset.disjoint_left.mpr
  intro x xh xk
  exact D.k_misses hw xk ((memN G).mp (mem_inter.mp (mem_sdiff.mp (mem_filter.mp xh).1).1).1)

lemma combined (hw : w ∈ N G z \ U)
    (hx : x ∈ col G U a b h w ∪ col G U a b k w) :
    x ∈ U \ N G z ∧ Bare G x w ∧
    (∀ y ∈ (N G z).erase w, G.Adj x y → y ∈ U) := by
  rcases mem_union.mp hx with hh|kk
  · obtain ⟨xo,br,eq⟩ := D.col_fact D.hmem hw hh
    exact ⟨xo,br,fun y hy xy => (eq y hy xy).symm ▸ (mem_inter.mp D.hmem).2⟩
  obtain ⟨xo,br,eq⟩ := D.col_fact D.kmem hw kk
  exact ⟨xo,br,fun y hy xy => (eq y hy xy).symm ▸ (mem_inter.mp D.kmem).2⟩

lemma block (hw : w ∈ N G z \ U) :
    Block G U ((N G z).erase w) (col G U a b h w ∪ col G U a b k w) := by
  refine ⟨fun x hx => (mem_sdiff.mp (D.combined hw hx).1).1,?_,?_,?_,
    fun x hx => (D.combined hw hx).2.2,neighbourhood G (erase_subset _ _)⟩
  · intro x hx y hy
    exact D.low x (mem_sdiff.mp (D.combined hw hx).1).1 y
      (mem_inter.mpr ⟨mem_of_mem_erase (mem_inter.mp hy).1,(mem_inter.mp hy).2⟩)
  · intro x hx y hy
    have le : (N G z).erase w ∩ U ⊆ N G z ∩ U := inter_subset_inter (erase_subset _ _) (Subset.refl U)
    exact D.right (le hx) (le hy)
  intro x hx y hy xy
  exact (D.combined hw hx).2.1.2 y xy (D.combined hw hy).2.1.1.symm

/-- All rows of a double column have to belong to h, unless the
column contains a row with a bare edge to a. The clean free row b
still forces at least one h-row in every double column. -/
lemma weighted (hw : w ∈ N G z \ U) :
    (col G U a b h w).card + 2 * (col G U a b k w).card ≤
      2 + ((col G U a b k w).filter (Bare G a)).card := by
  let P := col G U a b h w ∪ col G U a b k w
  let R := (N G z).erase w
  have bw : Block G U R P := D.block hw
  have dis : Disjoint P R := Finset.disjoint_left.mpr (fun x hx hr =>
    (mem_sdiff.mp (D.combined hw hx).1).2 (mem_of_mem_erase hr))
  have sr : R.card = 10 := by
    rw [show R = (N G z).erase w from rfl,card_erase_of_mem (mem_sdiff.mp hw).1,D.hd]
  have sp : P.card = (col G U a b h w).card + (col G U a b k w).card :=
    card_union_of_disjoint (D.disjoint_cols hw)
  have joint : (P ∪ R).card = P.card + 10 := by rw [card_union_of_disjoint dis,sr]
  have cap : P.card ≤ 2 := by
    by_contra! big
    obtain ⟨q,hq,inc⟩ := large_set G (d := 12) D.bad (P ∪ R) (by omega)
    exact block_safe G bw q hq inc
  by_cases sz : P.card = 2
  · have outside {x : Fin n} (hx : x ∈ P) : x ≠ a ∧ x ≠ b := by
      have go : ∀ v, x ∈ col G U a b v w → x ≠ a ∧ x ≠ b := by
        intro v h
        have ne := (mem_sdiff.mp (mem_filter.mp h).1).2
        simpa only [mem_insert,mem_singleton,not_or] using ne
      exact (mem_union.mp hx).elim (go h) (go k)
    have aout : a ∉ P ∪ R := by
      intro ha
      rcases mem_union.mp ha with p|r
      · exact (outside p).1 rfl
      exact (mem_sdiff.mp (mem_filter.mp D.ax).1).2 (mem_of_mem_erase r)
    have bout : b ∉ P ∪ R := by
      intro hb
      rcases mem_union.mp hb with p|r
      · exact (outside p).2 rfl
      exact (mem_sdiff.mp (mem_filter.mp D.bx).1).2 (mem_of_mem_erase r)
    have ab := free_adj G (d := 11) D.bad D.hd D.afree D.bfree D.ab
    have hu := (mem_inter.mp D.hmem).2
    obtain ⟨y,hy,hya,by',ay⟩ := forced G bw D.bad
      (by rw [card_insert_of_notMem bout]; omega)
      D.bc hu
      (fun _ r => slot_own G D.bx (mem_of_mem_erase r)) ab (slot_adj G D.ax)
    have yh := (mem_union.mp hy).resolve_right (fun e => D.k_misses hw e hya)
    have yh' := card_pos.mpr (show (col G U a b h w).Nonempty from ⟨y,yh⟩)
    by_cases paid : ((col G U a b k w).filter (Bare G a)).Nonempty
    · have le := card_pos.mpr paid
      omega
    let V := P ∪ (R ∩ U)
    have vu : V ⊆ U := union_subset bw.core inter_subset_right
    have bw' : Block G V R P := by
      refine ⟨subset_union_left,?_,?_,bw.left,?_,bw.safe⟩
      · intro x hx t ht
        exact bw.low x hx t (inter_subset_inter (Subset.refl _) vu ht)
      · intro x hx t ht
        exact bw.right x (inter_subset_inter (Subset.refl _) vu hx) t
          (inter_subset_inter (Subset.refl _) vu ht)
      intro x hx t ht xt
      exact mem_union_right _ (mem_inter.mpr ⟨ht,bw.cross x hx t ht xt⟩)
    have hv : h ∈ V := mem_union_right _ (mem_inter.mpr
      ⟨mem_erase.mpr ⟨fun e => (mem_sdiff.mp hw).2 (e ▸ hu),(mem_inter.mp D.hmem).1⟩,hu⟩)
    have clear : ∀ v ∈ V, ¬ Bare G a v := by
      intro v hv' br
      rcases mem_union.mp hv' with p|ru
      · rcases mem_union.mp p with ch|ck
        · have vh := ((memN G).mp
            (mem_inter.mp (mem_sdiff.mp (mem_filter.mp ch).1).1).1).symm
          exact br.2 h (slot_adj G D.ax) vh
        exact paid ⟨v,mem_filter.mpr ⟨ck,br⟩⟩
      exact D.low a (mem_sdiff.mp (mem_filter.mp D.ax).1).1 v
        (mem_inter.mpr ⟨mem_of_mem_erase (mem_inter.mp ru).1,(mem_inter.mp ru).2⟩) br
    obtain ⟨x,hx,hxa,ax,bx⟩ := forced G bw' D.bad
      (by rw [card_insert_of_notMem aout]; omega)
      clear hv
      (fun _ r => slot_own G D.ax (mem_of_mem_erase r)) ab.symm (slot_adj G D.bx)
    have xh := (mem_union.mp hx).resolve_right (fun e => D.k_misses hw e hxa)
    have two : 1 < (col G U a b h w).card :=
      one_lt_card_iff.mpr ⟨x,y,xh,yh,fun e => ay (e ▸ ax)⟩
    omega
  omega

theorem impossible : False := by
  have bound := sum_le_sum (s := N G z \ U) (fun _ hw => D.weighted hw)
  have rem : (N G z \ U).card = 9 := by
    rw [card_sdiff,D.hd,inter_comm U,D.pair]
    simp [D.hk]
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,rem] at bound
  let T := fun w => (col G U a b k w).filter (Bare G a)
  have charge : (∑ w ∈ N G z \ U, (T w).card) ≤ 2 := by
    have dis : Set.PairwiseDisjoint (↑(N G z \ U) : Set (Fin n)) T := by
      intro w hw r hr ne
      apply Finset.disjoint_left.mpr
      intro x xw xr
      have xw' := (mem_filter.mp xw).1
      have xr' := (mem_filter.mp xr).1
      have eq := (D.col_fact D.kmem hw xw').2.2 r
        (mem_erase.mpr ⟨ne.symm,(mem_sdiff.mp hr).1⟩) (mem_filter.mp xr').2.symm
      exact (mem_sdiff.mp hr).2 (eq.symm ▸ (mem_inter.mp D.kmem).2)
    rw [← card_biUnion dis]
    refine (card_le_card ?_).trans D.ac
    intro x hx
    obtain ⟨w,_,xw⟩ := mem_biUnion.mp hx
    obtain ⟨xc,xb⟩ := mem_filter.mp xw
    have xu := (mem_inter.mp (mem_sdiff.mp (mem_filter.mp xc).1).1).2
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr xb.1,xu⟩,xb⟩
  unfold T at charge
  have hcard : 5 ≤ (rows G U a b h).card := by
    unfold rows
    have first := D.first
    rw [card_sdiff,inter_comm ({a,b} : Finset (Fin n))]
    have inc := card_le_card (show (N G h ∩ U) ∩ {a,b} ⊆ ({a,b} : Finset (Fin n)) from inter_subset_right)
    have two : ({a,b} : Finset (Fin n)).card = 2 := by simp [D.ab]
    rw [two] at inc
    omega
  have kcard : 8 ≤ (rows G U a b k).card := by
    have eq : rows G U a b k = N G k ∩ U := by
      refine Finset.Subset.antisymm sdiff_subset ?_
      intro x hx
      have xk := ((memN G).mp (mem_inter.mp hx).1).symm
      apply mem_sdiff.mpr
      refine ⟨hx,?_⟩
      simp only [mem_insert,mem_singleton]
      rintro (e|e) <;> subst x
      · exact D.hk (slot_own G D.ax (mem_inter.mp D.kmem).1 xk).symm
      exact D.hk (slot_own G D.bx (mem_inter.mp D.kmem).1 xk).symm
    rw [eq]
    exact D.second
  have first := D.row_bound D.hmem
  have second := D.row_bound D.kmem
  omega

end Setup
end E151Next.Outside.EightColumns
#print axioms E151Next.Outside.EightColumns.Setup.block
#print axioms E151Next.Outside.EightColumns.Setup.impossible
