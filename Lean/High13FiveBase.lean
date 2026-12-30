import High13OutsideFour

namespace E151Next.Outside.FiveColumns
open E151Next.Outside.JointColumns
open SimpleGraph Finset E151Bounded HighSwap Labels OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}
    {z a b h k w x v : Fin n}

/-- The two free rows need not have the same number of witnesses. -/
structure Setup (U : Finset (Fin n)) (z h k a b : Fin n) : Prop where
  bad : ¬ G.cliqueTransversalNumber ≤ n - 13
  zo : z ∉ U
  low : ∀ x ∈ U, ∀ y ∈ N G z ∩ U, ¬ Bare G x y
  hd : (N G z).card = 11
  pair : N G z ∩ U = {h,k}
  hk : h ≠ k
  out : ∀ v ∈ N G z ∩ U, Bare G z v
  ax : a ∈ slot G U z h
  bx : b ∈ U \ N G z
  bf : b ∈ freeSet G z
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
lemma bfree : b ∈ freeSet G z := D.bf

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
end E151Next.Outside.FiveColumns
#print axioms E151Next.Outside.FiveColumns.Setup.second_witness

namespace E151Next.Outside.FiveColumns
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


end Setup

def prize (a h x : Fin n) : Prop :=
  Bare G a x ∨ (G.Adj h x ∧ G.Adj a x ∧ ∀ y, G.Adj y a → G.Adj y h → ¬ G.Adj y x)

noncomputable def winners (U : Finset (Fin n)) (a b h k : Fin n) :=
  (rows G U a b h ∪ rows G U a b k).filter (prize G a h)

private lemma another {q : Finset (Fin n)} (hq : G.IsBigMaximalClique q)
    {x : Fin n} (xq : x ∈ q) : ∃ y ∈ q, G.Adj x y := by
  have pos : (q.erase x).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem xq]
    have := hq.2
    omega
  obtain ⟨y,hy⟩ := pos
  obtain ⟨yx,yq⟩ := mem_erase.mp hy
  exact ⟨y,yq,hq.1.1 xq yq yx.symm⟩

private lemma third {q : Finset (Fin n)} (hq : G.IsBigMaximalClique q)
    {x y : Fin n} (xq : x ∈ q) (yq : y ∈ q) (xy : G.Adj x y) (bare : ¬ Bare G x y) :
    ∃ v ∈ q, G.Adj x v ∧ G.Adj y v := by
  have ex : ∃ u, G.Adj x u ∧ G.Adj y u := by
    by_contra e
    exact bare ⟨xy,fun u xu yu => e ⟨u,xu,yu⟩⟩
  obtain ⟨u,xu,yu⟩ := ex
  obtain ⟨v,vq,nuv⟩ := escapes_neighbor G u q hq
  exact ⟨v,vq,hq.1.1 xq vq (by rintro rfl; exact nuv xu.symm),
    hq.1.1 yq vq (by rintro rfl; exact nuv yu.symm)⟩


private lemma earn {R P : Finset (Fin n)} (D : Block G U R P)
    (bad : ¬ G.cliqueTransversalNumber ≤ n - 13)
    (big : 13 ≤ (insert a (P ∪ R)).card)
    (clean : ¬ Bare G a h) (unique : ∀ v ∈ R, G.Adj a v → v = h) :
    ∃ y ∈ P, prize G a h y := by
  obtain ⟨q,hq,sub⟩ := large_set G (d := 12) bad _ big
  have aq : a ∈ q := by
    by_contra na
    exact block_safe G D q hq (fun x hx =>
      (mem_insert.mp (sub hx)).resolve_left (fun e => na (e ▸ hx)))
  have part {x : Fin n} (xq : x ∈ q) (ax : G.Adj a x) : x ∈ P ∨ x = h :=
    ((mem_union.mp ((mem_insert.mp (sub xq)).resolve_left ax.ne.symm))).imp_right
      (fun h => unique x h ax)
  obtain ⟨x,xq,ax⟩ := another G hq aq

  have clear : ¬ Bare G a x ∨ ∃ y ∈ P, prize G a h y := by
    by_cases br : Bare G a x
    · rcases part xq ax with xp|xh
      · exact .inr ⟨x,xp,.inl br⟩
      exact (clean (xh ▸ br)).elim
    exact .inl br
  rcases clear with good|done
  case inr => exact done
  obtain ⟨v,vq,av,xv⟩ := third G hq aq xq ax good
  have ex : ∃ y ∈ q, y ∈ P ∧ G.Adj h y ∧ G.Adj a y := by
    rcases part xq ax with xp|xh <;> rcases part vq av with vp|vh
    · exact (D.left x xp v vp xv).elim
    · exact ⟨x,xq,xp,vh ▸ xv.symm,ax⟩
    · exact ⟨v,vq,vp,xh ▸ xv,av⟩
    · exact (xv.ne (xh.trans vh.symm)).elim
  obtain ⟨y,yq,yp,hy,ay⟩ := ex

  refine ⟨y,yp,.inr ⟨hy,ay,?_⟩⟩
  intro t ta th ty
  obtain ⟨c,cq,nbc⟩ := escapes_neighbor G t q hq
  by_cases ca : c = a
  · subst c
    exact nbc ta
  rcases part cq (hq.1.1 aq cq (Ne.symm ca)) with cp|ch
  · have cy : c = y := by
      by_contra n
      exact D.left c cp y yp (hq.1.1 cq yq n)
    exact nbc (cy.symm ▸ ty)
  exact nbc (ch.symm ▸ th)

namespace Setup
variable {G} (D : Setup G U z h k a b)
include D
lemma column (hw : w ∈ N G z \ U) :
    (col G U a b h w).card + (col G U a b k w).card ≤
      1 + ((winners G U a b h k).filter (G.Adj w)).card := by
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

    obtain ⟨x,xp,p⟩ := earn G bw D.bad (by rw [card_insert_of_notMem aout]; omega)
      (D.low a (mem_sdiff.mp (mem_filter.mp D.ax).1).1 h D.hmem)
      (fun _ r => slot_own G D.ax (mem_of_mem_erase r))
    have xr : x ∈ rows G U a b h ∪ rows G U a b k := by
      rcases mem_union.mp xp with l|r
      · exact mem_union_left _ (mem_filter.mp l).1
      exact mem_union_right _ (mem_filter.mp r).1
    have pos : 0 < ((winners G U a b h k).filter (G.Adj w)).card :=
      card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨xr,p⟩,(D.combined hw xp).2.1.1.symm⟩⟩
    omega
  omega

theorem tally :
    (rows G U a b h).card + (rows G U a b k).card ≤ 9 + (winners G U a b h k).card := by
  let F := winners G U a b h k
  let W := N G z \ U
  have each (x : Fin n) (hx : x ∈ F) : (W.filter (G.Adj x)).card ≤ 1 := by
    have r : ∃ v ∈ N G z ∩ U, x ∈ rows G U a b v := by
      rcases mem_union.mp (mem_filter.mp hx).1 with l|r
      · exact ⟨h,D.hmem,l⟩
      exact ⟨k,D.kmem,r⟩
    obtain ⟨v,hv,xv⟩ := r
    obtain ⟨w,hw,_,eq⟩ := (D.reach hv xv).2
    apply card_le_one.mpr
    have only (u : Fin n) (hu : u ∈ W.filter (G.Adj x)) : u = w := by
      obtain ⟨um,xu⟩ := mem_filter.mp hu
      have m := mem_filter.mpr ⟨(mem_sdiff.mp um).1,xu⟩
      rw [eq,mem_insert,mem_singleton] at m
      exact m.resolve_left fun e => (mem_sdiff.mp um).2 (e.symm ▸ (mem_inter.mp hv).2)
    exact fun u hu y hy => (only u hu).trans (only y hy).symm
  have flip : (∑ w ∈ W, (F.filter (G.Adj w)).card) = ∑ x ∈ F, (W.filter (G.Adj x)).card := by
    simp only [card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [G.adj_comm]
  have sz : W.card = 9 := by
    unfold W
    rw [card_sdiff,D.hd,inter_comm U,D.pair]
    simp [D.hk]
  have pay := sum_le_sum each
  rw [sum_const,smul_eq_mul,mul_one] at pay
  have cols := sum_le_sum (s := W) (fun _ hw => D.column hw)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,sz] at cols
  have first := D.row_bound D.hmem
  have second := D.row_bound D.kmem
  unfold F W at flip
  unfold F W at pay
  unfold W at cols
  omega

end Setup
end E151Next.Outside.FiveColumns
#print axioms E151Next.Outside.FiveColumns.Setup.tally
