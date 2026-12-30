import High14Upper75Greedy
import High13OutsideFour

namespace E151Next.Outside.Flexible14
open E151Next.Outside.JointColumns
open SimpleGraph Finset E151Bounded HighSwap Labels OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}
    {z a b h k w x v : Fin n}

/-- The second exceptional row is optional. The proof permits b = a. -/
structure Setup (U : Finset (Fin n)) (z h k a b : Fin n) : Prop where
  bad : ¬ G.cliqueTransversalNumber ≤ n - 14
  zo : z ∉ U
  low : ∀ x ∈ U, ∀ y ∈ N G z ∩ U, ¬ Bare G x y
  hd : (N G z).card = 12
  pair : N G z ∩ U = {h,k}
  hk : h ≠ k
  out : ∀ v ∈ N G z ∩ U, Bare G z v
  ax : a ∈ slot G U z h
  cover : ∀ x ∈ U, x ∈ freeSet G z → x = a ∨ x = b
  cap : ∀ x ∈ U \ N G z, c G z x ≤ 2

namespace Setup

variable {G} (D : Setup G U z h k a b)
include D

lemma hmem : h ∈ N G z ∩ U := by rw [D.pair]; simp
lemma kmem : k ∈ N G z ∩ U := by rw [D.pair]; simp

lemma right {r s : Fin n} (hr : r ∈ N G z ∩ U) (hs : s ∈ N G z ∩ U) :
    ¬ G.Adj r s := fun rs => (D.out r hr).2 s ((memN G).mp (mem_inter.mp hs).1) rs

lemma afree : a ∈ freeSet G z := slot_free_local G D.zo (Subset.refl U) D.low D.hmem D.ax
lemma row_out (vx : G.Adj v x) (hv : v ∈ N G z ∩ U) (xu : x ∈ U) :
    x ∈ U \ N G z :=
  mem_sdiff.mpr ⟨xu,fun hx => D.right hv (mem_inter.mpr ⟨hx,xu⟩) vx⟩

/-- Every remaining core neighbour x of h or k has exactly one other
witness w, necessarily exterior, and xw is a maximal edge. -/
lemma second_witness (vx : G.Adj v x) (hv : v ∈ N G z ∩ U)
    (xu : x ∈ U) (xa : x ≠ a) (xb : x ≠ b) :
    ∃ w ∈ N G z \ U, Bare G x w ∧ (N G z).filter (G.Adj x) = {v,w} := by
  have xo := D.row_out vx hv xu
  have notFree : x ∉ freeSet G z := fun f => (D.cover x xu f).elim xa xb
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
end E151Next.Outside.Flexible14
#print axioms E151Next.Outside.Flexible14.Setup.second_witness

namespace E151Next.Outside.Flexible14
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
    (bad : ¬ G.cliqueTransversalNumber ≤ n - 14)
    (big : 14 ≤ (insert a (P ∪ R)).card)
    (clean : ¬ Bare G a h) (unique : ∀ v ∈ R, G.Adj a v → v = h) :
    ∃ y ∈ P, prize G a h y := by
  obtain ⟨q,hq,sub⟩ := large_set G (d := 13) bad _ big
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
  have sr : R.card = 11 := by
    rw [show R = (N G z).erase w from rfl,card_erase_of_mem (mem_sdiff.mp hw).1,D.hd]
  have sp : P.card = (col G U a b h w).card + (col G U a b k w).card :=
    card_union_of_disjoint (D.disjoint_cols hw)
  have joint : (P ∪ R).card = P.card + 11 := by rw [card_union_of_disjoint dis,sr]
  have cap : P.card ≤ 2 := by
    by_contra! big
    obtain ⟨q,hq,inc⟩ := large_set G (d := 13) D.bad (P ∪ R) (by omega)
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
    (rows G U a b h).card + (rows G U a b k).card ≤ 10 + (winners G U a b h k).card := by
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
  have sz : W.card = 10 := by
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
end E151Next.Outside.Flexible14
#print axioms E151Next.Outside.Flexible14.Setup.tally

namespace E151Next.Outside.Flexible14
open E151Next.Outside.JointColumns
open SimpleGraph Finset E151Bounded HighSwap Labels OMA.R_Erdos151_erdos_151_R3
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}
    {z a b h k w x v : Fin n}

namespace Setup
variable {G} (D : Setup G U z h k a b) (bs : b ∈ slot G U z h) (ab : a ≠ b)
include D bs ab

/-- Remove both the shared label and one exterior witness.
The selected rows and the remaining neighbourhood cannot interact. -/
lemma only_one (hw : w ∈ N G z \ U) : (col G U a b h w).card ≤ 1 := by
  let C := col G U a b h w
  let P := insert a (insert b C)
  let R := ((N G z).erase w).erase h
  have hm := D.hmem
  have pos : h ∈ (N G z).erase w := mem_erase.mpr
    ⟨fun e => (mem_sdiff.mp hw).2 (e ▸ (mem_inter.mp hm).2),(mem_inter.mp hm).1⟩
  have nr : R.card = 10 := by
    unfold R
    rw [card_erase_of_mem pos,card_erase_of_mem (mem_sdiff.mp hw).1,D.hd]
  have ps (x : Fin n) (hx : x ∈ P) :
      x ∉ N G z ∧ G.Adj h x ∧ ∀ y ∈ (N G z).erase w, G.Adj x y → y = h := by
    rcases mem_insert.mp hx with rfl|hx
    · exact ⟨(mem_sdiff.mp (mem_filter.mp D.ax).1).2,(slot_adj G D.ax).symm,
        fun _ hy => slot_own G D.ax (mem_of_mem_erase hy)⟩
    rcases mem_insert.mp hx with rfl|hx
    · exact ⟨(mem_sdiff.mp (mem_filter.mp bs).1).2,(slot_adj G bs).symm,
        fun _ hy => slot_own G bs (mem_of_mem_erase hy)⟩
    have info := D.col_fact hm hw hx
    exact ⟨(mem_sdiff.mp info.1).2,
      (memN G).mp (mem_inter.mp (mem_sdiff.mp (mem_filter.mp hx).1).1).1,info.2.2⟩
  have dis : Disjoint P R := Finset.disjoint_left.mpr fun x xp xr =>
    (ps x xp).1 (mem_of_mem_erase (mem_of_mem_erase xr))
  have rs : R ⊆ N G z := (erase_subset _ _).trans (erase_subset _ _)
  have ac : a ∉ C := fun hx => (mem_sdiff.mp (mem_filter.mp hx).1).2 (by simp)
  have bc : b ∉ C := fun hx => (mem_sdiff.mp (mem_filter.mp hx).1).2 (by simp)
  have size : (P ∪ R).card = C.card + 12 := by
    rw [card_union_of_disjoint dis,nr]
    unfold P
    rw [card_insert_of_notMem (by simp [ab,ac]),card_insert_of_notMem bc]
  by_contra! many
  obtain ⟨q,hq,inc⟩ := large_set G (d := 13) D.bad (P ∪ R) (by unfold C at size; omega)
  obtain ⟨x,xq,zx⟩ := escapes_neighbor G z q hq
  obtain ⟨y,yq,hy⟩ := escapes_neighbor G h q hq
  have xp := (mem_union.mp (inc xq)).resolve_right fun xr => zx ((memN G).mp (rs xr))
  have yr := (mem_union.mp (inc yq)).resolve_left fun yp => hy (ps y yp).2.1
  have ne : x ≠ y := fun e => (ps x xp).1 (e.symm ▸ rs yr)
  exact (mem_erase.mp yr).1 ((ps x xp).2.2 y (mem_erase.mp yr).2 (hq.1.1 xq yq ne))

noncomputable def debits (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (a b h k : Fin n) :=
  (rows G U a b h ∪ rows G U a b k).filter (fun x => Bare G a x ∨ Bare G b x)

lemma costly_column (hw : w ∈ N G z \ U) :
    (col G U a b h w).card + (col G U a b k w).card ≤
      1 + ((debits G U a b h k).filter (G.Adj w)).card := by
  let P := col G U a b h w ∪ col G U a b k w
  let R := (N G z).erase w
  have bw : Block G U R P := D.block hw
  have dis : Disjoint P R := Finset.disjoint_left.mpr (fun x hx hr =>
    (mem_sdiff.mp (D.combined hw hx).1).2 (mem_of_mem_erase hr))
  have sr : R.card = 11 := by
    rw [show R = (N G z).erase w from rfl,card_erase_of_mem (mem_sdiff.mp hw).1,D.hd]
  have sp : P.card = (col G U a b h w).card + (col G U a b k w).card :=
    card_union_of_disjoint (D.disjoint_cols hw)
  have joint : (P ∪ R).card = P.card + 11 := by rw [card_union_of_disjoint dis,sr]
  have cap : P.card ≤ 2 := by
    by_contra! big
    obtain ⟨q,hq,inc⟩ := large_set G (d := 13) D.bad (P ∪ R) (by omega)
    exact block_safe G bw q hq inc
  by_contra! bad
  have no : ((debits G U a b h k).filter (G.Adj w)).card = 0 := by omega
  have swap : Setup G U z h k b a := ⟨D.bad,D.zo,D.low,D.hd,D.pair,D.hk,D.out,bs,
    fun x hx xf => (D.cover x hx xf).symm,D.cap⟩
  have left := D.column hw
  have right := swap.column hw
  simp only [col,rows,winners,pair_comm b a] at right
  change (col G U a b h w).card + (col G U a b k w).card ≤ 1 +
    (((rows G U a b h ∪ rows G U a b k).filter (prize G b h)).filter (G.Adj w)).card at right
  have claim (u : Fin n) (opt : u = a ∨ u = b)
      (many : 0 < (((rows G U a b h ∪ rows G U a b k).filter (prize G u h)).filter (G.Adj w)).card) :
      ∃ x ∈ col G U a b h w, G.Adj u x ∧ ∀ y, G.Adj y u → G.Adj y h → ¬ G.Adj y x := by
    obtain ⟨x,xm⟩ := card_pos.mp many
    obtain ⟨xr,wx⟩ := mem_filter.mp xm
    obtain ⟨r,pr⟩ := mem_filter.mp xr
    rcases pr with bare|⟨hxx,ux,priv⟩
    · have hit : Bare G a x ∨ Bare G b x := by
        rcases opt with rfl|rfl
        · exact .inl bare
        exact .inr bare
      have pos : 0 < ((debits G U a b h k).filter (G.Adj w)).card :=
        card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨r,hit⟩,wx⟩⟩
      omega
    have rh := (mem_union.mp r).resolve_right fun rk => D.k_misses hw (mem_filter.mpr ⟨rk,wx⟩) hxx
    exact ⟨x,mem_filter.mpr ⟨rh,wx⟩,ux,priv⟩
  unfold winners at left
  obtain ⟨x,cx,_,ex⟩ := claim a (Or.inl rfl) (by omega)
  obtain ⟨y,cy,byx,_⟩ := claim b (Or.inr rfl) (by omega)
  obtain rfl := card_le_one.mp (D.only_one bs ab hw) x cx y cy
  have ba := (free_adj G (d := 12) D.bad D.hd D.afree swap.afree ab).symm
  exact ex b ba (slot_adj G bs) byx

theorem double_tally :
    (rows G U a b h).card + (rows G U a b k).card ≤ 10 + (debits G U a b h k).card := by
  let F := debits G U a b h k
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
  have sz : W.card = 10 := by
    unfold W
    rw [card_sdiff,D.hd,inter_comm U,D.pair]
    simp [D.hk]
  have pay := sum_le_sum each
  rw [sum_const,smul_eq_mul,mul_one] at pay
  have cols := sum_le_sum (s := W) (fun _ hw => D.costly_column bs ab hw)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,sz] at cols
  have first := D.row_bound D.hmem
  have second := D.row_bound D.kmem
  unfold F W at flip
  unfold F W at pay
  unfold W at cols
  omega


end Setup
end E151Next.Outside.Flexible14
#print axioms E151Next.Outside.Flexible14.Setup.double_tally


namespace E151Next.Frontier14.Slope.Pair
open E151Next.NearFlow (bareCore cross spill rough)
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Flexible14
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
    (N G h ∩ W).card + (N G k ∩ W).card ≤ 12 + (Setup.debits G W a b h k).card := by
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

theorem paired (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 12)
    (ht : (N G z ∩ U).card = 2) (p : cross G U z = 0)
    (aa : a ∈ active G U z) (ba' : b ∈ active G U z) (ab : a ≠ b) :
    (1 ≤ bareCore G U a ∧ 1 ≤ bareCore G U b) ∨
    4 ≤ bareCore G U a + bareCore G U b + rough G U z + 2 * spill G U z := by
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
      have top := free_sperner G (d := 12) D.fail hd af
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
    obtain ⟨q,hq,sub,aq,bq⟩ := free_clique G (d := 12) D.fail hd af bf ab
    obtain ⟨u,uq,ua,ub⟩ := extra_vertex G hq aq bq ab nope
    have un := (mem_insert.mp ((mem_insert.mp (sub uq)).resolve_left ua)).resolve_left ub
    exact same ((slot_own G aslot un (hq.1.1 aq uq ua.symm)).symm.trans
      (slot_own G bslot un (hq.1.1 bq uq ub.symm)))
  exact ⟨card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr bare.1,
    (mem_sdiff.mp bm).1⟩,bare⟩⟩,card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_inter.mpr
    ⟨(memN G).mpr bare.1.symm,(mem_sdiff.mp am).1⟩,bare_reverse G bare⟩⟩⟩

end E151Next.Frontier14.Slope.Pair
#print axioms E151Next.Frontier14.Slope.Pair.paired
