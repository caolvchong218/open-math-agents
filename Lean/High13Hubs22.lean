import High13Press22

namespace E151Next.NearFlow.Press22
open SimpleGraph Finset E151Bounded E151Bounded.Link11 OMA.R_Erdos151_erdos_151_R3
open scoped Classical
variable {n : ℕ} (E R : SimpleGraph (Fin n)) {S I A : Finset (Fin n)}

/-- A red-independent set misses a red-free maximal clique. A mixed
edge at every vertex rules out singleton maximal cliques. -/
private lemma missed (sub : R ≤ E) (blk : Blocked E R S)
    (mix : ∀ x ∈ S, Mixed E R S x) (inc : A ⊆ S)
    (ri : R.IsIndepSet (A : Set (Fin n))) :
    ∃ q ⊆ S \ A, 2 ≤ q.card ∧ E.IsClique (q : Set (Fin n)) ∧
      (∀ a ∈ q, ∀ b ∈ q, ¬ R.Adj a b) ∧
      ∀ x ∈ S, ∃ b ∈ q, ¬ E.Adj x b := by
  by_contra no
  apply blk
  refine ⟨A,inc,ri,?_⟩
  intro q ne mx
  by_contra! deny
  have avoids (x : Fin n) (hx : x ∈ S) : ∃ b ∈ q, ¬ E.Adj x b := by
    by_contra! all
    have more : E.IsClique (↑(insert x q) : Set (Fin n)) := by
      rw [coe_insert]
      exact mx.1.2.insert (fun y hy _ => all y hy)
    have xq := mx.2 ⟨insert_subset hx mx.1.1,more⟩ (subset_insert _ _) (mem_insert_self _ _)
    exact (all x xq).ne rfl
  refine no ⟨q,fun v hv => mem_sdiff.mpr ⟨mx.1.1 hv,deny.1 v hv⟩,?_,mx.1.2,deny.2,avoids⟩
  obtain ⟨x,xq⟩ := ne
  obtain ⟨y,ys,xy,_⟩ := mix x (mx.1.1 xq)
  obtain ⟨a,aq,na⟩ := avoids y ys
  exact one_lt_card_iff.mpr ⟨x,a,xq,aq,fun e => na (e ▸ (sub xy).symm)⟩

private lemma red_edge (sub : R ≤ E) (blk : Blocked E R S)
    (mix : ∀ x ∈ S, Mixed E R S x) (ind : E.IsIndepSet (I : Set (Fin n))) :
    ∃ a ∈ S \ I, ∃ b ∈ S \ I, R.Adj a b := by
  by_contra! no
  have clean : R.IsIndepSet (↑(S \ I) : Set (Fin n)) :=
    fun x hx y hy _ => no x hx y hy
  obtain ⟨q,qs,sz,cl,_⟩ := missed E R sub blk mix sdiff_subset clean
  have qi : q ⊆ I := by
    intro x hx
    obtain ⟨xs,xn⟩ := mem_sdiff.mp (qs hx)
    exact not_not.mp (fun e => xn (mem_sdiff.mpr ⟨xs,e⟩))
  obtain ⟨x,y,xq,yq,xy⟩ := one_lt_card_iff.mp sz
  exact ind (qi xq) (qi yq) xy (cl xq yq xy)


variable (G : SimpleGraph (Fin n)) {U H : Finset (Fin n)} {u : Fin n}

private theorem mixed_edges (le : E ≤ G) (no : ¬ HasHit E)
    (minimal : ∀ L, L < E → HasHit L)
    (inside : ∀ v ∈ U, 8 ≤ (N E v).card ∧ N E v ⊆ links G U v)
    (hu : u ∈ U) (size : (links G U u).card = 8)
    (sub : H ⊆ links G U u) (ind : G.IsIndepSet (↑H : Set (Fin n))) :
    ∃ x ∈ links G U u \ H, ∃ y ∈ links G U u \ H, G.Adj x y ∧
      ∃ v ∈ links G U u \ H, ∃ w ∈ links G U u \ H, G.Adj v w ∧ x ≠ v ∧ x ≠ w := by
  have ne : (N E u).Nonempty := card_pos.mp (by have := (inside u hu).1; omega)
  obtain ⟨F,subF,tf,blk⟩ := MinCore.blocked E no minimal ne
  obtain ⟨K,ks,bK,large,mix⟩ := mixed_core E F subF tf _ blk
  have eq := eq_of_subset_of_card_le (ks.trans (inside u hu).2) (size.le.trans large)
  subst K
  have ei : E.IsIndepSet (↑H : Set (Fin n)) := fun _ hx _ hy ne e => ind hx hy ne (le e)
  have ri : F.IsIndepSet (↑H : Set (Fin n)) := fun _ hx _ hy ne e => ei hx hy ne (subF e)
  obtain ⟨x,hx,y,hy,xy⟩ := red_edge E F subF bK mix ei
  obtain ⟨q,qs,sz,cl,free,_⟩ := missed E F subF bK mix sub ri
  obtain ⟨v,w,vq,wq,vw⟩ := one_lt_card_iff.mp sz
  have edge := le (cl vq wq vw)
  by_cases xq : x ∈ q
  · have yq : y ∉ q := fun h => free x xq y h xy
    exact ⟨y,hy,x,hx,le (subF xy.symm),v,qs vq,w,qs wq,edge,
      fun r => yq (r.symm ▸ vq),fun r => yq (r.symm ▸ wq)⟩
  exact ⟨x,hx,y,hy,le (subF xy),v,qs vq,w,qs wq,edge,
    fun r => xq (r.symm ▸ vq),fun r => xq (r.symm ▸ wq)⟩

theorem union_limit (le : E ≤ G) (no : ¬ HasHit E)
    (minimal : ∀ L, L < E → HasHit L)
    (inside : ∀ v ∈ U, 8 ≤ (N E v).card ∧ N E v ⊆ links G U v)
    (hu : u ∈ U) (size : (links G U u).card = 8)
    (sub : H ⊆ links G U u) (ind : G.IsIndepSet (↑H : Set (Fin n)))
    (subI : I ⊆ links G U u) (indI : G.IsIndepSet (↑I : Set (Fin n))) :
    (H ∪ I).card ≤ 7 := by
  by_contra! too
  have eq := eq_of_subset_of_card_le (union_subset sub subI) (size.le.trans too)
  obtain ⟨x,hx,y,hy,xy,_⟩ := mixed_edges E G le no minimal inside hu size sub ind
  have get (v : Fin n) (h : v ∈ links G U u \ H) : v ∈ I := by
    obtain ⟨m,o⟩ := mem_sdiff.mp h
    rw [← eq] at m
    exact (mem_union.mp m).resolve_left o
  exact indI (get x hx) (get y hy) xy.ne xy

lemma spokes_rev (U : Finset (Fin n)) (a h : Fin n) :
    spokes G U a h = spokes G U h a := by
  ext x
  simp only [spokes,mem_filter]
  exact and_congr_right' (by constructor <;> rintro ⟨ha,ah,m⟩ <;>
    exact ⟨ah,ha,fun _ x y => m _ y x⟩)

lemma spokes_disjoint {h k : Fin n} (hu : G.Adj h u) (hk : G.Adj h k) :
    Disjoint (spokes G U h u) (spokes G U k u) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨_,_,hx',_⟩ := mem_filter.mp hx
  obtain ⟨_,_,_,ex⟩ := mem_filter.mp hy
  exact ex h hk hu hx'

/-- At most two neighbours of an eight-link vertex can each
belong to four distinct maximal triangles with that vertex. -/
theorem two_hubs (le : E ≤ G) (no : ¬ HasHit E)
    (minimal : ∀ L, L < E → HasHit L)
    (inside : ∀ v ∈ U, 8 ≤ (N E v).card ∧ N E v ⊆ links G U v)
    (hu : u ∈ U) (size : (links G U u).card = 8)
    (sub : H ⊆ links G U u) (full : ∀ h ∈ H, 4 ≤ (spokes G U u h).card) :
    H.card ≤ 2 := by
  have adj (h : Fin n) (hh : h ∈ H) : G.Adj h u :=
    ((memN G).mp (links_sub G U u (sub hh))).symm
  have part (h : Fin n) (hh : h ∈ H) : spokes G U h u ⊆ links G U u :=
    spokes_link G (links_core G U u (sub hh)) (adj h hh)
  have many (h : Fin n) (hh : h ∈ H) : 4 ≤ (spokes G U h u).card := by
    rw [spokes_rev]; exact full h hh
  have ind : G.IsIndepSet (↑H : Set (Fin n)) := by
    intro h hh k kk _ hk
    have lim := union_limit E G le no minimal inside hu size
      (part h hh) (spokes_ind G U h u) (part k kk) (spokes_ind G U k u)
    rw [card_union_of_disjoint (spokes_disjoint G (adj h hh) hk)] at lim
    have := many h hh
    have := many k kk
    omega
  by_contra! big
  let J := links G U u \ H
  have cap : J.card ≤ 5 := by unfold J; rw [card_sdiff_of_subset sub]; omega
  obtain ⟨x,hx,y,hy,xy,v,hv,w,hw,vw,xv,xw⟩ := mixed_edges E G le no minimal inside hu size sub ind
  have toJ (h : Fin n) (hh : h ∈ H) : spokes G U h u ⊆ J := by
    intro z hz
    have hz' := (mem_filter.mp hz).2.2.1
    exact mem_sdiff.mpr ⟨part h hh hz,fun m => ind hh m hz'.ne hz'⟩
  have inall (h : Fin n) (hh : h ∈ H) : x ∈ spokes G U h u := by
    have small : (J \ spokes G U h u).card ≤ 1 := by
      rw [card_sdiff_of_subset (toJ h hh)]
      have := many h hh
      omega
    by_contra out
    have xm : x ∈ J \ spokes G U h u := mem_sdiff.mpr ⟨hx,out⟩
    have vin : v ∈ spokes G U h u := by
      by_contra f
      exact xv (card_le_one.mp small x xm v (mem_sdiff.mpr ⟨hv,f⟩))
    have win : w ∈ spokes G U h u := by
      by_contra f
      exact xw (card_le_one.mp small x xm w (mem_sdiff.mpr ⟨hw,f⟩))
    exact spokes_ind G U h u vin win vw.ne vw
  have ny (h : Fin n) (hh : h ∈ H) : ¬ G.Adj h y :=
    fun e => (mem_filter.mp (inall h hh)).2.2.2 y e.symm
      ((memN G).mp (links_sub G U u (mem_sdiff.mp hy).1)).symm xy.symm
  have yi : G.IsIndepSet (↑(insert y H) : Set (Fin n)) := by
    intro h hh k kk ne hk
    rcases mem_insert.mp hh with rfl|hh' <;> rcases mem_insert.mp kk with rfl|kk'
    · exact ne rfl
    · exact ny k kk' hk.symm
    · exact ny h hh' hk
    exact ind hh' kk' ne hk
  obtain ⟨h,hh⟩ := card_pos.mp (show 0 < H.card by omega)
  have cover := union_limit E G le no minimal inside hu size
    (insert_subset (mem_sdiff.mp hy).1 sub) yi (part h hh) (spokes_ind G U h u)
  have dis : Disjoint (insert y H) (spokes G U h u) := by
    apply Finset.disjoint_left.mpr
    intro x hx xt
    rcases mem_insert.mp hx with rfl|h'
    · exact ny h hh (mem_filter.mp xt).2.2.1
    exact (mem_sdiff.mp (toJ h hh xt)).2 h'
  rw [card_union_of_disjoint dis,card_insert_of_notMem (mem_sdiff.mp hy).2] at cover
  have := many h hh
  omega

end E151Next.NearFlow.Press22
#print axioms E151Next.NearFlow.Press22.two_hubs
