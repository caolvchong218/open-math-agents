import High14BranchTwoHub
namespace E151Next.Frontier14.Slope.TwoHub
open SimpleGraph Finset E151Bounded E151Bounded.Link11 OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.HighSwap
open E151Next.NearFlow.Press22 (spokes spokes_ind)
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


variable (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {a h k : Fin n}

lemma fork (W : NearFlow.Witness22 G U) (au : a ∈ U) 
    (cover : ∀ x ∈ links G U a, x = h ∨ x = k ∨ good G a h k x) :
    ∃ x ∈ links G U a, ∃ y ∈ links G U a, x ≠ y ∧
      G.Adj h x ∧ G.Adj k x ∧ G.Adj h y ∧ G.Adj k y := by
  obtain ⟨E,le,no,mini,inside⟩ := W.minimal
  have sz := (inside a au).1
  have ne : (N E a).Nonempty := card_pos.mp (by omega)
  obtain ⟨F,subF,tf,blk⟩ := MinCore.blocked E no mini ne
  obtain ⟨K,ks,bK,_,mix⟩ := mixed_core E F subF tf _ blk
  have inc : K ⊆ links G U a := ks.trans (inside a au).2
  have parts {x : Fin n} (hx : x ∈ K) (xh : x ≠ h) (xk : x ≠ k) :
      x ∈ spokes G U a h ∨ x ∈ spokes G U a k := by
    have xl := inc hx
    have nb : ¬ Bare G a x := by
      obtain ⟨w,hw,xw⟩ := (mem_filter.mp xl).2
      exact fun b => b.2 w (mem_filter.mp hw).2 xw
    have xu := links_core G U a xl
    rcases ((cover x xl).resolve_left xh).resolve_left xk with A|B
    · exact .inl (mem_filter.mpr ⟨xu,A.resolve_left nb⟩)
    exact .inr (mem_filter.mpr ⟨xu,B.resolve_left nb⟩)
  let I := K.filter fun x => x ≠ h ∧ ¬ G.Adj k x
  have ik : I ⊆ K := filter_subset _ _
  have classify {x : Fin n} (hx : x ∈ I) : x = k ∨ x ∈ spokes G U a h := by
    obtain ⟨xK,xh,nx⟩ := mem_filter.mp hx
    by_cases eq : x = k
    · exact .inl eq
    exact .inr ((parts xK xh eq).resolve_right fun m => nx (mem_filter.mp m).2.1)
  have ind : E.IsIndepSet (↑I : Set (Fin n)) := by
    intro x hx y hy xy e
    have g := le e
    rcases classify hx with rfl|xH
    · exact (mem_filter.mp hy).2.2 g
    rcases classify hy with rfl|yH
    · exact (mem_filter.mp hx).2.2 g.symm
    exact spokes_ind G U a h xH yH xy g
  have side {x : Fin n} (xj : x ∈ K \ I) (xh : x ≠ h) : G.Adj k x :=
    Classical.byContradiction fun m => (mem_sdiff.mp xj).2 (mem_filter.mpr ⟨(mem_sdiff.mp xj).1,xh,m⟩)
  have rule {x y : Fin n} (xj : x ∈ K \ I) (yj : y ∈ K \ I) (xy : E.Adj x y) :
      x = h ∨ y = h := by
    by_contra! bad
    have kx := side xj bad.1
    have ky := side yj bad.2
    have xx := (mem_sdiff.mp xj).1
    have yy := (mem_sdiff.mp yj).1
    have ax := (memN G).mp (links_sub G U a (inc xx))
    have ay := (memN G).mp (links_sub G U a (inc yy))
    rcases parts xx bad.1 kx.ne.symm with xH|xK
    · rcases parts yy bad.2 ky.ne.symm with yH|yK
      · exact spokes_ind G U a h xH yH xy.ne (le xy)
      exact (mem_filter.mp yK).2.2.2 x ax.symm kx.symm (le xy)
    exact (mem_filter.mp xK).2.2.2 y ay.symm ky.symm (le xy).symm
  obtain ⟨u,uj,v,vj,uv⟩ := red_edge E F subF bK mix ind
  obtain ⟨x,xj,hx⟩ : ∃ x ∈ K \ I, F.Adj h x := by
    rcases rule uj vj (subF uv) with rfl|rfl
    · exact ⟨v,vj,uv⟩
    exact ⟨u,uj,uv.symm⟩
  obtain ⟨q,qs,big,cl,noRed,_⟩ := missed E F subF bK mix ik
    (fun _ hx _ hy xy e => ind hx hy xy (subF e))
  obtain ⟨r,s,rq,sq,rs⟩ := one_lt_card_iff.mp big
  have e := cl rq sq rs
  obtain ⟨y,yj,hy,ny⟩ : ∃ y ∈ K \ I, E.Adj h y ∧ ¬ F.Adj h y := by
    rcases rule (qs rq) (qs sq) e with rfl|rfl
    · exact ⟨s,qs sq,e,noRed r rq s sq⟩
    exact ⟨r,qs rq,e.symm,noRed s sq r rq⟩
  exact ⟨x,inc (mem_sdiff.mp xj).1,y,inc (mem_sdiff.mp yj).1,
    fun eq => ny (eq ▸ hx),le (subF hx),side xj hx.ne.symm,le hy,side yj hy.ne.symm⟩

end E151Next.Frontier14.Slope.TwoHub
#print axioms E151Next.Frontier14.Slope.TwoHub.fork
