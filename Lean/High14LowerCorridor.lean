import High13Hot22
import High13Spokes22
namespace E151Next.Frontier14.Slope.Corridor
open SimpleGraph Finset E151Bounded E151Bounded.Link11 OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap
open scoped Classical
variable {n : ℕ} (E R : SimpleGraph (Fin n)) {S A L : Finset (Fin n)}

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


/-- An obstruction cannot fit a two-vertex path linked to two
opposite poles and a star with only three leaves. -/
structure Bars (S L : Finset (Fin n)) (a b p q k : Fin n) : Prop where
  sub : R ≤ E
  tf : R.CliqueFree 3
  blk : Blocked E R S
  mix : ∀ x ∈ S, Mixed E R S x
  am : a ∈ S
  bm : b ∈ S
  pm : p ∈ S
  qm : q ∈ S
  km : k ∈ S
  ls : L ⊆ S
  cover : ∀ i ∈ S, i = a ∨ i = b ∨ i = p ∨ i = q ∨ i = k ∨ i ∈ L
  ind : ∀ i ∈ L, ∀ j ∈ L, ¬ E.Adj i j
  ax : ∀ i ∈ L, ¬ E.Adj a i
  bx : ∀ i ∈ L, ¬ E.Adj b i
  aq : ¬ E.Adj a q
  bp : ¬ E.Adj b p
  ak : ¬ E.Adj a k
  bk : ¬ E.Adj b k
  pk : ¬ E.Adj p k
  qk : ¬ E.Adj q k

variable {E R} {a b p q k : Fin n} (T : Bars E R S L a b p q k)
include T

lemma Bars.symm : Bars E R S L b a q p k :=
  ⟨T.sub,T.tf,T.blk,T.mix,T.bm,T.am,T.qm,T.pm,T.km,T.ls,
    fun i m => by have := T.cover i m; tauto,
    T.ind,T.bx,T.ax,T.bp,T.aq,T.bk,T.ak,T.qk,T.pk⟩

/-- Missing the independent set forces an actual blue edge. If its
remaining vertices cannot form a triangle, the edge is maximal. -/
private lemma extract {A : Finset (Fin n)}
    (sub : A ⊆ S) (ind : R.IsIndepSet (A : Set (Fin n)))
    (thin : ∀ i ∈ S, i ∉ A → ∀ j ∈ S, j ∉ A → ∀ l ∈ S, l ∉ A →
      E.Adj i j → E.Adj i l → ¬ E.Adj j l) :
    ∃ i ∈ S, i ∉ A ∧ ∃ j ∈ S, j ∉ A ∧ E.Adj i j ∧ ¬R.Adj i j ∧
      ∀ l ∈ S, E.Adj i l → ¬ E.Adj j l := by
  obtain ⟨Q,qs,size,cl,no,esc⟩ := missed E R T.sub T.blk T.mix sub ind
  obtain ⟨i,j,iq,jq,ij⟩ := one_lt_card_iff.mp size
  obtain ⟨im,ia⟩ := mem_sdiff.mp (qs iq)
  obtain ⟨jm,ja⟩ := mem_sdiff.mp (qs jq)
  have e := cl iq jq ij
  refine ⟨i,im,ia,j,jm,ja,e,no i iq j jq,?_⟩
  intro l lm il jl
  obtain ⟨r,rq,n⟩ := esc l lm
  have ir : i ≠ r := fun eq => n (eq ▸ il.symm)
  have jr : j ≠ r := fun eq => n (eq ▸ jl.symm)
  obtain ⟨rm,ra⟩ := mem_sdiff.mp (qs rq)
  exact thin _ im ia _ jm ja _ rm ra e (cl iq rq ir) (cl jq rq jr)

private lemma bridge :
    E.Adj p q ∧ ∀ i ∈ L, R.Adj p i → ¬R.Adj q i := by
  by_cases ab : R.Adj a b
  · let A : Finset (Fin n) := {p,q,k}
    have pq : R.Adj p q := by
      by_contra miss
      have sub : A ⊆ S := insert_subset T.pm (insert_subset T.qm (singleton_subset_iff.mpr T.km))
      have ind : R.IsIndepSet (A : Set (Fin n)) := by
        intro i im j jm _ e
        simp only [mem_coe,A,mem_insert,mem_singleton] at im jm
        rcases im with rfl|rfl|rfl <;> rcases jm with rfl|rfl|rfl <;>
          first | exact e.ne rfl | exact miss e | exact miss e.symm |
            exact T.pk (T.sub e) | exact T.pk (T.sub e.symm) |
            exact T.qk (T.sub e) | exact T.qk (T.sub e.symm)
      obtain ⟨Q,qs,sz,cl,no,_⟩ := missed E R T.sub T.blk T.mix sub ind
      obtain ⟨i,j,iq,jq,ij⟩ := one_lt_card_iff.mp sz
      have allow (x : Fin n) (xm : x ∈ Q) : x=a ∨ x=b ∨ x∈L := by
        obtain ⟨xs,xa⟩ := mem_sdiff.mp (qs xm)
        simp only [A,mem_insert,mem_singleton,not_or] at xa
        have := T.cover x xs
        tauto
      have e := cl iq jq ij
      rcases allow i iq with rfl|rfl|im <;> rcases allow j jq with rfl|rfl|jm <;>
        first | exact e.ne rfl | exact no _ iq _ jq ab | exact no _ iq _ jq ab.symm |
          exact T.ax _ jm e | exact T.bx _ jm e | exact T.ax _ im e.symm |
          exact T.bx _ im e.symm | exact T.ind _ im _ jm e
    refine ⟨T.sub pq,?_⟩
    intro i _ pi qi
    exact T.tf _ (is3Clique_triple_iff.mpr ⟨pq,pi,qi⟩)
  let A := insert a (insert b L)
  have sub : A ⊆ S := insert_subset T.am (insert_subset T.bm T.ls)
  have ind : R.IsIndepSet (A : Set (Fin n)) := by
    intro i im j jm _ e
    simp only [mem_coe,A,mem_insert] at im jm
    rcases im with rfl|rfl|im <;> rcases jm with rfl|rfl|jm <;>
      first | exact e.ne rfl | exact ab e | exact ab e.symm |
        exact T.ax _ jm (T.sub e) | exact T.bx _ jm (T.sub e) |
        exact T.ax _ im (T.sub e).symm | exact T.bx _ im (T.sub e).symm |
        exact T.ind _ im _ jm (T.sub e)
  obtain ⟨Q,qs,sz,cl,no,esc⟩ := missed E R T.sub T.blk T.mix sub ind
  have allow (x : Fin n) (xm : x ∈ Q) : x=p ∨ x=q := by
    obtain ⟨xs,xa⟩ := mem_sdiff.mp (qs xm)
    simp only [A,mem_insert,not_or] at xa
    have := T.cover x xs
    by_contra! miss
    have xk : x=k := by tauto
    obtain ⟨y,ym⟩ := card_pos.mp (show 0 < (Q.erase x).card by rw [card_erase_of_mem xm];omega)
    obtain ⟨yx,yq⟩ := mem_erase.mp ym
    obtain ⟨ys,ya⟩ := mem_sdiff.mp (qs yq)
    simp only [A,mem_insert,not_or] at ya
    have yk : y ≠ k := fun e => yx (e.trans xk.symm)
    have yp : y=p ∨ y=q := by have := T.cover y ys; tauto
    have e : E.Adj y k := xk ▸ cl yq xm yx
    rcases yp with rfl|rfl
    · exact T.pk e
    exact T.qk e
  obtain ⟨i,j,iq,jq,ij⟩ := one_lt_card_iff.mp sz
  have e := cl iq jq ij
  have pq : E.Adj p q := by
    rcases allow i iq with rfl|rfl <;> rcases allow j jq with rfl|rfl <;>
      first | exact e | exact e.symm | exact (e.ne rfl).elim
  refine ⟨pq,?_⟩
  intro v vl pv qv
  obtain ⟨w,wq,n⟩ := esc v (T.ls vl)
  rcases allow w wq with rfl|rfl
  · exact n (T.sub pv).symm
  exact n (T.sub qv).symm


private lemma selection (A : Finset (Fin n))
    (sub : A ⊆ S) (ind : R.IsIndepSet (A : Set (Fin n))) (aa : a ∈ A) (qa : q ∈ A) :
    ∃ y ∈ L, y ∉ A ∧
      ((E.Adj p y ∧ ¬ R.Adj p y ∧ ¬ E.Adj q y) ∨ (k ∉ A ∧ ¬ R.Adj k y)) := by
  let right (i : Fin n) := i = b ∨ i = p ∨ i = k
  have classi (i : Fin n) (im : i ∈ S) (ia : i ∉ A) : right i ∨ i ∈ L := by
    have ne : i ≠ a := fun e => ia (e.symm ▸ aa)
    have nq : i ≠ q := fun e => ia (e.symm ▸ qa)
    have := T.cover i im
    unfold right
    tauto
  have sep {i j : Fin n} (ri : right i) (rj : right j) (e : E.Adj i j) : False := by
    rcases ri with rfl|rfl|rfl <;> rcases rj with rfl|rfl|rfl <;>
      first | exact e.ne rfl | exact T.bp e | exact T.bp e.symm | exact T.bk e |
        exact T.bk e.symm | exact T.pk e | exact T.pk e.symm
  have thin : ∀ i ∈ S, i ∉ A → ∀ j ∈ S, j ∉ A → ∀ l ∈ S, l ∉ A →
      E.Adj i j → E.Adj i l → ¬ E.Adj j l := by
    intro i im ia j jm ja l lm la ij il jl
    rcases classi i im ia with ir|ir <;> rcases classi j jm ja with jr|jr <;>
      rcases classi l lm la with lr|lr <;>
      first | exact sep ir jr ij | exact sep ir lr il | exact sep jr lr jl |
        exact T.ind _ ir _ jr ij | exact T.ind _ ir _ lr il | exact T.ind _ jr _ lr jl
  obtain ⟨i,im,ia,j,jm,ja,e,r,mx⟩ := extract T sub ind thin
  have oriented : ∃ x, right x ∧ x ∉ A ∧ ∃ y ∈ L, y ∉ A ∧ E.Adj x y ∧
      ¬ R.Adj x y ∧ ∀ l ∈ S, E.Adj x l → ¬E.Adj y l := by
    rcases classi i im ia with ir|ir <;> rcases classi j jm ja with jr|jr
    · exact (sep ir jr e).elim
    · exact ⟨i,ir,ia,j,jr,ja,e,r,mx⟩
    · exact ⟨j,jr,ja,i,ir,ia,e.symm,fun a => r a.symm,fun l m jl il => mx l m il jl⟩
    exact (T.ind _ ir _ jr e).elim
  obtain ⟨x,xr,xa,y,yl,ya,xy,non,top⟩ := oriented
  refine ⟨y,yl,ya,?_⟩
  rcases xr with rfl|rfl|rfl
  · exact (T.bx y yl xy).elim
  · exact .inl ⟨xy,non,fun h => top q T.qm (bridge T).1 h.symm⟩
  exact .inr ⟨xa,non⟩

private lemma first :
    ∃ y ∈ L, R.Adj k y ∧ ¬ E.Adj q y ∧ E.Adj p y := by
  let P := L.filter fun i => ¬ R.Adj q i ∧ ¬ R.Adj k i
  let A := insert a (insert q (insert k P))
  have sub : A ⊆ S := insert_subset T.am (insert_subset T.qm
    (insert_subset T.km ((filter_subset _ _).trans T.ls)))
  have ind : R.IsIndepSet (A : Set (Fin n)) := by
    intro i im j jm _ e
    simp only [A,mem_coe,mem_insert,P,mem_filter] at im jm
    rcases im with rfl|rfl|rfl|im <;> rcases jm with rfl|rfl|rfl|jm <;>
      first | exact e.ne rfl | exact T.aq (T.sub e) | exact T.aq (T.sub e).symm |
        exact T.ak (T.sub e) | exact T.ak (T.sub e).symm |
        exact T.qk (T.sub e) | exact T.qk (T.sub e).symm |
        exact T.ax _ im.1 (T.sub e).symm | exact T.ax _ jm.1 (T.sub e) |
        exact im.2.1 e.symm | exact jm.2.1 e | exact im.2.2 e.symm | exact jm.2.2 e |
        exact T.ind _ im.1 _ jm.1 (T.sub e)
  obtain ⟨y,yl,ya,edge⟩ := selection T A sub ind (by simp [A]) (by simp [A])
  obtain ⟨py,_,qy⟩ := edge.resolve_right (fun h => h.1 (by simp [A]))
  refine ⟨y,yl,?_,qy,py⟩
  by_contra miss
  exact ya (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
    (mem_filter.mpr ⟨yl,fun r => qy (T.sub r),miss⟩))))

private lemma second :
    ∃ y ∈ L, R.Adj q y ∧ ¬R.Adj k y := by
  let P := L.filter fun i => ¬ R.Adj q i
  let A := insert a (insert q P)
  have sub : A ⊆ S := insert_subset T.am (insert_subset T.qm ((filter_subset _ _).trans T.ls))
  have ind : R.IsIndepSet (A : Set (Fin n)) := by
    intro i im j jm _ e
    simp only [A,mem_coe,mem_insert,P,mem_filter] at im jm
    rcases im with rfl|rfl|im <;> rcases jm with rfl|rfl|jm <;>
      first | exact e.ne rfl | exact T.aq (T.sub e) | exact T.aq (T.sub e).symm |
        exact T.ax _ im.1 (T.sub e).symm | exact T.ax _ jm.1 (T.sub e) |
        exact im.2 e.symm | exact jm.2 e |
        exact T.ind _ im.1 _ jm.1 (T.sub e)
  obtain ⟨y,yl,ya,edge⟩ := selection T A sub ind (by simp [A]) (by simp [A])
  have qy : R.Adj q y := by
    by_contra m
    exact ya (mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨yl,m⟩)))
  exact ⟨y,yl,qy,(edge.resolve_left (fun h => h.2.2 (T.sub qy))).2⟩

theorem Bars.large : 4 ≤ L.card := by
  obtain ⟨x,xl,kx,qx,px⟩ := first T
  obtain ⟨y,yl,ky,py,qy⟩ := first T.symm
  obtain ⟨r,rl,qr,kr⟩ := second T
  obtain ⟨s,sl,ps,ks⟩ := second T.symm
  have xy : x ≠ y := fun eq => qx (eq.symm ▸ qy)
  have xr : x ≠ r := fun eq => kr (eq ▸ kx)
  have xs : x ≠ s := fun eq => ks (eq ▸ kx)
  have yr : y ≠ r := fun eq => kr (eq ▸ ky)
  have ys : y ≠ s := fun eq => ks (eq ▸ ky)
  have rs : r ≠ s := fun eq => (bridge T).2 s sl ps (eq ▸ qr)
  have sub : ({x,y,r,s} : Finset (Fin n)) ⊆ L :=
    insert_subset xl (insert_subset yl (insert_subset rl (singleton_subset_iff.mpr sl)))
  have h := card_le_card sub
  simpa [xy,xr,xs,yr,ys,rs] using h


omit T in
theorem no_corridor (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}
    (W : NearFlow.Witness22 G U) {u : Fin n} (hu : u ∈ U)
    (size : (links G U u).card = 8)
    (am : a ∈ links G U u) (bm : b ∈ links G U u) (km : k ∈ links G U u)
    (ab : G.Adj a b) (ak : a ≠ k) (bk : b ≠ k)
    (ka : ¬ G.Adj a k) (kb : ¬ G.Adj b k)
    (maximal : ∀ t ∈ links G U u, G.Adj a t → ¬G.Adj b t)
    (lc : L.card = 3) (subL : L ⊆ links G U u)
    (A : ∀ i ∈ L, ¬ G.Adj a i) (B : ∀ i ∈ L, ¬ G.Adj b i)
    (sp : ∀ i ∈ L, G.Adj k i ∧ ∀ t ∈ links G U u, G.Adj k t → ¬ G.Adj i t) : False := by
  obtain ⟨E,sub,no,mini,inside⟩ := W.minimal
  have ne : (N E u).Nonempty := card_pos.mp ((show 0<8 by decide).trans_le (inside u hu).1)
  obtain ⟨F,le,tf,blk⟩ := MinCore.blocked E no mini ne
  obtain ⟨S,ss,blocked,sz,mix⟩ := mixed_core E F le tf _ blk
  have eq := eq_of_subset_of_card_le (ss.trans (inside u hu).2) (by omega)
  subst S
  have I (i : Fin n) (im : i ∈ L) (j : Fin n) (jm : j ∈ L) : ¬G.Adj i j :=
    (sp i im).2 j (subL jm) (sp j jm).1
  have al : a ∉ L := fun m => B a m ab.symm
  have bl : b ∉ L := fun m => A b m ab
  have kl : k ∉ L := fun m => (sp k m).1.ne rfl
  have another (i : Fin n) (im : i ∈ links G U u) (j : Fin n) :
      ∃ t ∈ links G U u, G.Adj i t ∧ t ≠ j := by
    obtain ⟨x,xm,ix,y,ym,iy,ny,_⟩ := mix i im
    by_cases xj : x = j
    · exact ⟨y,ym,sub iy,fun yj => ny ((xj.trans yj.symm) ▸ ix)⟩
    exact ⟨x,xm,sub (le ix),xj⟩
  obtain ⟨p,pm,ap,pb⟩ := another a am b
  obtain ⟨q,qm,bq,qa⟩ := another b bm a
  have pq : p ≠ q := fun eq => maximal p pm ap (eq.symm ▸ bq)
  have bp := maximal p pm ap
  have aq : ¬G.Adj a q := fun e => maximal q qm e bq
  have pk : p ≠ k := fun e => ka (e ▸ ap)
  have qk : q ≠ k := fun e => kb (e ▸ bq)
  have pl : p ∉ L := fun m => A _ m ap
  have ql : q ∉ L := fun m => B _ m bq
  have remote {i j : Fin n} (im : i ∈ links G U u) (jm : j ∈ links G U u)
      (il : i ∉ L) (jl : j ∉ L) (ji : j ≠ i) (miss : ¬G.Adj j i)
      (rest : ∀ v ∈ L, ¬ G.Adj j v) : ¬ G.Adj i k := by
    intro ik
    let M := insert j (insert i L)
    have cover : M ⊆ links G U u := insert_subset jm (insert_subset im subL)
    have left (y : Fin n) (yl : y ∈ L) : ¬G.Adj y i := (sp y yl).2 i im ik.symm
    have ind : G.IsIndepSet (M : Set (Fin n)) := by
      intro x hx y hy _ e
      simp only [M,mem_coe,mem_insert] at hx hy
      rcases hx with rfl|rfl|hx <;> rcases hy with rfl|rfl|hy <;>
        first | exact e.ne rfl | exact miss e | exact miss e.symm | exact rest _ hy e |
          exact rest _ hx e.symm | exact left _ hx e | exact left _ hy e.symm | exact I _ hx _ hy e
    have limit := Outside.Spokes.leave_four E G sub no mini inside hu cover ind
    have big : M.card = 5 := by simp [M,ji,jl,il,lc]
    omega
  have xk := remote pm bm pl bl pb.symm bp B
  have yk := remote qm am ql al qa.symm aq A
  let K := insert a (insert b (insert p (insert q (insert k L))))
  have cover : K ⊆ links G U u := insert_subset am (insert_subset bm
    (insert_subset pm (insert_subset qm (insert_subset km subL))))
  have card : K.card = 8 := by
    simp [K,ab.ne,ap.ne,qa.symm,ak,al,pb.symm,bq.ne,bk,bl,pq,pk,pl,qk,ql,kl,lc]
  have eq := eq_of_subset_of_card_le cover (by omega)
  have D : Bars E F (links G U u) L a b p q k :=
    ⟨le,tf,blocked,mix,am,bm,pm,qm,km,subL,fun i m => by
      have : i ∈ K := eq.symm ▸ m
      simpa only [K,mem_insert] using this,
    fun i im j jm e => I i im j jm (sub e),fun i m e => A i m (sub e),
    fun i m e => B i m (sub e),fun e => aq (sub e),fun e => bp (sub e),
    fun e => ka (sub e),fun e => kb (sub e),fun e => xk (sub e),fun e => yk (sub e)⟩
  have := D.large
  omega

end E151Next.Frontier14.Slope.Corridor
#print axioms E151Next.Frontier14.Slope.Corridor.Bars.large


#print axioms E151Next.Frontier14.Slope.Corridor.no_corridor
