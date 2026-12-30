import High13MinCore

namespace E151Next.Outside.Nineteen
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

/-- The complement of an independent set contains a red edge, while
a mixed path centred in the independent set uses two nonadjacent
vertices there. Hence the complement needs at least three vertices. -/
private lemma at_least_three (sub : R ≤ E) (blk : Blocked E R S)
    (mix : ∀ x ∈ S, Mixed E R S x) (inc : I ⊆ S) (ne : I.Nonempty)
    (ind : E.IsIndepSet (I : Set (Fin n))) : 3 ≤ (S \ I).card := by
  obtain ⟨a,ha,b,hb,ab⟩ := red_edge E R sub blk mix ind
  obtain ⟨x,hx⟩ := ne
  obtain ⟨u,us,xu,v,vs,xv,no,uv⟩ := mix x (inc hx)
  have uJ := mem_sdiff.mpr ⟨us,fun ui : u ∈ I => ind hx ui xu.ne (sub xu)⟩
  have vJ := mem_sdiff.mpr ⟨vs,fun vi : v ∈ I => ind hx vi xv.ne xv⟩
  by_contra! small
  have neq := ab.ne
  have eq : S \ I = {a,b} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb)) ?_
    simp [neq]
    omega
  have diff : u ≠ v := fun e => no (e ▸ xu)
  rw [eq,mem_insert,mem_singleton] at uJ vJ
  rcases uJ with rfl|rfl <;> rcases vJ with rfl|rfl
  · exact diff rfl
  · exact uv (sub ab)
  · exact uv (sub ab).symm
  exact diff rfl

private lemma independent_bound (sub : R ≤ E) (blk : Blocked E R S)
    (mix : ∀ x ∈ S, Mixed E R S x) (sz : S.card = 8) (inc : I ⊆ S)
    (ind : E.IsIndepSet (I : Set (Fin n))) : I.card ≤ 4 := by
  by_contra! many
  let J := S \ I
  have cap : J.card ≤ 3 := by unfold J; rw [card_sdiff_of_subset inc]; omega
  have ri : R.IsIndepSet (I : Set (Fin n)) :=
    fun x hx y hy ne edge => ind hx hy ne (sub edge)
  obtain ⟨q,qs,q2,_,free,avoids⟩ := missed E R sub blk mix inc ri
  have pick : ∃ a ∈ q, ∃ c ∈ J, c ∉ q ∧ R.Adj a c := by
    obtain ⟨x,hx,y,hy,red⟩ := red_edge E R sub blk mix ind
    by_cases xq : x ∈ q
    · exact ⟨x,xq,y,hy,fun yq => free x xq y yq red,red⟩
    by_cases yq : y ∈ q
    · exact ⟨y,yq,x,hx,xq,red.symm⟩
    have both : insert x (insert y q) ⊆ J := insert_subset hx (insert_subset hy qs)
    have le := card_le_card both
    rw [card_insert_of_notMem (by simp [red.ne,xq]),card_insert_of_notMem yq] at le
    omega
  obtain ⟨a,aq,c,cj,cq,ac⟩ := pick
  have eq : J = insert c q := by
    symm
    refine eq_of_subset_of_card_le (insert_subset cj qs) ?_
    rw [card_insert_of_notMem cq]
    omega
  have qt : q.card ≤ 2 := by rw [eq,card_insert_of_notMem cq] at cap; omega
  have out : a ∉ I := (mem_sdiff.mp (qs aq)).2
  have none (x : Fin n) (hx : x ∈ I) : ¬ E.Adj x a := by
    intro xa
    obtain ⟨b,bq,xb⟩ := avoids x (inc hx)
    have ab : a ≠ b := fun e => xb (e ▸ xa)
    have qb : q = {a,b} := by
      symm
      refine eq_of_subset_of_card_le (insert_subset aq (singleton_subset_iff.mpr bq)) ?_
      simpa [ab] using qt
    have options {y : Fin n} (ys : y ∈ S) (xy : E.Adj x y) : y = c ∨ y = a := by
      have yj : y ∈ J := mem_sdiff.mpr ⟨ys,fun yi => ind hx yi xy.ne xy⟩
      rw [eq,qb,mem_insert,mem_insert,mem_singleton] at yj
      exact yj.imp_right (fun e => e.resolve_right (fun r => xb (r ▸ xy)))
    obtain ⟨u,us,xu,v,vs,xv,no,uv⟩ := mix x (inc hx)
    have diff : u ≠ v := fun e => no (e ▸ xu)
    rcases options us (sub xu) with rfl|rfl <;> rcases options vs xv with rfl|rfl
    · exact diff rfl
    · exact uv (sub ac).symm
    · exact uv (sub ac)
    exact diff rfl
  have big : E.IsIndepSet (↑(insert a I) : Set (Fin n)) := by
    intro x hx y hy xy edge
    rcases mem_insert.mp hx with rfl|xi <;> rcases mem_insert.mp hy with rfl|yi
    · exact xy rfl
    · exact none y yi edge.symm
    · exact none x xi edge
    exact ind xi yi xy edge
  have add := insert_subset (mem_sdiff.mp (qs aq)).1 inc
  have bound := at_least_three E R sub blk mix add (insert_nonempty _ _) big
  rw [card_sdiff_of_subset add,card_insert_of_notMem out] at bound
  omega

/-- Every eight-vertex core neighbourhood contains at most four
mutually nonadjacent vertices. -/
theorem no_five (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}
    (le : E ≤ G) (no : ¬ HasHit E) (minimal : ∀ H, H < E → HasHit H)
    (inside : ∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ U)
    (reg : ∀ u ∈ U, (N G u ∩ U).card = 8)
    {u : Fin n} (hu : u ∈ U)
    (sub : I ⊆ N G u ∩ U) (ind : G.IsIndepSet (I : Set (Fin n))) : I.card ≤ 4 := by
  have eq : N E u = N G u ∩ U := by
    apply eq_of_subset_of_card_le
    · exact fun _ h => mem_inter.mpr ⟨(memN G).mpr (le ((memN E).mp h)),(inside u hu).2 h⟩
    rw [reg u hu]
    exact (inside u hu).1
  have sz := (inside u hu).1
  have ne : (N E u).Nonempty := card_pos.mp (by omega)
  obtain ⟨F,subF,tf,blk⟩ := MinCore.blocked E no minimal ne
  obtain ⟨K,ks,_,large,mix⟩ := mixed_core E F subF tf _ blk
  have size : (N E u).card = 8 := by rw [eq,reg u hu]
  have ke := eq_of_subset_of_card_le ks (size.le.trans large)
  subst K
  refine independent_bound E F subF blk mix size (eq.symm ▸ sub) ?_
  exact fun x hx y hy ne adj => ind hx hy ne (le adj)

end E151Next.Outside.Nineteen
#print axioms E151Next.Outside.Nineteen.no_five
