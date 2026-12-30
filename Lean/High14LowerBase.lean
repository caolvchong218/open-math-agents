import High13OutsideCommon
import High13Triangles

/- An order-free bound for the support of an edge-minimal obstruction.
The type of the ambient graph is fixed, but no condition on its order,
maximum degree or transversal number occurs in the proof. -/
namespace E151Next.CoreLower
open SimpleGraph Finset E151Bounded OMA.R_Erdos151_erdos_151_R3
open scoped Classical
variable {n : ℕ} (E : SimpleGraph (Fin n)) {U B A : Finset (Fin n)} {u x y a b c : Fin n}
abbrev Holds (B : Finset (Fin n)) (j : ℕ) : Prop :=
  ∀ P ⊆ B, P.card ≤ j → ∃ q ⊆ B \ P, E.IsBigMaximalClique q

structure Support (U : Finset (Fin n)) : Prop where
  no : ¬ HasHit E
  mini : ∀ D, D < E → HasHit D
  ins : ∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ U
  out : ∀ u ∉ U, N E u = ∅

noncomputable def anti (U : Finset (Fin n)) (u : Fin n) :=
  U \ insert u (N E u)

lemma in_anti : x ∈ anti E U u ↔ x ∈ U ∧ x ≠ u ∧ ¬ E.Adj u x := by
  simp [anti, memN]

lemma anti_sum (hu : u ∈ U) (sub : N E u ⊆ U) :
    (anti E U u).card + (N E u).card + 1 = U.card := by
  have nf : u ∉ N E u := fun h => ((memN E).mp h).ne rfl
  have s := card_le_card (insert_subset hu sub)
  rw [card_insert_of_notMem nf] at s
  unfold anti
  rw [card_sdiff_of_subset (insert_subset hu sub),card_insert_of_notMem nf]
  omega

lemma triple {q : Finset (Fin n)} (no : ¬ HasHit E) (mini : ∀ D, D < E → HasHit D)
    (hq : E.IsBigMaximalClique q) :
    ∃ a ∈ q, ∃ b ∈ q, ∃ c ∈ q, E.Adj a b ∧ E.Adj a c ∧ E.Adj b c := by
  obtain ⟨a,b,ha,hb,ab⟩ := one_lt_card_iff.mp hq.2
  obtain ⟨c,hc,ac,bc⟩ := Dense.third E no mini hq ha hb ab
  exact ⟨a,ha,b,hb,c,hc,hq.1.1 ha hb ab,hq.1.1 ha hc ac,hq.1.1 hb hc bc⟩

lemma at_most {j : ℕ} (H : Holds E B j) (hx : x ∈ B) :
    (B.filter (E.Adj x)).card + j + 1 ≤ B.card := by
  let P := B \ B.filter (E.Adj x)
  have pos : j < P.card := by
    by_contra! small
    obtain ⟨q,sub,hq⟩ := H P sdiff_subset small
    obtain ⟨w,wq,xw⟩ := escapes_neighbor E x q hq
    obtain ⟨wb,nw⟩ := mem_sdiff.mp (sub wq)
    exact nw (mem_sdiff.mpr ⟨wb,fun e => xw (mem_filter.mp e).2⟩)
  unfold P at pos
  rw [card_sdiff_of_subset (filter_subset _ _)] at pos
  omega

lemma unique_other {j : ℕ} (H : Holds E B j) (small : B.card ≤ j + 4)
    (ab : E.Adj a b) (ac : E.Adj a c) (bc : b ≠ c) (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B)
    (hx : x ∈ B) (hy : y ∈ B) (ax : E.Adj a x) (ay : E.Adj a y)
    (xb : x ≠ b) (xc : x ≠ c) (yb : y ≠ b) (yc : y ≠ c) : x = y := by
  by_contra ne
  have le := at_most E H ha
  have sub : ({x,y,b,c} : Finset (Fin n)) ⊆ B.filter (E.Adj a) :=
    insert_subset (mem_filter.mpr ⟨hx,ax⟩) (insert_subset (mem_filter.mpr ⟨hy,ay⟩)
      (insert_subset (mem_filter.mpr ⟨hb,ab⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hc,ac⟩))))
  have h := card_le_card sub
  simp [ne,xb,xc,yb,yc,bc] at h
  omega

/-- If a triangle lies in a set of at most five vertices and no vertex
is adjacent to all the others, then a maximal clique avoiding a must
use b,c and one common neighbour which misses a. -/
lemma replacement (no : ¬ HasHit E) (mini : ∀ D, D < E → HasHit D)
    (H : Holds E B 1) (small : B.card ≤ 5)
    (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B)
    (ab : E.Adj a b) (ac : E.Adj a c) (bc : E.Adj b c) :
    ∃ x ∈ B, E.Adj c x ∧ E.Adj b x ∧ x ≠ a ∧ ¬ E.Adj a x := by
  obtain ⟨q,sub,hq⟩ := H {a} (singleton_subset_iff.mpr ha) (by simp)
  have qb : q ⊆ B := sub.trans sdiff_subset
  have qa (v : Fin n) (hv : v ∈ q) : v ≠ a := fun e =>
    (mem_sdiff.mp (sub hv)).2 (mem_singleton.mpr e)
  have hits (s t : Fin n) (hs : s ∈ B) (ht : t ∈ B) (ast : a ≠ t)
      (sa : E.Adj s a) (st : E.Adj s t) : s ∈ q → t ∈ q := by
    intro sq
    by_contra tq
    obtain ⟨v,ve⟩ := card_pos.mp (show 0 < (q.erase s).card by
      rw [card_erase_of_mem sq]; have := hq.2; omega)
    obtain ⟨vs,vq⟩ := mem_erase.mp ve
    obtain ⟨w,wq,sw,vw⟩ := Dense.third E no mini hq sq vq vs.symm
    exact vw (unique_other E H small sa st ast hs ha ht (qb vq) (qb wq)
      (hq.1.1 sq vq vs.symm) (hq.1.1 sq wq sw) (qa v vq)
      (fun e => tq (e ▸ vq)) (qa w wq) (fun e => tq (e ▸ wq)))
  have bq : b ∈ q := by
    by_contra nq
    have cq : c ∉ q := fun h => nq (hits c b hc hb ab.ne ac.symm bc.symm h)
    obtain ⟨u,uq,v,vq,w,wq,uv,uw,vw⟩ := triple E no mini hq
    have sub' : ({a,b,c,u,v,w} : Finset (Fin n)) ⊆ B :=
      insert_subset ha (insert_subset hb (insert_subset hc (insert_subset (qb uq)
        (insert_subset (qb vq) (singleton_subset_iff.mpr (qb wq))))))
    have le := card_le_card sub'
    have bn (i : Fin n) (hi : i ∈ q) : b ≠ i := fun e => nq (e.symm ▸ hi)
    have cn (i : Fin n) (hi : i ∈ q) : c ≠ i := fun e => cq (e.symm ▸ hi)
    simp [ab.ne,ac.ne,bc.ne,(qa u uq).symm,(qa v vq).symm,(qa w wq).symm,
      bn u uq,bn v vq,bn w wq,cn u uq,cn v vq,cn w wq,uv.ne,uw.ne,vw.ne] at le
    omega
  have cq := hits b c hb hc ac.ne ab.symm bc bq
  obtain ⟨x,xq,miss⟩ := escapes_neighbor E a q hq
  have bx : b ≠ x := by rintro rfl; exact miss ab
  have cx : c ≠ x := by rintro rfl; exact miss ac
  exact ⟨x,qb xq,hq.1.1 cq xq cx,hq.1.1 bq xq bx,qa x xq,miss⟩

theorem holds_six (no : ¬ HasHit E) (mini : ∀ D, D < E → HasHit D)
    (H : Holds E B 1) : 6 ≤ B.card := by
  by_contra! h
  have sm : B.card ≤ 5 := by omega
  obtain ⟨q,sub,hq⟩ := H ∅ (empty_subset _) (by simp)
  obtain ⟨a,aq,b,bq,c,cq,ab,ac,bc⟩ := triple E no mini hq
  have inc : q ⊆ B := sub.trans sdiff_subset
  obtain ⟨x,hx,cx,bx,xa,miss⟩ := replacement E no mini H sm (inc aq) (inc bq) (inc cq) ab ac bc
  obtain ⟨y,hy,cy,ay,yb,_⟩ := replacement E no mini H sm (inc bq) (inc aq) (inc cq) ab.symm bc ac
  have eq := unique_other E H sm ac.symm bc.symm ab.ne (inc cq) (inc aq) (inc bq)
    hx hy cx cy xa bx.ne.symm ay.ne.symm yb
  exact miss (eq.symm ▸ ay)

theorem holds_seven (no : ¬ HasHit E) (mini : ∀ D, D < E → HasHit D)
    (H : Holds E B 2) : 7 ≤ B.card := by
  obtain ⟨q,sub,hq⟩ := H ∅ (empty_subset _) (by simp)
  obtain ⟨x,y,hx,_,_⟩ := one_lt_card_iff.mp hq.2
  have xb := (mem_sdiff.mp (sub hx)).1
  have small : Holds E (B.erase x) 1 := by
    intro P p cp
    have inc : insert x P ⊆ B := insert_subset xb (p.trans (erase_subset _ _))
    obtain ⟨r,rs,hr⟩ := H (insert x P) inc (by have := card_insert_le x P; omega)
    refine ⟨r,?_,hr⟩
    intro u hu
    obtain ⟨ub,um⟩ := mem_sdiff.mp (rs hu)
    simp at um
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨um.1,ub⟩,um.2⟩
  have := holds_six E no mini small
  rw [card_erase_of_mem xb] at this
  omega

end E151Next.CoreLower
#print axioms E151Next.CoreLower.holds_seven
