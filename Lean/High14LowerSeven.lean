import High14LowerCut

namespace E151Next.CoreLower
open SimpleGraph Finset E151Bounded OMA.R_Erdos151_erdos_151_R3
open scoped Classical
variable {n : ℕ} {E : SimpleGraph (Fin n)} {U B T A : Finset (Fin n)}
  {u x y z a b c : Fin n}

/-- Every pair of deletions in B still leaves a maximal clique of the
original graph. In particular, every five-set has such a clique. -/
structure Seven (E : SimpleGraph (Fin n)) (B : Finset (Fin n)) : Prop where
  no : ¬ HasHit E
  mini : ∀ D, D < E → HasHit D
  size : B.card = 7
  robust : Holds E B 2

namespace Seven
variable (H : Seven E B)
include H

lemma hit (sub : A ⊆ B) (size : 5 ≤ A.card) :
    ∃ q ⊆ A, E.IsBigMaximalClique q := by
  obtain ⟨q,s,h⟩ := H.robust (B \ A) sdiff_subset (by rw [card_sdiff_of_subset sub,H.size]; omega)
  refine ⟨q,?_,h⟩
  intro x hx
  obtain ⟨xb,xm⟩ := mem_sdiff.mp (s hx)
  exact not_not.mp (fun na => xm (mem_sdiff.mpr ⟨xb,na⟩))

lemma exclusive (sub : T ⊆ B) (sz : T.card = 4) (cl : E.IsClique (T : Set (Fin n)))
    (xt : x ∈ T) (ym : y ∈ B \ T) (zm : z ∈ B \ T) (xy : E.Adj x y) (xz : E.Adj x z) :
    y = z := by
  by_contra diff
  have cap := at_most E H.robust (sub xt)
  obtain ⟨yb,yt⟩ := mem_sdiff.mp ym
  obtain ⟨zb,zt⟩ := mem_sdiff.mp zm
  have inc : insert y (insert z (T.erase x)) ⊆ B.filter (E.Adj x) := by
    refine insert_subset (mem_filter.mpr ⟨yb,xy⟩) (insert_subset (mem_filter.mpr ⟨zb,xz⟩) ?_)
    intro v hv
    obtain ⟨vx,vt⟩ := mem_erase.mp hv
    exact mem_filter.mpr ⟨sub vt,cl xt vt vx.symm⟩
  have le := card_le_card inc
  simp [diff,yt,zt,card_erase_of_mem xt,sz] at le
  have := H.size
  omega

lemma replacement (sub : T ⊆ B) (sz : T.card = 4) (cl : E.IsClique (T : Set (Fin n)))
    (at' : a ∈ T) (yb : y ∈ B \ T) :
    ∃ z ∈ B \ T, z ≠ y ∧ 2 ≤ ((T.erase a).filter (E.Adj z)).card := by
  obtain ⟨q,qs,mq⟩ := H.robust {a,y} (insert_subset (sub at')
    (singleton_subset_iff.mpr (mem_sdiff.mp yb).1)) (by simp [show a ≠ y by
      rintro rfl; exact (mem_sdiff.mp yb).2 at'])
  have qb : q ⊆ B := qs.trans sdiff_subset
  have hit : ∃ x ∈ q, x ∈ T := by
    by_contra! no
    have inc : insert y q ⊆ B \ T := insert_subset yb (fun x hx => mem_sdiff.mpr ⟨qb hx,no x hx⟩)
    have le := card_le_card inc
    have yn : y ∉ q := fun yq => (mem_sdiff.mp (qs yq)).2 (by simp)
    rw [card_sdiff_of_subset sub,H.size,sz,card_insert_of_notMem yn] at le
    obtain ⟨i,iq,j,jq,k,kq,ij,ik,jk⟩ := triple E H.no H.mini mq
    have lo := card_le_card (insert_subset iq (insert_subset jq (singleton_subset_iff.mpr kq)))
    simp [ij.ne,ik.ne,jk.ne] at lo
    omega
  obtain ⟨x,xq,xt⟩ := hit
  obtain ⟨z,zq,az⟩ := escapes_neighbor E a q mq
  have apart (v : Fin n) (vq : v ∈ q) : v ≠ a ∧ v ≠ y := by
    have no := (mem_sdiff.mp (qs vq)).2
    simpa [mem_insert,mem_singleton] using no
  have zt : z ∉ T := fun h => az (cl at' h (apart z zq).1.symm)
  have zm := mem_sdiff.mpr ⟨qb zq,zt⟩
  have zx : z ≠ x := fun h => zt (h.symm ▸ xt)
  obtain ⟨w,wq,xw,zw⟩ := Dense.third E H.no H.mini mq xq zq zx.symm
  have wt : w ∈ T := by
    by_contra no
    exact zw (H.exclusive sub sz cl xt zm (mem_sdiff.mpr ⟨qb wq,no⟩)
      (mq.1.1 xq zq zx.symm) (mq.1.1 xq wq xw))
  exact ⟨z,zm,(apart z zq).2,one_lt_card_iff.mpr ⟨x,w,
    mem_filter.mpr ⟨mem_erase.mpr ⟨(apart x xq).1,xt⟩,mq.1.1 zq xq zx⟩,
    mem_filter.mpr ⟨mem_erase.mpr ⟨(apart w wq).1,wt⟩,mq.1.1 zq wq zw⟩,xw⟩⟩

theorem no_four (sub : T ⊆ B) (sz : T.card = 4) (cl : E.IsClique (T : Set (Fin n))) :
    False := by
  obtain ⟨a,at'⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨y,ym⟩ := card_pos.mp (show 0 < (B \ T).card by rw [card_sdiff_of_subset sub,H.size,sz]; decide)
  obtain ⟨v,vm,_,vl⟩ := H.replacement sub sz cl at' ym
  obtain ⟨w,wm,wv,wl⟩ := H.replacement sub sz cl at' vm
  have dis : Disjoint ((T.erase a).filter (E.Adj w)) ((T.erase a).filter (E.Adj v)) := by
    apply Finset.disjoint_left.mpr
    intro x xw xv
    exact wv (H.exclusive sub sz cl (mem_of_mem_erase (mem_filter.mp xw).1) wm vm
      (mem_filter.mp xw).2.symm (mem_filter.mp xv).2.symm)
  have le := card_le_card (union_subset (filter_subset (E.Adj w) (T.erase a))
    (filter_subset (E.Adj v) (T.erase a)))
  rw [card_union_of_disjoint dis,card_erase_of_mem at',sz] at le
  omega

end Seven
end E151Next.CoreLower
#print axioms E151Next.CoreLower.Seven.no_four
