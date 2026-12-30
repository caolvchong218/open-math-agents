import High13Swap20Far

namespace E151Next
open SimpleGraph Finset E151Bounded OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (E : SimpleGraph (Fin n)) {U : Finset (Fin n)}

private lemma ind_avoids {I q : Finset (Fin n)}
    (ind : E.IsIndepSet (I : Set (Fin n))) (big : 2 ≤ q.card)
    (cl : E.IsClique (q : Set (Fin n))) : ∃ x ∈ q, x ∉ I := by
  obtain ⟨x,y,hx,hy,xy⟩ := one_lt_card_iff.mp big
  by_contra! all
  exact ind (all x hx) (all y hy) xy (cl hx hy xy)

private lemma pair_independent {x y : Fin n} (m : ¬ E.Adj x y) :
    E.IsIndepSet (↑({x,y} : Finset (Fin n)) : Set (Fin n)) := by
  intro a ha b hb ab e
  simp only [mem_coe,mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact ab rfl
  · exact m e
  · exact m e.symm
  exact ab rfl

/-- Every graph on at most four vertices admits a two-coloring of its
big maximal cliques. A maximal independent set already works unless
it misses an edge, in which case the graph is a four-vertex path. -/
theorem small_color (S : Finset (Fin n)) (h4 : S.card ≤ 4) :
    ∃ p : Fin n → Prop, ∀ q : Finset (Fin n), 2 ≤ q.card →
      Maximal (fun r : Finset (Fin n) => r ⊆ S ∧ E.IsClique (r : Set (Fin n))) q →
        (∃ x ∈ q, p x) ∧ (∃ x ∈ q, ¬ p x) := by
  let C := S.powerset.filter (fun I : Finset (Fin n) => E.IsIndepSet (I : Set (Fin n)))
  have empty : (∅ : Finset (Fin n)) ∈ C := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩
    intro x hx
    exact (notMem_empty _ hx).elim
  obtain ⟨I,im,maxI⟩ := exists_max_image C Finset.card ⟨∅,empty⟩
  obtain ⟨sub,ind⟩ := mem_filter.mp im
  have inc := mem_powerset.mp sub
  have dom (x : Fin n) (xs : x ∈ S) (no : x ∉ I) : ∃ i ∈ I, E.Adj x i := by
    by_contra! miss
    have ext : insert x I ∈ C := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset xs inc),?_⟩
      intro a ha b hb ab edge
      rcases mem_insert.mp ha with e|ai <;> rcases mem_insert.mp hb with f|bi
      · exact ab (e.trans f.symm)
      · exact miss b bi (e ▸ edge)
      · exact miss a ai (f ▸ edge.symm)
      exact ind ai bi ab edge
    have lt := maxI _ ext
    rw [card_insert_of_notMem no] at lt
    omega
  by_cases ok : ∀ q : Finset (Fin n), 2 ≤ q.card →
      Maximal (fun r : Finset (Fin n) => r ⊆ S ∧ E.IsClique (r : Set (Fin n))) q →
        ∃ x ∈ q, x ∈ I
  · exact ⟨fun x => x ∈ I,fun q b c => ⟨ok q b c,ind_avoids E ind b c.1.2⟩⟩
  push Not at ok
  obtain ⟨q,b,m,miss⟩ := ok
  have avoid (i : Fin n) (ii : i ∈ I) : ∃ y ∈ q, ¬ E.Adj i y := by
    by_contra! yes
    have cl : E.IsClique (↑(insert i q) : Set (Fin n)) := by
      intro a ha c hc ac
      rcases mem_insert.mp ha with e|ai <;> rcases mem_insert.mp hc with f|ci
      · exact (ac (e.trans f.symm)).elim
      · exact e.symm ▸ yes c ci
      · exact f.symm ▸ (yes a ai).symm
      exact m.1.2 ai ci ac
    have sub' : insert i q ⊆ q := m.2
      ⟨insert_subset (inc ii) m.1.1,cl⟩ (subset_insert _ _)
    exact miss i (sub' (mem_insert_self _ _)) ii
  obtain ⟨x,xq⟩ := card_pos.mp (by omega : 0 < q.card)
  obtain ⟨i,ii,xi⟩ := dom x (m.1.1 xq) (miss x xq)
  obtain ⟨y,yq,iy⟩ := avoid i ii
  obtain ⟨j,ji,yj⟩ := dom y (m.1.1 yq) (miss y yq)
  have xy : x ≠ y := fun e => iy (e ▸ xi.symm)
  have ij : i ≠ j := fun e => iy (e.symm ▸ yj.symm)
  have dis : Disjoint q I := Finset.disjoint_left.mpr fun a aq ai => miss a aq ai
  have total := (card_le_card (union_subset m.1.1 inc)).trans h4
  rw [card_union_of_disjoint dis] at total
  have il : 1 < I.card := one_lt_card_iff.mpr ⟨i,j,ii,ji,ij⟩
  have qeq : ({x,y} : Finset (Fin n)) = q := by
    refine eq_of_subset_of_card_le (insert_subset xq (singleton_subset_iff.mpr yq)) ?_
    simp [xy]
    omega
  have ieq : ({i,j} : Finset (Fin n)) = I := by
    refine eq_of_subset_of_card_le (insert_subset ii (singleton_subset_iff.mpr ji)) ?_
    simp [ij]
    omega
  have all : q ∪ I = S := by
    apply eq_of_subset_of_card_le (union_subset m.1.1 inc)
    rw [card_union_of_disjoint dis]
    omega
  have jx : ¬ E.Adj j x := by
    obtain ⟨a,aq,ja⟩ := avoid j ji
    rw [← qeq,mem_insert,mem_singleton] at aq
    rcases aq with rfl|rfl
    · exact ja
    exact (ja yj.symm).elim
  refine ⟨fun a => a ∈ ({i,y} : Finset (Fin n)),?_⟩
  intro t ht mx
  obtain ⟨a,at',ax⟩ := ind_avoids E (pair_independent E jx) ht mx.1.2
  refine ⟨⟨a,at',?_⟩,ind_avoids E (pair_independent E iy) ht mx.1.2⟩
  have asmem := mx.1.1 at'
  rw [← all,← qeq,← ieq] at asmem
  simp only [mem_union,mem_insert,mem_singleton] at ax asmem ⊢
  tauto

private lemma star_color_active (no : ¬ HasHit E) (minimal : ∀ D, D < E → HasHit D)
    {a b : Fin n} (p : Fin n → Prop)
    (color : ∀ q : Finset (Fin n), 2 ≤ q.card →
      Maximal (fun r : Finset (Fin n) => r ⊆ N E a ∩ N E b ∧ E.IsClique (r : Set (Fin n))) q →
        ∃ x ∈ q, p x)
    (q : Finset (Fin n)) (hq : E.IsBigMaximalClique q) (aq : a ∈ q) :
    ∃ x ∈ q, E.Adj a x ∧ (¬ E.Adj b x ∨ p x) := by
  by_contra miss
  have avoid {x : Fin n} (xq : x ∈ q) (ax : a ≠ x) : E.Adj b x ∧ ¬ p x := by
    have ad := hq.1.1 aq xq ax
    exact ⟨by by_contra h; exact miss ⟨x,xq,ad,Or.inl h⟩,
      fun h => miss ⟨x,xq,ad,Or.inr h⟩⟩
  have pos : (q.erase a).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem aq]
    have := hq.2
    omega
  obtain ⟨x,hx⟩ := pos
  obtain ⟨xa,xq⟩ := mem_erase.mp hx
  obtain ⟨y,yq,ay,xy⟩ := Dense.third E no minimal hq aq xq xa.symm
  have two : 2 ≤ (q.erase a).card :=
    one_lt_card_iff.mpr ⟨x,y,hx,mem_erase.mpr ⟨ay.symm,yq⟩,xy⟩
  have mc : Maximal (fun r : Finset (Fin n) => r ⊆ N E a ∩ N E b ∧
      E.IsClique (r : Set (Fin n))) (q.erase a) := by
    refine ⟨⟨?_,fun _ ha _ hb ab => hq.1.1 (mem_of_mem_erase ha) (mem_of_mem_erase hb) ab⟩,?_⟩
    · intro z hz
      obtain ⟨za,zq⟩ := mem_erase.mp hz
      exact mem_inter.mpr ⟨(memN E).mpr (hq.1.1 aq zq za.symm),(memN E).mpr (avoid zq za.symm).1⟩
    intro t ht inc
    have sup : q ⊆ insert a t := by
      intro z hz
      by_cases e : z = a
      · exact mem_insert.mpr (Or.inl e)
      exact mem_insert_of_mem (inc (mem_erase.mpr ⟨e,hz⟩))
    have cl : E.IsClique (↑(insert a t) : Set (Fin n)) := by
      intro i hi j hj ij
      rcases mem_insert.mp hi with e|it <;> rcases mem_insert.mp hj with f|jt
      · exact (ij (e.trans f.symm)).elim
      · exact e.symm ▸ (memN E).mp (mem_inter.mp (ht.1 jt)).1
      · exact f.symm ▸ ((memN E).mp (mem_inter.mp (ht.1 it)).1).symm
      exact ht.2 it jt ij
    intro z zt
    exact mem_erase.mpr ⟨((memN E).mp (mem_inter.mp (ht.1 zt)).1).ne.symm,
      hq.1.2 cl sup (mem_insert_of_mem zt)⟩
  obtain ⟨v,vm,vp⟩ := color _ two mc
  exact (avoid (mem_of_mem_erase vm) (mem_erase.mp vm).1.symm).2 vp

theorem two_stars_color (no : ¬ HasHit E) (minimal : ∀ D, D < E → HasHit D)
    (A B : Finset (Fin n)) (s t : Fin n)
    (out : ∀ v ∉ U, N E v = ∅)
    (cover : ∀ x ∈ U, x ∉ ({s,t} : Finset (Fin n)) → x ∈ A ∪ B)
    (freeA : ∀ q, E.IsBigMaximalClique q → ¬ q ⊆ A)
    (freeB : ∀ q, E.IsBigMaximalClique q → ¬ q ⊆ B)
    (p : Fin n → Prop)
    (color : ∀ q : Finset (Fin n), 2 ≤ q.card →
      Maximal (fun r : Finset (Fin n) => r ⊆ N E s ∩ N E t ∧ E.IsClique (r : Set (Fin n))) q →
        (∃ x ∈ q, p x) ∧ (∃ x ∈ q, ¬ p x)) : False := by
  let take : Fin n → Fin n → Prop := fun a x => E.Adj a x ∧
    ((a = s ∧ (¬ E.Adj t x ∨ p x)) ∨ (a = t ∧ (¬ E.Adj s x ∨ ¬ p x)))
  apply no
  refine cut_with_stars E A B {s,t} take (fun _ _ h => h.1) ?_ ?_ ?_ out cover freeA freeB
  · intro a b x ha hb
    obtain ⟨ax,⟨aa,hu⟩|⟨aa,hu⟩⟩ := ha <;>
      obtain ⟨bx,⟨he,hv⟩|⟨he,hv⟩⟩ := hb <;> subst a <;> subst b
    · rfl
    · exact ((hv.resolve_left (not_not.mpr ax)) (hu.resolve_left (not_not.mpr bx))).elim
    · exact ((hu.resolve_left (not_not.mpr bx)) (hv.resolve_left (not_not.mpr ax))).elim
    rfl
  · intro a ha b hb c hc ab ac bc
    simp only [mem_insert,mem_singleton] at ha hb hc
    have := ab.ne
    have := ac.ne
    have := bc.ne
    grind
  · intro q hq x hx h
    simp only [mem_insert,mem_singleton] at h
    rcases h with h|h <;> subst x
    · obtain ⟨y,hy,xy,e⟩ := star_color_active E no minimal (b := t) p (fun q l mc => (color q l mc).1) q hq hx
      exact ⟨y,hy,xy,Or.inr ⟨xy,Or.inl ⟨rfl,e⟩⟩⟩
    have rev : ∀ q : Finset (Fin n), 2 ≤ q.card →
        Maximal (fun r : Finset (Fin n) => r ⊆ N E t ∩ N E s ∧ E.IsClique (r : Set (Fin n))) q →
          ∃ x ∈ q, ¬ p x := by
      rw [inter_comm]
      exact fun q l mc => (color q l mc).2
    obtain ⟨y,hy,xy,e⟩ := star_color_active E no minimal (fun a => ¬ p a) rev q hq hx
    exact ⟨y,hy,xy,Or.inr ⟨xy,Or.inr ⟨rfl,e⟩⟩⟩

theorem two_stars_five (no : ¬ HasHit E) (minimal : ∀ D, D < E → HasHit D)
    (A B : Finset (Fin n)) (s t : Fin n)
    (out : ∀ v ∉ U, N E v = ∅)
    (cover : ∀ x ∈ U, x ∉ ({s,t} : Finset (Fin n)) → x ∈ A ∪ B)
    (freeA : ∀ q, E.IsBigMaximalClique q → ¬ q ⊆ A)
    (freeB : ∀ q, E.IsBigMaximalClique q → ¬ q ⊆ B) :
    5 ≤ (N E s ∩ N E t).card := by
  by_contra! small
  obtain ⟨p,color⟩ := small_color E (N E s ∩ N E t) (by omega)
  exact two_stars_color E no minimal A B s t out cover freeA freeB p color

end E151Next
#print axioms E151Next.two_stars_five
