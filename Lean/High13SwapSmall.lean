import HighSwapPivots

namespace E151Next.HighSwap.Small

open SimpleGraph Finset
open scoped Classical

variable {V : Type} (J : SimpleGraph V) (S : Finset V)

/-- Every subset of at least three vertices contains a maximal clique
of the induced graph on S of at least two vertices. -/
def Dense : Prop := ∀ A ⊆ S, 3 ≤ A.card →
  ∃ R ⊆ A, 2 ≤ R.card ∧ J.IsClique (R : Set V) ∧
    ∀ t ∈ S, ∃ a ∈ R, ¬ J.Adj t a

/-- The non-neighbours of v other than v form a clique with no triangle:
a pair among them, together with v, must contain a maximal edge. -/
lemma nonneighbours (dense : Dense J S) (v : V) (hv : v ∈ S) :
    (S.filter (fun x => x ≠ v ∧ ¬ J.Adj v x)).card ≤ 2 := by
  let B := S.filter (fun x => x ≠ v ∧ ¬ J.Adj v x)
  have pair {x y : V} (hx : x ∈ B) (hy : y ∈ B) (xy : x ≠ y) :
      J.Adj x y ∧ ∀ t ∈ S, J.Adj t x → ¬ J.Adj t y := by
    obtain ⟨xs,xv,nx⟩ := mem_filter.mp hx
    obtain ⟨ys,yv,ny⟩ := mem_filter.mp hy
    obtain ⟨R,sub,sz,cl,maxc⟩ := dense {x,y,v}
      (insert_subset xs (insert_subset ys (singleton_subset_iff.mpr hv))) (by simp [xy,xv,yv])
    have nv : v ∉ R := by
      intro vr
      have only (a : V) (ha : a ∈ R) : a = v := by
        have h := sub ha
        simp only [mem_insert,mem_singleton] at h
        rcases h with rfl|rfl|h
        · exact (nx (cl vr ha (Ne.symm xv))).elim
        · exact (ny (cl vr ha (Ne.symm yv))).elim
        exact h
      obtain ⟨a,b,ha,hb,ne⟩ := one_lt_card_iff.mp sz
      exact ne ((only a ha).trans (only b hb).symm)
    have eq : R = {x,y} := by
      refine eq_of_subset_of_card_le ?_ (by simpa [xy] using sz)
      intro a ha
      have h := sub ha
      simp only [mem_insert,mem_singleton] at h ⊢
      exact h.imp_right fun h' => h'.resolve_right (fun e => nv (e ▸ ha))
    subst R
    refine ⟨cl (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) xy,?_⟩
    intro t ht tx ty
    obtain ⟨a,ha,na⟩ := maxc t ht
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact na tx
    exact na ty
  change B.card ≤ 2
  by_cases small : B.card ≤ 1
  · omega
  obtain ⟨x,y,hx,hy,xy⟩ := one_lt_card_iff.mp (lt_of_not_ge small)
  have sub : B ⊆ ({x,y} : Finset V) := by
    intro t ht
    by_contra miss
    simp only [mem_insert,mem_singleton,not_or] at miss
    exact (pair hx hy xy).2 t (mem_filter.mp ht).1
      (pair ht hx miss.1).1 (pair ht hy miss.2).1
  exact (card_le_card sub).trans (by simp [xy])

theorem at_most_five (dense : Dense J S) : S.card ≤ 5 := by
  rcases S.eq_empty_or_nonempty with rfl|⟨v,hv⟩
  · simp
  have low := nonneighbours J S dense v hv
  have upper : (S.filter (J.Adj v)).card ≤ 2 := by
    by_contra! large
    obtain ⟨R,sub,_,_,maxc⟩ := dense _ (filter_subset _ _) large
    obtain ⟨a,ha,na⟩ := maxc v hv
    exact na (mem_filter.mp (sub ha)).2
  have decomp := card_filter_add_card_filter_not (s := S) (J.Adj v)
  have eq : S.filter (fun x => x ≠ v ∧ ¬ J.Adj v x) =
      (S.filter (fun x => ¬ J.Adj v x)).erase v := by
    ext x
    simp [and_left_comm]
  rw [eq] at low
  have := card_erase_add_one (show v ∈ S.filter (fun x => ¬ J.Adj v x) from
    mem_filter.mpr ⟨hv,J.irrefl⟩)
  omega

/-- Isolated vertices can be charged twice, while other vertices cost one. -/
theorem priced (dense : Dense J S) (f : V → ℕ)
    (cap : ∀ a ∈ S, f a ≤ 2) (cheap : ∀ a b, J.Adj a b → f a ≤ 1) :
    ∑ a ∈ S, f a ≤ 5 := by
  by_cases any : ∃ v ∈ S, 1 < f v
  · obtain ⟨v,hv,high⟩ := any
    have bound := nonneighbours J S dense v hv
    have sub : S.erase v ⊆ S.filter (fun x => x ≠ v ∧ ¬ J.Adj v x) := by
      intro a ha
      obtain ⟨av,hs⟩ := mem_erase.mp ha
      exact mem_filter.mpr ⟨hs,av,fun e => (cheap v a e).not_gt high⟩
    have h1 := (card_le_card sub).trans bound
    have h2 := card_erase_add_one hv
    by_cases small : S.card ≤ 2
    · have h := sum_le_sum (s := S) (f := f) (g := fun _ => 2) cap
      rw [sum_const,smul_eq_mul] at h
      omega
    obtain ⟨R,rs,sz,cl,_⟩ := dense S Subset.rfl (by omega)
    obtain ⟨a,b,ha,hb,ne⟩ := one_lt_card_iff.mp sz
    have ha1 := cheap a b (cl ha hb ne)
    have h := sum_lt_sum (s := S) (f := f) (g := fun _ => 2) cap ⟨a,rs ha,by omega⟩
    rw [sum_const,smul_eq_mul] at h
    omega
  push Not at any
  have h := sum_le_sum (s := S) (f := f) (g := fun _ => 1) any
  rw [sum_const,smul_eq_mul,mul_one] at h
  exact h.trans (at_most_five J S dense)

end E151Next.HighSwap.Small
#print axioms E151Next.HighSwap.Small.priced
