import High13TwoStars
import High13SmallCore

namespace E151Next
open SimpleGraph Finset E151Bounded E151Bounded.Link11 OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (E : SimpleGraph (Fin n)) {U : Finset (Fin n)}

private lemma far_free {a b : Fin n} (sep : ∀ w, E.Adj a w → E.Adj b w → False)
    (q : Finset (Fin n)) (hq : E.IsBigMaximalClique q) :
    ¬ q ⊆ insert b (N E a) := by
  intro inc
  obtain ⟨x,hx,nax⟩ := escapes_neighbor E a q hq
  have bq : b ∈ q := by
    rcases mem_insert.mp (inc hx) with rfl|h
    · exact hx
    exact (nax ((memN E).mp h)).elim
  have pos : (q.erase b).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem bq]
    have := hq.2
    omega
  obtain ⟨w,hw⟩ := pos
  obtain ⟨wb,wq⟩ := mem_erase.mp hw
  exact sep w ((memN E).mp ((mem_insert.mp (inc wq)).resolve_left wb))
    (hq.1.1 bq wq (Ne.symm wb))

lemma far_independent (no : ¬ HasHit E) (minimal : ∀ D, D < E → HasHit D)
    (hm : U.card = 20) (inside : ∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ U)
    (out : ∀ v ∉ U, N E v = ∅)
    {u v : Fin n} (hu : u ∈ U) (hv : v ∈ U) (uv : u ≠ v)
    (sep : ∀ x, E.Adj u x → E.Adj v x → False)
    {s t : Fin n} (hs : s ∈ U) (ht : t ∈ U)
    (su : s ≠ u) (sv : s ≠ v) (tu : t ≠ u) (tv : t ≠ v)
    (us : ¬ E.Adj u s) (vs : ¬ E.Adj v s)
    (ut : ¬ E.Adj u t) (vt : ¬ E.Adj v t) : ¬ E.Adj s t := by
  intro st
  have un : ¬ E.Adj u v := by
    intro e
    obtain ⟨w,a,b⟩ := MinCore.triangular E no minimal e
    exact sep w a b
  let A := insert v (N E u)
  let B := insert u (N E v)
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro w a b
    rcases mem_insert.mp a with a|a <;> rcases mem_insert.mp b with b|b
    · exact uv (b.symm.trans a)
    · exact ((memN E).mp b).ne a.symm
    · exact ((memN E).mp a).ne b.symm
    exact sep w ((memN E).mp a) ((memN E).mp b)
  have inc : A ∪ B ⊆ U :=
    union_subset (insert_subset hv (inside u hu).2) (insert_subset hu (inside v hv).2)
  have size : (U \ (A ∪ B)).card ≤ 2 := by
    rw [card_sdiff_of_subset inc,card_union_of_disjoint dis]
    have ha : A.card = (N E u).card + 1 :=
      card_insert_of_notMem (fun h => un ((memN E).mp h))
    have hb : B.card = (N E v).card + 1 :=
      card_insert_of_notMem (fun h => un ((memN E).mp h).symm)
    have := (inside u hu).1
    have := (inside v hv).1
    omega
  have eq : ({s,t} : Finset (Fin n)) = U \ (A ∪ B) := by
    apply eq_of_subset_of_card_le
    · simp [A,B,insert_subset_iff,memN,hs,ht,su,sv,tu,tv,us,vs,ut,vt]
    simpa [st.ne] using size
  refine no_two_stars E no minimal A B s t out ?_ (far_free E sep)
    (far_free E (fun x => fun vx ux => sep x ux vx)) ⟨fun _ => False,Or.inl st⟩
  intro x hx nx
  by_contra miss
  exact nx (eq.symm ▸ mem_sdiff.mpr ⟨hx,miss⟩)

private lemma far_adjacent (no : ¬ HasHit E) (minimal : ∀ D, D < E → HasHit D)
    (hm : U.card = 20) (inside : ∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ U)
    (out : ∀ v ∉ U, N E v = ∅)
    {u v w : Fin n} (hu : u ∈ U) (hv : v ∈ U) (hw : w ∈ U)
    (uv : u ≠ v) (uw : u ≠ w)
    (fv : ∀ x, E.Adj u x → E.Adj v x → False)
    (fw : ∀ x, E.Adj u x → E.Adj w x → False) : ¬ E.Adj v w := by
  intro vw
  let I := (N E v).filter (fun x => ¬ E.Adj w x)
  obtain ⟨R,sub,_,block⟩ := MinCore.blocked E no minimal ⟨w,(memN E).mpr vw⟩
  apply block
  refine ⟨I,filter_subset _ _,?_,?_⟩
  · intro x hx y hy xy e
    change x ∈ I at hx
    change y ∈ I at hy
    have vx := (memN E).mp (mem_filter.mp hx).1
    have vy := (memN E).mp (mem_filter.mp hy).1
    have wx := (mem_filter.mp hx).2
    have wy := (mem_filter.mp hy).2
    have nvu : ¬ E.Adj v u := by
      intro vu
      obtain ⟨z,vz,uz⟩ := MinCore.triangular E no minimal vu
      exact fv z uz vz
    exact far_independent E no minimal hm inside out hu hw uw fw
      ((inside v hv).2 (mem_filter.mp hx).1) ((inside v hv).2 (mem_filter.mp hy).1)
      (fun xu => nvu (xu ▸ vx)) (fun xw => wy (xw ▸ sub e))
      (fun yu => nvu (yu ▸ vy)) (fun yw => wx (yw ▸ (sub e).symm))
      (fun ux => fv x ux vx) wx (fun uy => fv y uy vy) wy (sub e)
  intro q _ maxq
  left
  by_contra none
  have all (x : Fin n) (hx : x ∈ q) : E.Adj w x := by
    by_contra miss
    exact none ⟨x,hx,mem_filter.mpr ⟨maxq.1.1 hx,miss⟩⟩
  have cl : E.IsClique (↑(insert w q) : Set (Fin n)) := by
    intro x hx y hy xy
    rcases mem_insert.mp hx with e|xm <;> rcases mem_insert.mp hy with f|ym
    · exact (xy (e.trans f.symm)).elim
    · exact e.symm ▸ all y ym
    · exact f.symm ▸ (all x xm).symm
    exact maxq.1.2 xm ym xy
  have ins : insert w q ⊆ q := maxq.2
    ⟨insert_subset ((memN E).mpr vw) maxq.1.1,cl⟩ (subset_insert _ _)
  have wq : w ∈ q := ins (mem_insert_self _ _)
  exact (all w wq).ne rfl

/-- Distinct nonisolated vertices of a minimal obstruction cannot be twins.
The map identifying the two vertices takes maximal cliques to maximal
cliques of the graph obtained by removing one of their stars. -/
theorem no_twins (no : ¬ HasHit E) (minimal : ∀ D, D < E → HasHit D)
    {v w : Fin n} (ne : v ≠ w) (pos : (N E v).Nonempty)
    (twins : ∀ x, E.Adj v x ↔ E.Adj w x) : False := by
  let D : SimpleGraph (Fin n) := {
    Adj := fun a b => E.Adj a b ∧ a ≠ v ∧ b ≠ v
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have le : D ≤ E := fun _ _ h => h.1
  obtain ⟨x,xm⟩ := pos
  have lt : D < E := lt_of_le_not_ge le (fun h => (h ((memN E).mp xm)).2.1 rfl)
  obtain ⟨F,tf,hit⟩ := minimal D lt
  let f := fun y : Fin n => if y = v then w else y
  have nv (a : Fin n) : f a ≠ v := by
    unfold f
    split <;> first | exact ne.symm | assumption
  have twin (a b : Fin n) : E.Adj (f a) b ↔ E.Adj a b := by
    unfold f
    by_cases e : a = v
    · simpa only [e,if_true] using (twins b).symm
    rw [if_neg e]
  have same (a b : Fin n) : D.Adj (f a) (f b) ↔ E.Adj a b := by
    change E.Adj (f a) (f b) ∧ f a ≠ v ∧ f b ≠ v ↔ _
    rw [twin,E.adj_comm a (f b),twin,E.adj_comm b a]
    simp [nv]
  let R : SimpleGraph (Fin n) := {
    Adj := fun a b => F.Adj (f a) (f b)
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun _ h => h.ne rfl⟩ }
  apply no
  refine ⟨R,?_,?_⟩
  · intro t ht
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp ht
    exact tf {f a,f b,f c} (is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩)
  intro q hq
  have inj : Set.InjOn f (↑q : Set (Fin n)) := by
    intro a ha b hb eq
    by_contra neq
    exact ((same a b).mpr (hq.1.1 ha hb neq)).ne eq
  have good : D.IsBigMaximalClique (q.image f) := by
    refine ⟨⟨?_,?_⟩,by rw [card_image_of_injOn inj]; exact hq.2⟩
    · intro a ha b hb neq
      obtain ⟨i,im,rfl⟩ := mem_image.mp ha
      obtain ⟨j,jm,rfl⟩ := mem_image.mp hb
      exact (same i j).mpr (hq.1.1 im jm (fun e => neq (congrArg f e)))
    intro t ht inc y yt
    by_contra miss
    obtain ⟨b,bq,yb⟩ := escapes_neighbor E y q hq
    have fy : f b ∈ q.image f := mem_image_of_mem _ bq
    have ad : D.Adj y (f b) := ht yt (inc fy) (fun e => miss (e.symm ▸ fy))
    have eq : f y = y := if_neg ad.2.1
    exact yb ((same y b).mp (by rw [eq]; exact ad))
  obtain ⟨a,ha,b,hb,ab⟩ := hit _ good
  obtain ⟨i,im,rfl⟩ := mem_image.mp ha
  obtain ⟨j,jm,rfl⟩ := mem_image.mp hb
  exact ⟨i,im,j,jm,ab⟩

/-- For twenty vertices the relation of having no common neighbour
on distinct support vertices is a matching. -/
theorem far_matching (no : ¬ HasHit E) (minimal : ∀ D, D < E → HasHit D)
    (hm : U.card = 20) (inside : ∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ U)
    (out : ∀ v ∉ U, N E v = ∅)
    {u v w : Fin n} (hu : u ∈ U) (hv : v ∈ U) (hw : w ∈ U)
    (uv : u ≠ v) (uw : u ≠ w)
    (fv : ∀ x, E.Adj u x → E.Adj v x → False)
    (fw : ∀ x, E.Adj u x → E.Adj w x → False) : v = w := by
  by_contra ne
  have non := far_adjacent E no minimal hm inside out hu hv hw uv uw fv fw
  have miss (a : Fin n) (sep : ∀ x, E.Adj u x → E.Adj a x → False) : ¬ E.Adj u a := by
    intro ua
    obtain ⟨z,uz,az⟩ := MinCore.triangular E no minimal ua
    exact sep z uz az
  refine no_twins E no minimal ne (card_pos.mp (by have := (inside v hv).1; omega)) ?_
  intro x
  constructor
  · intro vx
    by_contra wx
    exact far_independent E no minimal hm inside out hu hw uw fw hv
      ((inside v hv).2 ((memN E).mpr vx)) uv.symm ne
      (fun e => miss v fv (e ▸ vx.symm)) (fun e => non (e ▸ vx))
      (miss v fv) (fun e => non e.symm) (fun ux => fv x ux vx) wx vx
  intro wx
  by_contra vx
  exact far_independent E no minimal hm inside out hu hv uv fv hw
    ((inside w hw).2 ((memN E).mpr wx)) uw.symm (Ne.symm ne)
    (fun e => miss w fw (e ▸ wx.symm)) (fun e => non (e ▸ wx.symm))
    (miss w fw) non (fun ux => fw x ux wx) vx wx

end E151Next
#print axioms E151Next.far_matching
