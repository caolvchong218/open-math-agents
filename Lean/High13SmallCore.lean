import High13MinCore

namespace E151Next

open SimpleGraph Finset E151Bounded E151Bounded.Link11 OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (E : SimpleGraph (Fin n)) {U : Finset (Fin n)}

/-- If two neighbourhoods are disjoint, each one can be enlarged by
the opposite centre and still cannot contain a big maximal clique. -/
private lemma enlarged_free {a b : Fin n} (sep : ∀ w, E.Adj a w → E.Adj b w → False)
    {q : Finset (Fin n)} (hq : E.IsBigMaximalClique q) :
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

/-- The two sides need only cover all but one vertex of the support.
Use the actual E-edges at w and delete all cut edges inside N(w).
A missed clique meeting both sides would lie in N(w), contradicting
maximality. -/
theorem star_cut_hit (A B : Finset (Fin n)) (w : Fin n)
    (out : ∀ v ∉ U, N E v = ∅)
    (cover : ∀ x ∈ U, x ≠ w → x ∈ A ∪ B)
    (freeA : ∀ q, E.IsBigMaximalClique q → ¬ q ⊆ A)
    (freeB : ∀ q, E.IsBigMaximalClique q → ¬ q ⊆ B) : HasHit E := by
  let F : SimpleGraph (Fin n) := {
    Adj := fun a b => E.Adj a b ∧ (a = w ∨ b = w ∨
      ((¬ (a ∈ A ↔ b ∈ A)) ∧ ¬ (E.Adj w a ∧ E.Adj w b)))
    symm := ⟨by
      rintro a b ⟨e,ha|hb|⟨d,h⟩⟩
      · exact ⟨e.symm,Or.inr (Or.inl ha)⟩
      · exact ⟨e.symm,Or.inl hb⟩
      exact ⟨e.symm,Or.inr (Or.inr ⟨fun i => d i.symm,fun p => h ⟨p.2,p.1⟩⟩)⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have cut {a b : Fin n} (e : F.Adj a b) (ha : a ≠ w) (hb : b ≠ w) :
      (¬ (a ∈ A ↔ b ∈ A)) ∧ ¬ (E.Adj w a ∧ E.Adj w b) :=
    (e.2.resolve_left ha).resolve_left hb
  have star {b c : Fin n} (wb : F.Adj w b) (wc : F.Adj w c) (bc : F.Adj b c) :
      False := (cut bc wb.ne.symm wc.ne.symm).2 ⟨wb.1,wc.1⟩
  refine ⟨F,?_,?_⟩
  · intro t ht
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp ht
    by_cases ha : a = w
    · subst a
      exact star ab ac bc
    by_cases hb : b = w
    · subst b
      exact star ab.symm bc ac
    by_cases hc : c = w
    · subst c
      exact star ac.symm bc.symm ab
    have i := (cut ab ha hb).1
    have j := (cut ac ha hc).1
    have k := (cut bc hb hc).1
    clear ab ac bc
    tauto
  · intro q hq
    by_contra miss
    have other (x : Fin n) (xq : x ∈ q) : ∃ y ∈ q, E.Adj x y := by
      have pos : (q.erase x).Nonempty := by
        apply card_pos.mp
        rw [card_erase_of_mem xq]
        have := hq.2
        omega
      obtain ⟨y,hy⟩ := pos
      obtain ⟨yx,yq⟩ := mem_erase.mp hy
      exact ⟨y,yq,hq.1.1 xq yq (Ne.symm yx)⟩
    have wq : w ∉ q := by
      intro h
      obtain ⟨y,yq,wy⟩ := other w h
      exact miss ⟨w,h,y,yq,wy,Or.inl rfl⟩
    have sub : q ⊆ A ∪ B := by
      intro x xq
      apply cover x _ (fun e => wq (e ▸ xq))
      by_contra hx
      obtain ⟨y,_,xy⟩ := other x xq
      have mem := (memN E).mpr xy
      rw [out x hx] at mem
      exact notMem_empty _ mem
    obtain ⟨x,hx,nwx⟩ := escapes_neighbor E w q hq
    have same (y : Fin n) (hy : y ∈ q) : x ∈ A ↔ y ∈ A := by
      by_contra diff
      have ne : x ≠ y := by rintro rfl; exact diff Iff.rfl
      exact miss ⟨x,hx,y,hy,hq.1.1 hx hy ne,
        Or.inr (Or.inr ⟨diff,fun h => nwx h.1⟩)⟩
    by_cases xa : x ∈ A
    · exact freeA q hq (fun y hy => (same y hy).mp xa)
    exact freeB q hq (fun y hy =>
      (mem_union.mp (sub hy)).resolve_left (fun ya => xa ((same y hy).mpr ya)))

/-- In a minimal obstruction with at most 19 nonisolated vertices,
any two distinct nonisolated vertices have a common neighbour.
Otherwise the two enlarged neighbourhoods give a cut and a star. -/
theorem small_common (no : ¬ HasHit E) (minimal : ∀ D, D < E → HasHit D)
    (size : U.card ≤ 19)
    (inside : ∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ U)
    (out : ∀ v ∉ U, N E v = ∅)
    {u v : Fin n} (hu : u ∈ U) (hv : v ∈ U) (ne : u ≠ v) :
    ∃ z ∈ U, E.Adj u z ∧ E.Adj v z := by
  by_contra none
  have sep : ∀ w, E.Adj u w → E.Adj v w → False :=
    fun w uw vw => none ⟨w,(inside u hu).2 ((memN E).mpr uw),uw,vw⟩
  have uv : ¬ E.Adj u v := by
    intro h
    obtain ⟨z,uz,vz⟩ := MinCore.triangular E no minimal h
    exact sep z uz vz
  let A := insert v (N E u)
  let B := insert u (N E v)
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro w a b
    rcases mem_insert.mp a with a|a <;> rcases mem_insert.mp b with b|b
    · exact ne (b.symm.trans a)
    · exact ((memN E).mp b).ne a.symm
    · exact ((memN E).mp a).ne b.symm
    exact sep w ((memN E).mp a) ((memN E).mp b)
  have inc : A ∪ B ⊆ U :=
    union_subset (insert_subset hv (inside u hu).2) (insert_subset hu (inside v hv).2)
  have sm : (U \ (A ∪ B)).card ≤ 1 := by
    rw [card_sdiff_of_subset inc,card_union_of_disjoint dis]
    have ha : A.card = (N E u).card + 1 :=
      card_insert_of_notMem (fun h => uv ((memN E).mp h))
    have hb : B.card = (N E v).card + 1 :=
      card_insert_of_notMem (fun h => uv ((memN E).mp h).symm)
    have := (inside u hu).1
    have := (inside v hv).1
    omega
  have existsW : ∃ w, ∀ x ∈ U, x ≠ w → x ∈ A ∪ B := by
    rcases (U \ (A ∪ B)).eq_empty_or_nonempty with emp|⟨w,hw⟩
    · refine ⟨u,?_⟩
      intro x hx _
      by_contra nox
      have h := mem_sdiff.mpr ⟨hx,nox⟩
      rw [emp] at h
      exact notMem_empty _ h
    refine ⟨w,?_⟩
    intro x hx xw
    by_contra nox
    exact xw (Finset.card_le_one.mp sm x (mem_sdiff.mpr ⟨hx,nox⟩) w hw)
  obtain ⟨w,cover⟩ := existsW
  exact no (star_cut_hit E A B w out cover (fun _ hq => enlarged_free E sep hq)
    (fun _ hq => enlarged_free E (a := v) (b := u) (fun x vx ux => sep x ux vx) hq))

/-- When every vertex has exactly eight neighbours in the core, all
these edges belong to E. The mixed link condition gives two common
neighbours for each such edge. -/
theorem small_two (G : SimpleGraph (Fin n)) (sub : E ≤ G)
    (no : ¬ HasHit E) (minimal : ∀ D, D < E → HasHit D)
    (inside : ∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ U)
    (eight : ∀ x ∈ U, (N G x ∩ U).card = 8) :
    ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → 2 ≤ ((N G u ∩ U).filter (G.Adj v)).card := by
  intro u hu v hv uv
  have eq : N E u = N G u ∩ U := by
    refine eq_of_subset_of_card_le (fun x hx => mem_inter.mpr
      ⟨(memN G).mpr (sub ((memN E).mp hx)),(inside u hu).2 hx⟩) ?_
    rw [eight u hu]
    exact (inside u hu).1
  have vn : v ∈ N E u := by rw [eq]; exact mem_inter.mpr ⟨(memN G).mpr uv,hv⟩
  obtain ⟨R,le,tf,blk⟩ := MinCore.blocked E no minimal (show (N E u).Nonempty from ⟨v,vn⟩)
  obtain ⟨K,ks,_,sz,mix⟩ := mixed_core E R le tf _ blk
  have e : K = N E u := eq_of_subset_of_card_le ks (by rw [eq,eight u hu]; exact sz)
  subst K
  rw [← eq]
  refine (mixed_degree E R le (mix v vn)).trans (card_le_card ?_)
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,sub (mem_filter.mp hx).2⟩

end E151Next

#print axioms E151Next.small_common
#print axioms E151Next.small_two
