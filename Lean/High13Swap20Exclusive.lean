import High13Swap20Pair

namespace E151Next
open SimpleGraph Finset E151Bounded OMA.R_Erdos151_erdos_151_R3
open scoped Classical
variable {n : ℕ} (E : SimpleGraph (Fin n)) {U : Finset (Fin n)}


private lemma all_active (t : Fin n) (q : Finset (Fin n)) (hq : E.IsBigMaximalClique q)
    (tq : t ∈ q) : ∃ x ∈ q, E.Adj t x ∧ True := by
  have pos : (q.erase t).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem tq]
    have := hq.2
    omega
  obtain ⟨x,xm⟩ := pos
  obtain ⟨xt,xq⟩ := mem_erase.mp xm
  exact ⟨x,xq,hq.1.1 tq xq xt.symm,trivial⟩

/-- A vertex with three or fewer neighbours outside the other star
must share at least ten neighbours with that star. -/
theorem two_stars_exclusive (no : ¬ HasHit E) (minimal : ∀ D, D < E → HasHit D)
    (A B : Finset (Fin n)) (s t : Fin n)
    (out : ∀ v ∉ U, N E v = ∅)
    (cover : ∀ x ∈ U, x ∉ ({s,t} : Finset (Fin n)) → x ∈ A ∪ B)
    (freeA : ∀ q, E.IsBigMaximalClique q → ¬ q ⊆ A)
    (freeB : ∀ q, E.IsBigMaximalClique q → ¬ q ⊆ B)
    (common : (N E s ∩ N E t).card ≤ 9) : 4 ≤ (N E s \ N E t).card := by
  by_contra! small
  let X := N E s \ N E t
  let C := N E s ∩ N E t
  have xm (a : Fin n) : a ∈ X ↔ E.Adj s a ∧ ¬ E.Adj t a := by simp [X,memN]
  have miss (a : Fin n) (ai : a ∈ X) : ∃ y ∈ X, y ≠ a ∧ ¬ E.Adj a y := by
    by_contra! all
    obtain ⟨sa,ta⟩ := (xm a).mp ai
    refine two_stars_custom E no A B s t out cover freeA freeB
      (fun z => z = a ∨ (E.Adj t z ∧ ¬ E.Adj a z)) (fun _ => True)
      ?_ (all_active E t) ?_
    · intro q hq sq
      obtain ⟨z,zq,az⟩ := escapes_neighbor E a q hq
      have sz := hq.1.1 sq zq (fun e => az (e ▸ sa.symm))
      refine ⟨z,zq,sz,?_⟩
      by_cases e : z = a
      · exact Or.inl e
      exact Or.inr ⟨by
        by_contra nt
        exact az (all z ((xm z).mpr ⟨sz,nt⟩) e),az⟩
    intro c _ tc pc _ z _ tz pz cz
    have za := pz.resolve_right (fun h => tz h.1)
    subst z
    rcases pc with e|⟨_,ac⟩
    · exact ta (e ▸ tc)
    exact ac cz.symm
  have exclusive : ∃ q, E.IsBigMaximalClique q ∧ s ∈ q ∧
      ∀ x ∈ q, E.Adj s x → ¬ E.Adj t x := by
    by_contra! h
    exact two_stars_custom E no A B s t out cover freeA freeB
      (E.Adj t) (fun _ => True) h (all_active E t) (fun _ _ _ _ _ _ _ n a => (n a).elim)
  obtain ⟨q,hq,sq,h⟩ := exclusive
  obtain ⟨x,xq,sx,_⟩ := all_active E s q hq sq
  obtain ⟨b,bq,sb,xb⟩ := Dense.third E no minimal hq sq xq sx.ne
  have sb' := hq.1.1 sq bq sb
  have xb' := hq.1.1 xq bq xb
  have tx := h x xq sx
  have tb := h b bq sb'
  have xi := (xm x).mpr ⟨sx,tx⟩
  have bi := (xm b).mpr ⟨sb',tb⟩
  obtain ⟨y,yi,yx,xy⟩ := miss x xi
  have yb : y ≠ b := fun e => xy (e.symm ▸ xb')
  have eq : ({x,b,y} : Finset (Fin n)) = X := by
    refine eq_of_subset_of_card_le (insert_subset xi (insert_subset bi (singleton_subset_iff.mpr yi))) ?_
    have sz : X.card ≤ 3 := by unfold X; omega
    simpa [xb,Ne.symm yx,Ne.symm yb] using sz
  have casesX (v : Fin n) (sv : E.Adj s v) (tv : ¬ E.Adj t v) : v = x ∨ v = b ∨ v = y := by
    have mv := (xm v).mpr ⟨sv,tv⟩
    rwa [← eq,mem_insert,mem_insert,mem_singleton] at mv
  obtain ⟨j,ji,jb,bj⟩ := miss b bi
  have jy : j = y := by
    rw [← eq,mem_insert,mem_insert,mem_singleton] at ji
    exact (ji.resolve_left (fun e => bj (e.symm ▸ xb'.symm))).resolve_left jb
  subst j
  have solo (v : Fin n) (sv : E.Adj s v) (tv : ¬ E.Adj t v) (yv : E.Adj y v) : False := by
    rcases casesX v sv tv with rfl|rfl|rfl
    · exact xy yv.symm
    · exact bj yv.symm
    exact yv.ne rfl
  obtain ⟨sy,ty⟩ := (xm y).mp yi
  let T (a : Fin n) := C ∩ (N E a ∩ N E y)
  have dis : Disjoint (T x) (T b) := by
    apply Finset.disjoint_left.mpr
    intro z zx zb
    have sc := (memN E).mp (mem_inter.mp (mem_inter.mp zx).1).1
    have xz := (memN E).mp (mem_inter.mp (mem_inter.mp zx).2).1
    have bz := (memN E).mp (mem_inter.mp (mem_inter.mp zb).2).1
    obtain ⟨w,wq,zw⟩ := escapes_neighbor E z q hq
    have sw : s ≠ w := fun e => zw (e ▸ sc.symm)
    have edge := hq.1.1 sq wq sw
    rcases casesX w edge (h w wq edge) with rfl|rfl|rfl
    · exact zw xz.symm
    · exact zw bz.symm
    exact xy (hq.1.1 xq wq (Ne.symm yx))
  have union : T x ∪ T b ⊆ C := union_subset inter_subset_left inter_subset_left
  have limit := (card_le_card union).trans common
  rw [card_union_of_disjoint dis] at limit
  by_cases sm : (T x).card ≤ 4
  · refine star_pair_colored E no minimal A B s t out cover freeA freeB sx tx sy ty solo ?_ sm
    intro v sv tv vx vy
    exact ((casesX v sv tv).resolve_left vx |>.resolve_right vy).symm ▸ xb'
  refine star_pair_colored E no minimal A B s t out cover freeA freeB sb' tb sy ty solo ?_
    (show (T b).card ≤ 4 by omega)
  intro v sv tv vb vy
  exact ((casesX v sv tv).resolve_right (fun e => e.elim vb vy)).symm ▸ xb'.symm

end E151Next
#print axioms E151Next.two_stars_exclusive
