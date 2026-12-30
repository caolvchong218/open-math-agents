import High13OutsideCycle
import High13Swap20Exclusive
import High13Swap20Budget

namespace E151Next
open SimpleGraph Finset E151Bounded OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G E : SimpleGraph (Fin n)) {U : Finset (Fin n)}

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


/-- Any two omitted stars require at least ten neighbours each.
Five common neighbours give a chordless odd cycle, and otherwise
there are at least four exclusive neighbours. -/
theorem two_stars_ten (no : ¬ HasHit E) (minimal : ∀ D, D < E → HasHit D)
    (A B : Finset (Fin n)) (s t : Fin n)
    (out : ∀ v ∉ U, N E v = ∅)
    (cover : ∀ x ∈ U, x ∉ ({s,t} : Finset (Fin n)) → x ∈ A ∪ B)
    (freeA : ∀ C, E.IsBigMaximalClique C → ¬ C ⊆ A)
    (freeB : ∀ C, E.IsBigMaximalClique C → ¬ C ⊆ B) :
    10 ≤ (N E s).card := by
  have lo := two_stars_five E no minimal A B s t out cover freeA freeB
  by_cases eq : (N E s ∩ N E t).card = 5
  · exact FiveStars.degree_ten E no minimal A B s t out cover freeA freeB eq
  have le := card_le_card (show N E s ∩ N E t ⊆ N E s from inter_subset_left)
  by_contra! small
  have ex := two_stars_exclusive E no minimal A B s t out cover freeA freeB (by omega)
  have sp := card_sdiff_add_card_inter (N E s) (N E t)
  omega

theorem small_common20 (D : NearFlow.Data G U) (hn : n = 61) (hm : U.card = 20)
    (lower : 24 * U.card ≤ ∑ u ∈ U, linkSum G u)
    (_sub : E ≤ G) (no : ¬ HasHit E) (minimal : ∀ K, K < E → HasHit K)
    (inside0 : ∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ links G U u)
    (out : ∀ v ∉ U, N E v = ∅)
    {u v : Fin n} (hu : u ∈ U) (hv : v ∈ U) (ne : u ≠ v) :
    ∃ z ∈ U, E.Adj u z ∧ E.Adj v z := by
  have inside (x : Fin n) (hx : x ∈ U) : 8 ≤ (N E x).card ∧ N E x ⊆ U :=
    ⟨(inside0 x hx).1,(inside0 x hx).2.trans (links_core G U x)⟩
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
  have sm : (U \ (A ∪ B)).card ≤ 2 := by
    rw [card_sdiff_of_subset inc,card_union_of_disjoint dis]
    have ha : A.card = (N E u).card + 1 :=
      card_insert_of_notMem (fun h => uv ((memN E).mp h))
    have hb : B.card = (N E v).card + 1 :=
      card_insert_of_notMem (fun h => uv ((memN E).mp h).symm)
    have := (inside u hu).1
    have := (inside v hv).1
    omega
  by_cases two : (U \ (A ∪ B)).card = 2
  · obtain ⟨s,t,st,pair⟩ := card_eq_two.mp two
    have cleanA (q : Finset (Fin n)) (hq : E.IsBigMaximalClique q) : ¬ q ⊆ A :=
      enlarged_free E sep hq
    have cleanB (q : Finset (Fin n)) (hq : E.IsBigMaximalClique q) : ¬ q ⊆ B :=
      enlarged_free E (a := v) (b := u) (fun x vx ux => sep x ux vx) hq
    have cover (x : Fin n) (hx : x ∈ U) (nx : x ∉ ({s,t} : Finset (Fin n))) :
        x ∈ A ∪ B := by
      by_contra miss
      exact nx (pair ▸ mem_sdiff.mpr ⟨hx,miss⟩)
    have su : s ∈ U :=
      (mem_sdiff.mp (show s ∈ U \ (A ∪ B) by rw [pair]; simp)).1
    have tu : t ∈ U :=
      (mem_sdiff.mp (show t ∈ U \ (A ∪ B) by rw [pair]; simp)).1
    have first := two_stars_ten E no minimal A B s t out cover cleanA cleanB
    have second := two_stars_ten E no minimal A B t s out
      (by rw [show ({t,s} : Finset (Fin n)) = {s,t} by ext; simp [or_comm]]; exact cover)
      cleanA cleanB
    exact NearFlow.no_heavy20 G D hn hm lower su tu st
      (first.trans (card_le_card (inside0 s su).2)) (second.trans (card_le_card (inside0 t tu).2))
  have sm : (U \ (A ∪ B)).card ≤ 1 := by omega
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

end E151Next
#print axioms E151Next.small_common20
