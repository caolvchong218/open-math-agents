import High14LowerTwenty

namespace E151Next.Frontier14
open SimpleGraph Finset E151Bounded E151Bounded.Link11 HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside
open scoped Classical

variable {n : ℕ} (G E : SimpleGraph (Fin n)) {U : Finset (Fin n)}

/-- A single shared neighbour cannot produce a maximal clique in an
extended neighbourhood, because no edge of the minimal support is bare. -/
private lemma add_opposite (no : ¬ HasHit E) (minimal : ∀ K, K < E → HasHit K)
    {a b : Fin n} (few : (N E a ∩ N E b).card ≤ 1)
    {q : Finset (Fin n)} (hq : E.IsBigMaximalClique q) :
    ¬ q ⊆ insert b (N E a) := by
  intro inc
  obtain ⟨x,hx,nax⟩ := escapes_neighbor E a q hq
  have bq : b ∈ q := by
    rcases mem_insert.mp (inc hx) with rfl|h
    · exact hx
    exact (nax ((memN E).mp h)).elim
  have mem {w : Fin n} (wq : w ∈ q) (wb : w ≠ b) : w ∈ N E a ∩ N E b :=
    mem_inter.mpr ⟨(mem_insert.mp (inc wq)).resolve_left wb,
      (memN E).mpr (hq.1.1 bq wq wb.symm)⟩
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (q.erase b).card by
    rw [card_erase_of_mem bq]; have := hq.2; omega)
  obtain ⟨yb,yq⟩ := mem_erase.mp hy
  obtain ⟨u,bu,yu⟩ := MinCore.triangular E no minimal (hq.1.1 bq yq yb.symm)
  obtain ⟨w,wq,nw⟩ := escapes_neighbor E u q hq
  have wb : w ≠ b := by rintro rfl; exact nw bu.symm
  have wy := Finset.card_le_one.mp few _ (mem wq wb) _ (mem yq yb)
  exact nw (wy.symm ▸ yu.symm)

/-- With at most three units of total shortfall, at most one support
vertex has degree at least ten. The two-star obstruction then rules out
a disjoint pair of large neighbourhoods even after extending both. -/
lemma no_two_short (D : Frontier14.Data G U)
    (sub : E ≤ G) (no : ¬ HasHit E) (minimal : ∀ K, K < E → HasHit K)
    (inside : ∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ links G U u)
    (out : ∀ v ∉ U, N E v = ∅) (cap : (∑ x ∈ U, short14 G U x) ≤ 3)
    (A B : Finset (Fin n)) (cleanA : ∀ q, E.IsBigMaximalClique q → ¬ q ⊆ A)
    (cleanB : ∀ q, E.IsBigMaximalClique q → ¬ q ⊆ B)
    (hu : U.Nonempty) : 3 ≤ (U \ (A ∪ B)).card := by
  by_contra! small
  by_cases two : (U \ (A ∪ B)).card = 2
  · obtain ⟨s,t,st,pair⟩ := card_eq_two.mp two
    have cover (x : Fin n) (hx : x ∈ U) (nx : x ∉ ({s,t} : Finset (Fin n))) : x ∈ A ∪ B := by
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
    have total := sum_le_sum_of_subset (f := short14 G U)
      (show ({s,t} : Finset (Fin n)) ⊆ U from insert_subset su (singleton_subset_iff.mpr tu))
    rw [sum_pair st] at total
    have big (x : Fin n) (hx : x ∈ U) (hi : 10 ≤ (N E x).card) : 2 ≤ short14 G U x := by
      have le := (card_le_card (inside x hx).2).trans
        (card_le_card (show links G U x ⊆ N G x ∩ U from fun _ h =>
          mem_inter.mpr ⟨links_sub G U x h,links_core G U x h⟩))
      have sp := Outside.split_degree G U x
      have d := D.degree x
      unfold short14
      omega
    have := big s su first
    have := big t tu second
    omega
  have sm : (U \ (A ∪ B)).card ≤ 1 := by omega
  obtain ⟨u,_⟩ := hu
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
  exact no (star_cut_hit E A B w out cover cleanA cleanB)

lemma low_pair (D : Frontier14.Data G U)
    (sub : E ≤ G) (no : ¬ HasHit E) (minimal : ∀ K, K < E → HasHit K)
    (inside : ∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ links G U u)
    (out : ∀ v ∉ U, N E v = ∅) (cap : (∑ x ∈ U, short14 G U x) ≤ 3)
    (size : U.card ≤ 19)
    {u v : Fin n} (hu : u ∈ U) (hv : v ∈ U) (low : short14 G U u = 0) :
    2 ≤ ((N G u ∩ U).filter (G.Adj v)).card := by
  have small : (N E u).card = 8 := by
    have le := (card_le_card (inside u hu).2).trans
      (card_le_card (show links G U u ⊆ N G u ∩ U from fun _ h =>
        mem_inter.mpr ⟨links_sub G U u h,links_core G U u h⟩))
    have sp := Outside.split_degree G U u
    have d := D.degree u
    have h := (inside u hu).1
    unfold short14 at low
    omega
  have core (x : Fin n) (hx : x ∈ U) : N E x ⊆ U :=
    (inside x hx).2.trans (links_core G U x)
  suffices h : 2 ≤ (N E u ∩ N E v).card by
    refine h.trans (card_le_card ?_)
    intro x hx
    obtain ⟨xu,xv⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr (sub ((memN E).mp xu)),core u hu xu⟩,
      sub ((memN E).mp xv)⟩
  by_cases eq : u = v
  · subst v
    rw [inter_self,small]
    decide
  by_cases adj : E.Adj u v
  · have vn := (memN E).mpr adj
    obtain ⟨R,le,tf,blk⟩ := MinCore.blocked E no minimal (show (N E u).Nonempty from ⟨v,vn⟩)
    obtain ⟨K,ks,_,sz,mix⟩ := mixed_core E R le tf _ blk
    have eq : K = N E u := eq_of_subset_of_card_le ks (by omega)
    subst K
    refine (mixed_degree E R le (mix v vn)).trans (card_le_card ?_)
    intro x hx
    exact mem_inter.mpr ⟨(mem_filter.mp hx).1,(memN E).mpr (mem_filter.mp hx).2⟩
  by_contra! few
  let A := insert v (N E u)
  let B := insert u (N E v)
  have le : (N E u ∩ N E v).card ≤ 1 := by omega
  have enough := no_two_short G E D sub no minimal inside out cap A B
    (fun _ h => add_opposite E no minimal le h)
    (fun _ h => add_opposite E no minimal (by rw [inter_comm]; exact le) h) ⟨u,hu⟩
  have inc : A ∪ B ⊆ U :=
    union_subset (insert_subset hv (core u hu)) (insert_subset hu (core v hv))
  have smallInt : A ∩ B ⊆ N E u ∩ N E v := by
    intro w hw
    obtain ⟨aw,bw⟩ := mem_inter.mp hw
    rcases mem_insert.mp aw with a|a <;> rcases mem_insert.mp bw with b|b
    · exact (eq (b.symm.trans a)).elim
    · exact (((memN E).mp b).ne a.symm).elim
    · exact (((memN E).mp a).ne b.symm).elim
    exact mem_inter.mpr ⟨a,b⟩
  have := card_le_card smallInt
  have := card_union_add_card_inter A B
  rw [card_sdiff_of_subset inc] at enough
  have ha : A.card = (N E u).card + 1 := card_insert_of_notMem (fun h => adj ((memN E).mp h))
  have hb : B.card = (N E v).card + 1 := card_insert_of_notMem (fun h => adj ((memN E).mp h).symm)
  have := (inside v hv).1
  omega

end E151Next.Frontier14
#print axioms E151Next.Frontier14.low_pair
