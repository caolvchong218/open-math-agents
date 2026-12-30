import High13Free
import High13Reverse
import High13SwapLoss

namespace E151Next.Outside
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n d : ℕ} (G : SimpleGraph (Fin n)) {U S : Finset (Fin n)} {z : Fin n}

/-- Discard a neighbour w of the exterior vertex z if zw is bare
and every edge from w back to the core is triangular. -/
def Discardable (U : Finset (Fin n)) (z w : Fin n) : Prop :=
  Bare G z w ∧ ∀ u ∈ U, ¬ Bare G u w

/-- The retained neighbours of z include all the vertices of a maximal
clique newly created by inserting a core vertex u, except u itself. -/
private lemma kept (cover : ∀ w ∈ N G z, w ∉ S → Discardable G U z w)
    {u : Fin n} (hu : u ∈ U) {q : Finset (Fin n)}
    (hq : G.IsBigMaximalClique q) (sub : q ⊆ insert u (N G z)) :
    u ∈ q ∧ ∀ w ∈ q, w ≠ u → w ∈ S ∧ G.Adj u w := by
  have uq : u ∈ q := by
    obtain ⟨w,wq,nzw⟩ := escapes_neighbor G z q hq
    rcases mem_insert.mp (sub wq) with h|h
    · exact h ▸ wq
    exact (nzw ((memN G).mp h)).elim
  refine ⟨uq,?_⟩
  intro w wq wu
  have uw := hq.1.1 uq wq wu.symm
  refine ⟨?_,uw⟩
  by_contra no
  obtain ⟨bare,notBare⟩ := cover w ((mem_insert.mp (sub wq)).resolve_left wu) no
  apply notBare u hu
  refine ⟨uw,?_⟩
  intro x ux wx
  obtain ⟨a,aq,nxa⟩ := escapes_neighbor G x q hq
  have au : a ≠ u := by rintro rfl; exact nxa ux.symm
  have aw : a ≠ w := by rintro rfl; exact nxa wx.symm
  have za := (memN G).mp ((mem_insert.mp (sub aq)).resolve_left au)
  exact bare.2 a za (hq.1.1 wq aq aw.symm)

private lemma witness (cover : ∀ w ∈ N G z, w ∉ S → Discardable G U z w)
    {u : Fin n} (hu : u ∈ U) {q : Finset (Fin n)}
    (hq : G.IsBigMaximalClique q) (sub : q ⊆ insert u (N G z)) :
    ∃ w ∈ q, w ∈ S.filter (G.Adj u) := by
  obtain ⟨uq,active⟩ := kept G cover hu hq sub
  have ne : (q.erase u).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem uq]
    have := hq.2
    omega
  obtain ⟨w,hw⟩ := ne
  obtain ⟨wu,wq⟩ := mem_erase.mp hw
  exact ⟨w,wq,mem_filter.mpr (active w wq wu)⟩

private lemma live {u : Fin n} (hz : z ∉ U)
    (hu : u ∈ ((U \ N G z) \ freeSet G z)) :
    ∃ q, G.IsBigMaximalClique q ∧ q ⊆ insert u (N G z) := by
  obtain ⟨hs,nf⟩ := mem_sdiff.mp hu
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hs
  have ho : u ∈ outer G z := mem_filter.mpr
    ⟨mem_univ _,fun h => hz (h ▸ hu),
      fun adj => hn ((memN G).mpr adj)⟩
  exact not_not.mp (fun e => nf (mem_filter.mpr ⟨ho,e⟩))

/-- The live vertices with just one retained witness w all mark w,
and the corresponding edge to w is bare. -/
private lemma sole (cover : ∀ w ∈ N G z, w ∉ S → Discardable G U z w)
    (hz : z ∉ U) {u w : Fin n} (hu : u ∈ ((U \ N G z) \ freeSet G z))
    (one : S.filter (G.Adj u) = {w}) :
    Bare G u w ∧ Marks G z u w := by
  have core := (mem_sdiff.mp (mem_sdiff.mp hu).1).1
  have uw : G.Adj u w := (mem_filter.mp (show w ∈ S.filter (G.Adj u) by simp [one])).2
  have mark : Marks G z u w := by
    refine ⟨uw,?_⟩
    intro q hq sub
    obtain ⟨a,aq,hw⟩ := witness G cover core hq sub
    rw [one,mem_singleton] at hw
    exact hw ▸ aq
  refine ⟨⟨uw,?_⟩,mark⟩
  intro x ux wx
  obtain ⟨q,hq,sub⟩ := live G hz hu
  obtain ⟨a,aq,nxa⟩ := escapes_neighbor G x q hq
  have au : a ≠ u := by rintro rfl; exact nxa ux.symm
  have hw := mem_filter.mpr ((kept G cover core hq sub).2 a aq au)
  rw [one,mem_singleton] at hw
  exact nxa (hw.symm ▸ wx.symm)

private lemma column (bad : ¬ G.cliqueTransversalNumber ≤ n - (d+1))
    (cover : ∀ w ∈ N G z, w ∉ S → Discardable G U z w)
    (hz : z ∉ U) {w : Fin n} (hw : w ∈ N G z) :
    ((((U \ N G z) \ freeSet G z).filter fun u => S.filter (G.Adj u) = {w})).card ≤
      d + 1 - (N G z).card := by
  let B := ((U \ N G z) \ freeSet G z).filter fun u => S.filter (G.Adj u) = {w}
  have marked (u : Fin n) (hu : u ∈ B) : Bare G u w ∧ Marks G z u w :=
    sole G cover hz (mem_filter.mp hu).1 (mem_filter.mp hu).2
  have dis : Disjoint B ((N G z).erase w) := disjoint_left.mpr fun _ hb hn =>
    (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hb).1).1).2 (mem_of_mem_erase hn)
  change B.card ≤ _
  by_contra! big
  have sz : d + 1 ≤ (B ∪ (N G z).erase w).card := by
    rw [card_union_of_disjoint dis,card_erase_of_mem hw]
    omega
  obtain ⟨q,hq,sub⟩ := large_set G bad _ sz
  obtain ⟨u,uq,nzu⟩ := escapes_neighbor G z q hq
  have ub := (mem_union.mp (sub uq)).resolve_right
    (fun h => nzu ((memN G).mp (mem_of_mem_erase h)))
  have wq := (marked u ub).2.2 q hq (by
    intro v vq
    rcases mem_union.mp (sub vq) with vb|vn
    · by_cases vu : v = u
      · exact mem_insert.mpr (.inl vu)
      exact ((marked u ub).1.2 v (hq.1.1 uq vq (Ne.symm vu)) (marked v vb).1.1.symm).elim
    exact mem_insert_of_mem (mem_of_mem_erase vn))
  rcases mem_union.mp (sub wq) with wb|wn
  · exact (marked w wb).1.1.ne rfl
  exact (mem_erase.mp wn).1 rfl

/-- Each core vertex outside N(z) which is not free requires two
retained incidences, unless it belongs to a bounded single column. -/
theorem live_bound (bad : ¬ G.cliqueTransversalNumber ≤ n - (d+1))
    (hz : z ∉ U) (sub : S ⊆ N G z)
    (cover : ∀ w ∈ N G z, w ∉ S → Discardable G U z w) :
    2 * ((U \ N G z) \ freeSet G z).card ≤
      (∑ w ∈ S, (N G w ∩ U).card) + S.card * (d + 1 - (N G z).card) := by
  let A := (U \ N G z) \ freeSet G z
  have core : A ⊆ U := fun _ h => (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have row (u : Fin n) (hu : u ∈ A) :
      2 ≤ (S.filter (G.Adj u)).card +
        (∑ w ∈ S, if S.filter (G.Adj u) = {w} then 1 else 0) := by
    obtain ⟨q,hq,sq⟩ := live G hz hu
    obtain ⟨w,_,hw⟩ := witness G cover (core hu) hq sq
    have pos := card_pos.mpr (show (S.filter (G.Adj u)).Nonempty from ⟨w,hw⟩)
    by_cases two : 2 ≤ (S.filter (G.Adj u)).card
    · omega
    obtain ⟨a,one⟩ := card_eq_one.mp (show (S.filter (G.Adj u)).card = 1 by omega)
    have ha : a ∈ S := (mem_filter.mp (show a ∈ S.filter (G.Adj u) by simp [one])).1
    have ge : 1 ≤ ∑ w ∈ S, if S.filter (G.Adj u) = {w} then 1 else 0 := by
      rw [← card_filter]
      exact card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,one⟩⟩
    omega
  have first : (∑ u ∈ A, (S.filter (G.Adj u)).card) ≤ ∑ w ∈ S, (N G w ∩ U).card := by
    simp only [card_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro w _
    rw [← card_filter]
    apply card_le_card
    intro u hu
    obtain ⟨ha,uw⟩ := mem_filter.mp hu
    exact mem_inter.mpr ⟨(memN G).mpr uw.symm,core ha⟩
  have second : (∑ u ∈ A, ∑ w ∈ S, if S.filter (G.Adj u) = {w} then 1 else 0)
      ≤ S.card * (d + 1 - (N G z).card) := by
    rw [sum_comm]
    trans ∑ _w ∈ S, (d + 1 - (N G z).card)
    · apply sum_le_sum
      intro w hw
      rw [← card_filter]
      exact column G bad cover hz (sub hw)
    · simp
  have h := sum_le_sum (s := A) row
  rw [sum_const,smul_eq_mul,sum_add_distrib] at h
  rw [Nat.mul_comm 2]
  exact h.trans (Nat.add_le_add first second)

theorem full_bound (bad : ¬ G.cliqueTransversalNumber ≤ n - (d+1))
    (hz : z ∉ U) (hd : (N G z).card = d) (sub : S ⊆ N G z)
    (cover : ∀ w ∈ N G z, w ∉ S → Discardable G U z w) :
    2 * (U \ N G z).card ≤ (∑ w ∈ S, (N G w ∩ U).card) + S.card := by
  have emp : freeSet G z = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨ho,neg⟩ := mem_filter.mp hu
    have out : u ∉ N G z := fun h => (mem_filter.mp ho).2.2 ((memN G).mp h)
    exact neg (large_set G bad _ (by rw [card_insert_of_notMem out,hd]))
  have h := live_bound G bad hz sub cover
  rw [emp,sdiff_empty,hd] at h
  simpa using h

end E151Next.Outside

#print axioms E151Next.Outside.live_bound
#print axioms E151Next.Outside.full_bound

namespace E151Next.Outside
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n d : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

private lemma split_card (U : Finset (Fin n)) (x : Fin n) :
    (N G x ∩ Uᶜ).card + (N G x ∩ U).card = (N G x).card := by
  have h : N G x ∩ Uᶜ = N G x \ (N G x ∩ U) := by ext; simp
  rw [h,card_sdiff_of_subset inter_subset_left]
  exact Nat.sub_add_cancel (card_le_card inter_subset_left)

private lemma sum_walk (U : Finset (Fin n)) (f : Fin n → ℕ) :
    (∑ z ∈ Uᶜ, ∑ w ∈ N G z ∩ Uᶜ, f w) =
      ∑ w ∈ Uᶜ, (N G w ∩ Uᶜ).card * f w := by
  have eq (z : Fin n) : N G z ∩ Uᶜ = (Uᶜ).filter (G.Adj z) := by
    ext w
    simp [memN,and_comm]
  simp only [eq, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  trans ∑ z ∈ Uᶜ, if G.Adj w z then f w else 0
  · exact sum_congr rfl fun z _ => by rw [G.adj_comm]
  rw [← sum_filter,sum_const,smul_eq_mul]

private lemma cut_size (deg : ∀ u, (N G u).card ≤ 12)
    (K : CoreData G U) : (∑ z ∈ Uᶜ, (N G z ∩ U).card) ≤ 4 * U.card := by
  have eq (x : Fin n) (T : Finset (Fin n)) :
      (N G x ∩ T).card = ∑ y ∈ T, if G.Adj x y then 1 else 0 := by
    rw [← card_filter]
    apply congrArg Finset.card
    ext y
    simp [memN,and_comm]
  simp only [eq]
  rw [sum_comm]
  trans ∑ _u ∈ U, (4 : ℕ)
  · apply sum_le_sum
    intro u hu
    have sub : links G U u ⊆ N G u ∩ U :=
      fun _ h => mem_inter.mpr ⟨links_sub G U u h,links_core G U u h⟩
    have he : (∑ z ∈ Uᶜ, if G.Adj z u then 1 else 0) = (N G u ∩ Uᶜ).card := by
      rw [eq]
      exact sum_congr rfl fun z _ => by rw [G.adj_comm]
    rw [he]
    have := (K.eight u hu).trans (card_le_card sub)
    have h := split_card G U u
    have := deg u
    omega
  simp [Nat.mul_comm]

/-- Summing in the reverse direction exposes a quadratic penalty for each
exterior vertex with many core neighbours. -/
theorem reverse_sum (bad : ¬ G.cliqueTransversalNumber ≤ n - (d+1))
    (cut : ∀ z ∉ U, ∀ w ∈ N G z ∩ U, Discardable G U z w) :
    2 * U.card * (Uᶜ).card ≤
      ∑ z ∈ Uᶜ, (2 * (N G z ∩ U).card +
        2 * (freeSet G z ∩ U).card + (N G z ∩ Uᶜ).card *
          ((N G z ∩ U).card + (d + 1 - (N G z).card))) := by
  let t := fun z => (N G z ∩ U).card
  let e := fun z => (N G z ∩ Uᶜ).card
  let f := fun z => (freeSet G z ∩ U).card
  have row (z : Fin n) (hz : z ∈ Uᶜ) :
      2 * U.card ≤ 2 * t z + 2 * f z +
        ((∑ w ∈ N G z ∩ Uᶜ, t w) + e z * (d+1 - (N G z).card)) := by
    have main := live_bound G bad (mem_compl.mp hz) (S := N G z ∩ Uᶜ)
      inter_subset_left (by
        intro w hw miss
        exact cut z (mem_compl.mp hz) w (mem_inter.mpr
          ⟨hw,not_not.mp (fun h => miss (mem_inter.mpr ⟨hw,mem_compl.mpr h⟩))⟩))
    have p1 := card_sdiff_add_card_inter U (N G z)
    rw [inter_comm] at p1
    have p2 := card_sdiff_add_card_inter (U \ N G z) (freeSet G z)
    have sub : (U \ N G z) ∩ freeSet G z ⊆ freeSet G z ∩ U :=
      fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).2,(mem_sdiff.mp (mem_inter.mp h).1).1⟩
    have := card_le_card sub
    unfold t e f
    omega
  have total := sum_le_sum (s := Uᶜ) row
  rw [sum_const,smul_eq_mul,Nat.mul_comm (Uᶜ).card,sum_add_distrib,sum_add_distrib
    (f := fun z => ∑ w ∈ N G z ∩ Uᶜ, t w),sum_walk G U t] at total
  simp only [mul_add,sum_add_distrib] at total ⊢
  exact total

end E151Next.Outside

#print axioms E151Next.Outside.reverse_sum
