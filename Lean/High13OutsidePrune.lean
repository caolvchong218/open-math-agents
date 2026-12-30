import High13OutsideFour
import High13Swap23Defs

namespace E151Next.NearFlow
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.Outside.Counting E151Next.Outside.Global
open E151Next.Outside.Joint
open scoped Classical

variable {n d : ℕ} (G : SimpleGraph (Fin n)) {U S : Finset (Fin n)} {z : Fin n}

namespace Pruned

/-- The retained neighbours of z include all the vertices of a maximal
clique newly created by inserting a core vertex u, except u itself. -/
private lemma kept (cover : ∀ w ∈ N G z, w ∉ S → (∀ x ∈ U, ¬ G.Adj w x) ∨ Discardable G U z w)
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
  obtain ⟨bare,notBare⟩ := (cover w ((mem_insert.mp (sub wq)).resolve_left wu) no).resolve_left
    (fun empty => empty u hu uw.symm)
  apply notBare u hu
  refine ⟨uw,?_⟩
  intro x ux wx
  obtain ⟨a,aq,nxa⟩ := escapes_neighbor G x q hq
  have au : a ≠ u := by rintro rfl; exact nxa ux.symm
  have aw : a ≠ w := by rintro rfl; exact nxa wx.symm
  have za := (memN G).mp ((mem_insert.mp (sub aq)).resolve_left au)
  exact bare.2 a za (hq.1.1 wq aq aw.symm)

private lemma witness (cover : ∀ w ∈ N G z, w ∉ S → (∀ x ∈ U, ¬ G.Adj w x) ∨ Discardable G U z w)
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
private lemma sole (cover : ∀ w ∈ N G z, w ∉ S → (∀ x ∈ U, ¬ G.Adj w x) ∨ Discardable G U z w)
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
    (cover : ∀ w ∈ N G z, w ∉ S → (∀ x ∈ U, ¬ G.Adj w x) ∨ Discardable G U z w)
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
private lemma live_bound (bad : ¬ G.cliqueTransversalNumber ≤ n - (d+1))
    (hz : z ∉ U) (sub : S ⊆ N G z)
    (cover : ∀ w ∈ N G z, w ∉ S → (∀ x ∈ U, ¬ G.Adj w x) ∨ Discardable G U z w) :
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

private lemma full_bound (bad : ¬ G.cliqueTransversalNumber ≤ n - (d+1))
    (hz : z ∉ U) (hd : (N G z).card = d) (sub : S ⊆ N G z)
    (cover : ∀ w ∈ N G z, w ∉ S → (∀ x ∈ U, ¬ G.Adj w x) ∨ Discardable G U z w) :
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


/-- Only retained labels and occupied exterior columns can witness a live row. -/
lemma occupied (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 12) :
    8*(bareLabels G U z).card ≤ spill G U z +
      (∑ x ∈ bareLabels G U z, bareCore G U x) + cross G U z +
      (∑ w ∈ N G z ∩ Uᶜ, (N G w ∩ U).card) := by
  let B := (N G z ∩ U).filter (fun x => ¬ Bare G z x)
  let X := (N G z ∩ Uᶜ).filter (fun w => 0 < (N G w ∩ U).card)
  let S := B ∪ X
  have sc : S ⊆ columns G U z := by
    intro w hw
    rcases mem_union.mp hw with bw|xw
    · obtain ⟨m,no⟩ := mem_filter.mp bw
      exact mem_sdiff.mpr ⟨(mem_inter.mp m).1,fun h => no (mem_filter.mp h).2⟩
    obtain ⟨nw,out⟩ := mem_inter.mp (mem_filter.mp xw).1
    exact mem_sdiff.mpr ⟨nw,fun h => mem_compl.mp out (mem_inter.mp (mem_filter.mp h).1).2⟩
  have rev := full_bound G (d := 12) D.fail (U := sites G U z)
    (fun h => hz (site_core G h)) hd (S := S) (sc.trans sdiff_subset) (by
      intro w wn miss
      by_cases wc : w ∈ columns G U z
      · left
        intro u hu wu
        have wo : w ∉ U := by
          intro h
          exact miss (mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨wn,h⟩,
            fun b => (mem_sdiff.mp wc).2 (mem_filter.mpr ⟨mem_inter.mpr ⟨wn,h⟩,b⟩)⟩))
        exact miss (mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr ⟨wn,mem_compl.mpr wo⟩,
          card_pos.mpr ⟨u,mem_inter.mpr ⟨(memN G).mpr wu,site_core G hu⟩⟩⟩))
      exact Or.inr (discardable G U z w wn wc))
  have eq : sites G U z \ N G z = sites G U z := by
    ext x
    exact mem_sdiff.trans ⟨fun h => h.1,fun h => ⟨h,site_out G h⟩⟩
  rw [eq] at rev
  have cst := active_pressure G D.core
    (rev.trans (Nat.add_le_add_right (sum_le_sum_of_subset sc) _))
  have bc : B.card = cross G U z := rfl
  have cs := card_union_le B X
  have xc : X.card ≤ ∑ w ∈ N G z ∩ Uᶜ, (N G w ∩ U).card := by
    have le := sum_le_sum (s := X) (f := fun _ => (1:ℕ))
      (g := fun w => (N G w ∩ U).card) (fun _ h => (mem_filter.mp h).2)
    rw [sum_const,smul_eq_mul,mul_one] at le
    exact le.trans (sum_le_sum_of_subset (filter_subset _ _))
  change S.card ≤ B.card + X.card at cs
  omega

theorem full23 (D : Data G U) (hm : U.card = 23) (hz : z ∉ U)
    (hd : (N G z).card = 12) :
    4*(active G U z).card + 18*(N G z ∩ U).card ≤ 24 + 4*spill G U z +
      16*cross G U z + 4*(∑ x ∈ N G z ∩ U, (bareCore G U x - 1)) +
      4*(contacts G U z - cross G U z) := by
  have rev := Outside.full_bound G (d := 12) D.fail (U := sites G U z)
    (fun h => hz (site_core G h)) hd (S := columns G U z) sdiff_subset (discardable G U z)
  have eq : sites G U z \ N G z = sites G U z := by
    ext x
    exact mem_sdiff.trans ⟨fun h => h.1,fun h => ⟨h,site_out G h⟩⟩
  rw [eq] at rev
  have h := active_pressure G D.core rev
  have lc : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card :=
    labels_card G U z
  have sc := columns_card G U z
  have disc := rough_plus G U z
  have rev2 := occupied G D hz hd
  have ws := Next.walk_strength G D.diam D.core hz
  have cost : reserve G U z = ∑ x ∈ N G z ∩ U, bareCore G U x := rfl
  have low := sum_le_sum_of_subset (f := bareCore G U)
    (show bareLabels G U z ⊆ N G z ∩ U from filter_subset _ _)
  have se : over G U z = spill G U z := rfl
  have cap := card_le_card (show N G z ∩ U ⊆ N G z from inter_subset_left)
  rw [full_empty G D hz hd]
  by_cases many : 6 ≤ (N G z ∩ U).card
  · omega
  by_cases few : 2 ≤ (bareLabels G U z).card
  · by_cases three : 3 ≤ (bareLabels G U z).card <;> omega
  by_cases none : (bareLabels G U z).card = 0 <;> omega

end Pruned
end E151Next.NearFlow
#print axioms E151Next.NearFlow.Pruned.full23
