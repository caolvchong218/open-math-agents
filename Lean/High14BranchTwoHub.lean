import High14BranchPress
import High14BranchThree24

namespace E151Next.Frontier14.Slope.TwoHub
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.Outside.Flexible14
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U S : Finset (Fin n)} {z a h k : Fin n}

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


def good (a h k x : Fin n) := prize G a h x ∨ prize G a k x

lemma adj {x : Fin n} (p : good G a h k x) : G.Adj a x := by
  rcases p with (b|t)|(b|t)
  · exact b.1
  · exact t.2.1
  · exact b.1
  · exact t.2.1

lemma win (sep : ¬ G.Adj h k)
    (uniq : ∀ v ∈ N G z, G.Adj a v → v = h ∨ v = k)
    {x : Fin n} {q : Finset (Fin n)} (hq : G.IsBigMaximalClique q)
    (sub : q ⊆ insert a (insert x (N G z)))
    (aq : a ∈ q) (xq : x ∈ q) (ax : a ≠ x) : good G a h k x := by
  by_cases br : Bare G a x
  · exact .inl (.inl br)
  obtain ⟨u,uq,ua,ux⟩ := Labels.extra_vertex G hq aq xq ax br
  have un := (mem_insert.mp ((mem_insert.mp (sub uq)).resolve_left ua)).resolve_left ux
  have au := hq.1.1 aq uq ua.symm
  have hub := uniq u un au
  have claim : prize G a u x := by
    refine .inr ⟨hq.1.1 uq xq ux,hq.1.1 aq xq ax,?_⟩
    intro v va vu vx
    obtain ⟨r,rq,miss⟩ := escapes_neighbor G v q hq
    rcases mem_insert.mp (sub rq) with rfl|rt
    · exact miss va
    rcases mem_insert.mp rt with rfl|rn
    · exact miss vx
    have ra : r ≠ a := fun e => miss (e.symm ▸ va)
    have ru : r ≠ u := fun e => miss (e.symm ▸ vu)
    have link := hq.1.1 rq uq ru
    have rh := uniq r rn (hq.1.1 aq rq ra.symm)
    rcases hub with rfl|rfl <;> rcases rh with rfl|rfl
    · exact ru rfl
    · exact sep link.symm
    · exact sep link
    · exact ru rfl
  rcases hub with e|e
  · exact .inl (e ▸ claim)
  · exact .inr (e ▸ claim)

private lemma column (bad : ¬ G.cliqueTransversalNumber ≤ n - 14)
    (cover : ∀ w ∈ N G z, w ∉ S → Discardable G U z w)
    (hz : z ∉ U) {w : Fin n} (hw : w ∈ N G z) (hd : (N G z).card = 12)
    (af : a ∈ freeSet G z) (an : a ∉ N G z)
    (sep : ¬ G.Adj h k) (uniq : ∀ v ∈ N G z, G.Adj a v → v = h ∨ v = k)
    :
    ((((U \ N G z) \ freeSet G z).filter fun u =>
      S.filter (G.Adj u) = {w} ∧ ¬ good G a h k u)).card ≤ 1 := by
  let B := ((U \ N G z) \ freeSet G z).filter fun u =>
    S.filter (G.Adj u) = {w} ∧ ¬ good G a h k u
  have marked (u : Fin n) (hu : u ∈ B) : Bare G u w ∧ Marks G z u w :=
    sole G cover hz (mem_filter.mp hu).1 (mem_filter.mp hu).2.1
  have left (x : Fin n) (hx : x ∈ B) (y : Fin n) (hy : y ∈ B) :
      ¬ G.Adj x y := fun xy => (marked x hx).1.2 y xy (marked y hy).1.1.symm
  have dis : Disjoint B ((N G z).erase w) := disjoint_left.mpr fun _ hb hn =>
    (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hb).1).1).2 (mem_of_mem_erase hn)
  have safe : Safe G (B ∪ (N G z).erase w) := by
    intro q hq sub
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
  have miss : a ∉ B ∪ (N G z).erase w := by
    intro ha
    rcases mem_union.mp ha with hb|hr
    · exact (mem_sdiff.mp (mem_filter.mp hb).1).2 af
    exact an (mem_of_mem_erase hr)
  change B.card ≤ 1
  by_contra! big
  obtain ⟨q,hq,sub⟩ := large_set G (d := 13) bad (insert a (B ∪ (N G z).erase w))
    (by rw [card_insert_of_notMem miss,card_union_of_disjoint dis,card_erase_of_mem hw]; omega)
  have aq : a ∈ q := by
    by_contra na
    exact safe q hq fun _ hx => (mem_insert.mp (sub hx)).resolve_left (fun e => na (e ▸ hx))
  have pick : ∃ x ∈ B, x ∈ q := by
    by_contra! no
    apply (mem_filter.mp af).2
    refine ⟨q,hq,?_⟩
    intro x hx
    rcases mem_insert.mp (sub hx) with e|m
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (mem_of_mem_erase ((mem_union.mp m).resolve_left (fun h => no x h hx)))
  obtain ⟨x,xb,xq⟩ := pick
  refine (mem_filter.mp xb).2.2 (win G sep uniq hq ?_ aq xq
    (fun e => miss (e.symm ▸ mem_union_left _ xb)))
  intro y hy
  rcases mem_insert.mp (sub hy) with e|m
  · exact mem_insert.mpr (.inl e)
  rcases mem_union.mp m with yb|yn
  · have yx : y = x := by
      by_contra no
      exact left y yb x xb (hq.1.1 hy xq no)
    exact mem_insert_of_mem (mem_insert.mpr (.inl yx))
  exact mem_insert_of_mem (mem_insert_of_mem (mem_of_mem_erase yn))

theorem live_degree (bad : ¬ G.cliqueTransversalNumber ≤ n - 14)
    (hz : z ∉ U) (sub : S ⊆ N G z)
    (cover : ∀ w ∈ N G z, w ∉ S → Discardable G U z w)
    (hd : (N G z).card = 12) (af : a ∈ freeSet G z) (an : a ∉ N G z)
    (sep : ¬ G.Adj h k) (uniq : ∀ v ∈ N G z, G.Adj a v → v = h ∨ v = k)
    :
    2 * ((U \ N G z) \ freeSet G z).card ≤
      (∑ w ∈ S, (N G w ∩ U).card) + S.card +
        (((U \ N G z) \ freeSet G z).filter (good G a h k)).card := by
  let A := (U \ N G z) \ freeSet G z
  have core : A ⊆ U := fun _ h => (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have row (u : Fin n) (hu : u ∈ A) :
      2 ≤ (S.filter (G.Adj u)).card +
        (∑ w ∈ S, if S.filter (G.Adj u) = {w} ∧ ¬ good G a h k u then 1 else 0) +
        (if good G a h k u then 1 else 0) := by
    obtain ⟨q,hq,sq⟩ := live G hz hu
    obtain ⟨w,_,hw⟩ := witness G cover (core hu) hq sq
    have pos := card_pos.mpr (show (S.filter (G.Adj u)).Nonempty from ⟨w,hw⟩)
    by_cases pr : good G a h k u
    · rw [if_pos pr]
      omega
    by_cases two : 2 ≤ (S.filter (G.Adj u)).card
    · omega
    obtain ⟨b,one⟩ := card_eq_one.mp (show (S.filter (G.Adj u)).card = 1 by omega)
    have hb : b ∈ S := (mem_filter.mp (show b ∈ S.filter (G.Adj u) by simp [one])).1
    have ge : 1 ≤ ∑ w ∈ S, if S.filter (G.Adj u) = {w} ∧ ¬ good G a h k u then 1 else 0 := by
      rw [← card_filter]
      exact card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,one,pr⟩⟩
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
  have second : (∑ u ∈ A, ∑ w ∈ S, if S.filter (G.Adj u) = {w} ∧ ¬ good G a h k u then 1 else 0)
      ≤ S.card := by
    rw [sum_comm]
    trans ∑ _w ∈ S, (1 : ℕ)
    · apply sum_le_sum
      intro w hw
      rw [← card_filter]
      exact column G bad cover hz (sub hw) hd af an sep uniq
    · simp
  have tot := sum_le_sum (s := A) row
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,← card_filter] at tot
  rw [Nat.mul_comm 2]
  exact tot.trans (Nat.add_le_add (Nat.add_le_add first second) le_rfl)

end E151Next.Frontier14.Slope.TwoHub
#print axioms E151Next.Frontier14.Slope.TwoHub.live_degree
