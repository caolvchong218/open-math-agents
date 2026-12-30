import High14BranchSlack

namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


namespace FreeTriple
variable {S T : Finset (Fin n)} {z w : Fin n}
/-- The retained neighbours of z include all the vertices of a maximal
clique newly created by inserting a core vertex u, except u itself. -/
private lemma kept (cover : ∀ w ∈ N G z, w ∉ S → Discardable G T z w)
    {u : Fin n} (hu : u ∈ T) {q : Finset (Fin n)}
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

private lemma witness (cover : ∀ w ∈ N G z, w ∉ S → Discardable G T z w)
    {u : Fin n} (hu : u ∈ T) {q : Finset (Fin n)}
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

private lemma live {u : Fin n} (hz : z ∉ T)
    (hu : u ∈ ((T \ N G z) \ freeSet G z)) :
    ∃ q, G.IsBigMaximalClique q ∧ q ⊆ insert u (N G z) := by
  obtain ⟨hs,nf⟩ := mem_sdiff.mp hu
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hs
  have ho : u ∈ outer G z := mem_filter.mpr
    ⟨mem_univ _,fun h => hz (h ▸ hu),
      fun adj => hn ((memN G).mpr adj)⟩
  exact not_not.mp (fun e => nf (mem_filter.mpr ⟨ho,e⟩))

/-- The live vertices with just one retained witness w all mark w,
and the corresponding edge to w is bare. -/
private lemma sole (cover : ∀ w ∈ N G z, w ∉ S → Discardable G T z w)
    (hz : z ∉ T) {u w : Fin n} (hu : u ∈ ((T \ N G z) \ freeSet G z))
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


private def blocks (z w x a : Fin n) : Prop :=
  ∃ q, G.IsBigMaximalClique q ∧ q ⊆ insert x (insert a ((N G z).erase w)) ∧ x ∈ q ∧ a ∈ q

private lemma blocking_unique (D : Frontier14.Data G U) (hd : (N G z).card = 12)
    (hw : w ∈ N G z) {x : Fin n} (xw : G.Adj x w) (cap : c G z x ≤ 2) :
    ((freeSet G z).filter (blocks G z w x)).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨af,q,hq,sub,xq,aq⟩ := mem_filter.mp ha
  obtain ⟨bf,r,hr,sr,xr,br⟩ := mem_filter.mp hb
  have ax : G.Adj a x := by
    by_cases e : a = x
    · subst a
      apply False.elim
      apply (mem_filter.mp af).2
      refine ⟨q,hq,?_⟩
      intro v hv
      rcases mem_insert.mp (sub hv) with e|m
      · exact mem_insert.mpr (.inl e)
      exact insert_subset_insert _ (erase_subset _ _) m
    exact hq.1.1 aq xq e
  have bx : G.Adj b x := by
    by_cases e : b = x
    · subst b
      apply False.elim
      apply (mem_filter.mp bf).2
      refine ⟨r,hr,?_⟩
      intro v hv
      rcases mem_insert.mp (sr hv) with eq|m
      · exact mem_insert.mpr (.inl eq)
      exact insert_subset_insert _ (erase_subset _ _) m
    exact hr.1.1 br xr e
  by_contra ab
  have ba := free_adj G (d := 12) D.fail hd bf af (Ne.symm ab)
  obtain ⟨i,iq,ni⟩ := escapes_neighbor G b q hq
  obtain ⟨j,jr,nj⟩ := escapes_neighbor G a r hr
  have ix : i ≠ x := by rintro rfl; exact ni bx
  have ia : i ≠ a := by rintro rfl; exact ni ba
  have jx : j ≠ x := by rintro rfl; exact nj ax
  have jb : j ≠ b := by rintro rfl; exact nj ba.symm
  have iR := (mem_insert.mp ((mem_insert.mp (sub iq)).resolve_left ix)).resolve_left ia
  have jR := (mem_insert.mp ((mem_insert.mp (sr jr)).resolve_left jx)).resolve_left jb
  have ij : i ≠ j := fun e => ni (e.symm ▸ hr.1.1 br jr jb.symm)
  have inc : ({i,j,w} : Finset (Fin n)) ⊆ (N G z).filter (G.Adj x) :=
    insert_subset (mem_filter.mpr ⟨mem_of_mem_erase iR,hq.1.1 xq iq ix.symm⟩)
      (insert_subset (mem_filter.mpr ⟨mem_of_mem_erase jR,hr.1.1 xr jr jx.symm⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hw,xw⟩)))
  have le := (card_le_card inc).trans cap
  simp [ij,(mem_erase.mp iR).1,(mem_erase.mp jR).1] at le

private lemma column (D : Frontier14.Data G U) (hd : (N G z).card = 12)
    (free3 : 3 ≤ (freeSet G z).card)
    (cap : ∀ x ∈ T \ N G z, c G z x ≤ 2)
    (cover : ∀ w ∈ N G z, w ∉ S → Discardable G T z w)
    (hz : z ∉ T) (hw : w ∈ N G z) :
    ((((T \ N G z) \ freeSet G z).filter fun u => S.filter (G.Adj u) = {w})).card ≤ 1 := by
  by_contra! big
  obtain ⟨x,y,hx,hy,xy⟩ := one_lt_card_iff.mp big
  obtain ⟨lx,ox⟩ := mem_filter.mp hx
  obtain ⟨ly,oy⟩ := mem_filter.mp hy
  obtain ⟨xw,mx⟩ := sole G cover hz lx ox
  obtain ⟨yw,my⟩ := sole G cover hz ly oy
  have xn := (mem_sdiff.mp (mem_sdiff.mp lx).1).2
  have yn := (mem_sdiff.mp (mem_sdiff.mp ly).1).2
  have xp := (mem_sdiff.mp lx).2
  have yp := (mem_sdiff.mp ly).2
  have no : ¬ G.Adj x y := fun e => xw.2 y e yw.1.symm
  let F := freeSet G z
  have small := (card_union_le (F.filter (blocks G z w x)) (F.filter (blocks G z w y))).trans
    (Nat.add_le_add (blocking_unique G D hd hw xw.1 (cap x (mem_sdiff.mp lx).1))
      (blocking_unique G D hd hw yw.1 (cap y (mem_sdiff.mp ly).1)))
  have full : F ⊆ F.filter (blocks G z w x) ∪ F.filter (blocks G z w y) := by
    intro a af
    let R := (N G z).erase w
    have ax : a ≠ x := fun e => xp (e ▸ af)
    have ay : a ≠ y := fun e => yp (e ▸ af)
    have an : a ∉ N G z := fun h => (mem_filter.mp (mem_filter.mp af).1).2.2 ((memN G).mp h)
    have xR : x ∉ R := fun h => xn (mem_of_mem_erase h)
    have yR : y ∉ R := fun h => yn (mem_of_mem_erase h)
    have aR : a ∉ R := fun h => an (mem_of_mem_erase h)
    have big : 14 ≤ (insert x (insert y (insert a R))).card := by
      have p : x ∉ insert y (insert a R) := by simp [xy,ax.symm,xR]
      have r : y ∉ insert a R := by simp [ay.symm,yR]
      rw [card_insert_of_notMem p,card_insert_of_notMem r,card_insert_of_notMem aR]
      simp [R,card_erase_of_mem hw,hd]
    obtain ⟨q,hq,sub⟩ := large_set G (d := 13) D.fail _ big
    have only {i : Fin n} (m : i ∈ q) (nx : i ≠ x) (ny : i ≠ y) : i ∈ insert a R :=
      (mem_insert.mp ((mem_insert.mp (sub m)).resolve_left nx)).resolve_left ny
    have avoid : w ∉ q := by
      intro m
      have t := only m xw.1.ne.symm yw.1.ne.symm
      exact (mem_erase.mp ((mem_insert.mp t).resolve_left (fun e => an (e ▸ hw)))).1 rfl
    by_cases xq : x ∈ q
    · have ny : y ∉ q := fun yq => no (hq.1.1 xq yq xy)
      have sub' : q ⊆ insert x (insert a R) := by
        intro i hi
        exact mem_insert.mpr (or_iff_not_imp_left.mpr fun e =>
          only hi e (fun f => ny (f ▸ hi)))
      have aq : a ∈ q := by
        by_contra miss
        refine avoid (mx.2 q hq ?_)
        intro i hi
        rcases mem_insert.mp (sub' hi) with h|h
        · exact mem_insert.mpr (.inl h)
        exact mem_insert_of_mem (mem_of_mem_erase ((mem_insert.mp h).resolve_left
          (fun e => miss (e ▸ hi))))
      exact mem_union_left _ (mem_filter.mpr ⟨af,q,hq,sub',xq,aq⟩)
    have sub' : q ⊆ insert y (insert a R) := fun i h =>
      (mem_insert.mp (sub h)).resolve_left (fun e => xq (e ▸ h))
    have yq : y ∈ q := by
      by_contra miss
      refine (mem_filter.mp af).2 ⟨q,hq,?_⟩
      intro i hi
      exact insert_subset_insert _ (erase_subset _ _) ((mem_insert.mp (sub' hi)).resolve_left
        (fun e => miss (e ▸ hi)))
    have aq : a ∈ q := by
      by_contra miss
      refine avoid (my.2 q hq ?_)
      intro i hi
      rcases mem_insert.mp (sub' hi) with h|h
      · exact mem_insert.mpr (.inl h)
      exact mem_insert_of_mem (mem_of_mem_erase ((mem_insert.mp h).resolve_left
        (fun e => miss (e ▸ hi))))
    exact mem_union_right _ (mem_filter.mpr ⟨af,q,hq,sub',yq,aq⟩)
  have le := (card_le_card full).trans small
  change (freeSet G z).card ≤ _ at le
  omega

theorem live_bound3 (D : Frontier14.Data G U) (hd : (N G z).card = 12)
    (free3 : 3 ≤ (freeSet G z).card)
    (cap : ∀ x ∈ T \ N G z, c G z x ≤ 2)
    (hz : z ∉ T) (sub : S ⊆ N G z)
    (cover : ∀ w ∈ N G z, w ∉ S → Discardable G T z w) :
    2 * ((T \ N G z) \ freeSet G z).card ≤
      (∑ w ∈ S, (N G w ∩ T).card) + S.card * 1 := by
  let A := (T \ N G z) \ freeSet G z
  have core : A ⊆ T := fun _ h => (mem_sdiff.mp (mem_sdiff.mp h).1).1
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
  have first : (∑ u ∈ A, (S.filter (G.Adj u)).card) ≤ ∑ w ∈ S, (N G w ∩ T).card := by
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
      ≤ S.card * 1 := by
    rw [sum_comm]
    trans ∑ _w ∈ S, 1
    · apply sum_le_sum
      intro w hw
      rw [← card_filter]
      exact column G D hd free3 cap cover hz (sub hw)
    · simp
  have h := sum_le_sum (s := A) row
  rw [sum_const,smul_eq_mul,sum_add_distrib] at h
  rw [Nat.mul_comm 2]
  exact h.trans (Nat.add_le_add first second)


end FreeTriple
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.FreeTriple.live_bound3
