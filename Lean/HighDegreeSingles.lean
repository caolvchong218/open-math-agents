import HighDegree

namespace E151Next

open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))

namespace FewSingles

variable (d : ℕ)

private noncomputable def tFull (U : Finset (Fin n)) :=
  U.filter fun x => (N G x).card = d

private def tCover : Prop :=
  ∀ (u v : Fin n) (C : Finset (Fin n)),
    (∀ x y, G.Adj u x → ¬ G.Adj v x → G.Adj v y → ¬ G.Adj u y →
      G.Adj x y → x ∈ C ∨ y ∈ C) →
    (univ.filter fun x => (G.Adj u x ∨ G.Adj v x) ∧ x ∉ C).card < (d+1)

private def tSends (U : Finset (Fin n)) (u x : Fin n) : Prop :=
  x ∈ links G U u ∧ ∃ y ∈ singles G u, G.Adj x y

private lemma tSing_eq {u x y z : Fin n} (hs : y ∈ singles G u)
    (hu : G.Adj u x) (hxy : G.Adj x y) (hz : G.Adj u z) (hzy : G.Adj z y) : z = x := by
  have hc : ((N G u).filter (G.Adj y)).card = 1 := (mem_filter.mp hs).2.2.2
  obtain ⟨w,hw⟩ := card_eq_one.mp hc
  have h1 : x ∈ (N G u).filter (G.Adj y) := mem_filter.mpr ⟨(memN G).mpr hu,hxy.symm⟩
  have h2 : z ∈ (N G u).filter (G.Adj y) := mem_filter.mpr ⟨(memN G).mpr hz,hzy.symm⟩
  rw [hw,mem_singleton] at h1 h2
  exact h2.trans h1.symm

private lemma tSing_cap (cover : tCover G d) {u x : Fin n}
    (hd : (N G u).card = d) (hx : x ∈ N G u) :
    ((singles G u).filter (G.Adj x)).card ≤ 1 := by
  have h := charge G (h := (d+1)) cover u x {x} ((singles G u).filter (G.Adj x))
      (singleton_subset_iff.mpr hx) (by
    intro y hy
    obtain ⟨hs,hxy⟩ := mem_filter.mp hy
    refine ⟨(mem_filter.mp hs).2.2.1,hxy,?_⟩
    intro z hz _ hzy
    exact mem_singleton.mpr (tSing_eq G hs ((memN G).mp hx) hxy hz hzy))
  rw [card_singleton] at h
  omega

/-- With a full-degree source, the second edge of a singly reached
two-step path cannot lie in any triangle. -/
private lemma tNoTriangle (cover : tCover G d) {u x y : Fin n}
    (hd : (N G u).card = d) (hx : x ∈ N G u)
    (hs : y ∈ singles G u) (hxy : G.Adj x y) :
    ∀ v, G.Adj x v → ¬ G.Adj y v := by
  intro v hxv hyv
  have h := charge G (h := (d+1)) cover u v ∅ {y} (empty_subset _) (by
    intro w hw
    obtain rfl : w = y := mem_singleton.mp hw
    refine ⟨(mem_filter.mp hs).2.2.1,hyv.symm,?_⟩
    intro z hz hn hzy
    have he := tSing_eq G hs ((memN G).mp hx) hxy hz hzy
    exact (hn (he.symm ▸ hxv.symm)).elim)
  rw [card_singleton,card_empty] at h
  omega

private lemma tOutside {U : Finset (Fin n)} {x y : Fin n}
    (hxy : G.Adj x y) (hnt : ∀ v, G.Adj x v → ¬ G.Adj y v) :
    y ∈ N G x \ links G U x := by
  refine mem_sdiff.mpr ⟨(memN G).mpr hxy,?_⟩
  intro h
  obtain ⟨v,hv,hyv⟩ := (mem_filter.mp h).2
  exact hnt v (mem_filter.mp hv).2 hyv

private noncomputable def outsideDef (U : Finset (Fin n)) (u : Fin n) :=
  ∑ y ∈ N G u \ links G U u, (d - (N G y).card)

/-- Discard a nonfull triangle neighbour at the expense of one unit
of the *inside* deficit, leaving the outside deficit untouched. -/
private lemma tOut
    (cover : tCover G d) (deg : ∀ v, (N G v).card < (d+1))
    {U : Finset (Fin n)} (u : Fin n) (hu : u ∈ tFull G d U) :
    (singles G u).card + (links G U u).card + outsideDef G d U u ≤
      d + (∑ x ∈ N G u, (d - (N G x).card)) + ((tFull G d U).filter (tSends G U u)).card := by
  have hd := (mem_filter.mp hu).2
  let F := fun x => ((singles G u).filter (G.Adj x)).card
  let A := (N G u).filter fun x => 0 < F x
  let B := (tFull G d U).filter (tSends G U u)
  have hp : (singles G u).card ≤ A.card := by
    have eq : (singles G u).card = ∑ x ∈ N G u, F x := by
      have h : ∑ y ∈ singles G u, c G u y = (singles G u).card := by
        simpa using (sum_congr (s₁ := singles G u) (s₂ := singles G u) (f := c G u)
          (g := fun _ => 1) rfl (fun y hy => (mem_filter.mp hy).2.2.2))
      exact h.symm.trans (csum G u (singles G u))
    rw [eq]
    trans ∑ x ∈ N G u, if 0 < F x then 1 else 0
    · apply sum_le_sum
      intro x hx
      have hx' : F x ≤ 1 := tSing_cap G d cover hd hx
      split <;> omega
    · rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  let L := links G U u
  let D := N G u \ L
  let W := L.filter fun x => (N G x).card ≠ d
  have sub : L ⊆ N G u := links_sub G U u
  have hs : A ⊆ B ∪ W ∪ D := by
    intro x hx
    obtain ⟨hx,hpos⟩ := mem_filter.mp hx
    by_cases hlx : x ∈ L
    · apply mem_union_left
      by_cases hd' : (N G x).card = d
      · obtain ⟨y,hy⟩ := card_pos.mp hpos
        have hxU := (mem_filter.mp (mem_filter.mp hlx).1).1
        have send : tSends G U u x := ⟨hlx,y,mem_filter.mp hy⟩
        exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hxU,hd'⟩,send⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hlx,hd'⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,hlx⟩)
  have hle := (card_le_card hs).trans (card_union_le _ _)
  have hle' := card_union_le B W
  have hD : D.card + L.card = d := by
    have e : D.card = (N G u).card - L.card := card_sdiff_of_subset sub
    have := card_le_card sub
    omega
  have hW : W.card ≤ ∑ x ∈ L, (d - (N G x).card) := by
    unfold W
    rw [show (L.filter fun x => (N G x).card ≠ d).card =
        ∑ x ∈ L, if (N G x).card ≠ d then 1 else 0 from by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]]
    exact sum_le_sum fun x _ => by have := deg x; split <;> omega
  have he : outsideDef G d U u + (∑ x ∈ L, (d - (N G x).card)) = ∑ x ∈ N G u, (d - (N G x).card) :=
    sum_sdiff sub
  change (singles G u).card + L.card + outsideDef G d U u ≤
    d + (∑ x ∈ N G u, (d - (N G x).card)) + B.card
  omega

/-- Split the senders at x according to their outside witness y.
There can now be up to d − 8 such witnesses. -/
private lemma tIn (cover : tCover G d) {U : Finset (Fin n)} (core : CoreData G U)
    (x : Fin n) (hx : x ∈ tFull G d U) :
    ((tFull G d U).filter (fun u => tSends G U u x)).card ≤ d - 8 + outsideDef G d U x := by
  let T := (tFull G d U).filter fun u => tSends G U u x
  let D := N G x \ links G U x
  let P := fun y => T.filter fun a => y ∈ singles G a ∧
    G.Adj x y ∧ ∀ v, G.Adj x v → ¬ G.Adj y v
  obtain ⟨hxU,hxdeg⟩ := mem_filter.mp hx
  have hD : D.card ≤ d - 8 := by
    have e : D.card = (N G x).card - (links G U x).card :=
      card_sdiff_of_subset (links_sub G U x)
    have h8 := core.eight x hxU
    omega
  have hsub : T ⊆ D.biUnion P := by
    intro a ha
    obtain ⟨haS,hl,y,hy,hxy⟩ := mem_filter.mp ha
    have hnt := tNoTriangle G d cover (mem_filter.mp haS).2 (links_sub G U a hl) hy hxy
    exact mem_biUnion.mpr ⟨y,tOutside G hxy hnt,mem_filter.mpr ⟨ha,hy,hxy,hnt⟩⟩
  have bound (y : Fin n) (_hy : y ∈ D) : (P y).card ≤ 1 + (d - (N G y).card) := by
    rcases (P y).eq_empty_or_nonempty with he|⟨a,ha⟩
    · simp [he]
    obtain ⟨_,_,hxy,hnt⟩ := mem_filter.mp ha
    have hP : P y ⊆ N G x := by
      intro v hv
      have ht : v ∈ T := (mem_filter.mp hv).1
      have hs : tSends G U v x := (mem_filter.mp ht).2
      exact (memN G).mpr ((memN G).mp (links_sub G U v hs.1)).symm
    have hb := charge G (h := (d+1)) cover x y (N G x \ P y) ((N G y).erase x)
      sdiff_subset (by
        intro w hw
        obtain ⟨hwx,hw⟩ := mem_erase.mp hw
        have hyw := (memN G).mp hw
        refine ⟨fun hxw => hnt w hxw hyw,hyw,?_⟩
        intro v hxv _ hvw
        refine mem_sdiff.mpr ⟨(memN G).mpr hxv,?_⟩
        intro hv
        have sy : y ∈ singles G v := (mem_filter.mp hv).2.1
        exact hwx (tSing_eq G sy hxv.symm hxy hvw hyw.symm))
    rw [card_sdiff_of_subset hP] at hb
    have hc := card_erase_add_one ((memN G).mpr hxy.symm)
    have hm := card_le_card hP
    omega
  change T.card ≤ _
  calc
    T.card ≤ (D.biUnion P).card := card_le_card hsub
    _ ≤ ∑ y ∈ D, (P y).card := card_biUnion_le
    _ ≤ ∑ y ∈ D, (1 + (d - (N G y).card)) := sum_le_sum bound
    _ = D.card + outsideDef G d U x := by rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one]; rfl
    _ ≤ _ := Nat.add_le_add_right hD _


/-- At every threshold with a full-degree core vertex, some such
vertex has few uniquely reached outside vertices. Each endpoint of
a pair incurs a loss of at most d - 8, and the shortfalls of the
intermediate degrees are charged on disjoint parts of the link. -/
theorem exists_low {U : Finset (Fin n)} (K : CoreData G U)
    (cover : ∀ (u v : Fin n) (C : Finset (Fin n)),
      (∀ x y, G.Adj u x → ¬ G.Adj v x → G.Adj v y → ¬ G.Adj u y →
        G.Adj x y → x ∈ C ∨ y ∈ C) →
      (univ.filter fun x => (G.Adj u x ∨ G.Adj v x) ∧ x ∉ C).card < d+1)
    (deg : ∀ v, (N G v).card < d+1)
    (full : ∃ u ∈ U, (N G u).card = d) :
    ∃ u ∈ U, (N G u).card = d ∧
      (singles G u).card ≤ 2*(d-8) + (∑ x ∈ N G u, (d - (N G x).card)) := by
  let S := tFull G d U
  obtain ⟨w,hw,hd⟩ := full
  have hwS : w ∈ S := mem_filter.mpr ⟨hw,hd⟩
  by_contra! bad
  have each (v : Fin n) (hv : v ∈ S) :
      (S.filter fun a => tSends G U a v).card < (S.filter (tSends G U v)).card := by
    have h1 := tOut G d cover deg (U := U) v hv
    have h2 := tIn G d cover (U := U) K v hv
    have h8 := K.eight v (mem_filter.mp hv).1
    have hf := bad v (mem_filter.mp hv).1 (mem_filter.mp hv).2
    unfold S
    omega
  have lt := Finset.sum_lt_sum (s := S)
    (f := fun v => (S.filter fun a => tSends G U a v).card)
    (g := fun v => (S.filter (tSends G U v)).card)
    (fun v hv => (each v hv).le) ⟨w,hwS,each w hwS⟩
  simp only [card_filter] at lt
  rw [sum_comm] at lt
  exact lt_irrefl _ lt

end FewSingles

theorem high_low_singles {U : Finset (Fin n)}
    (hn : 53 ≤ n) (he : Erdos151.H n = 12)
    (fail : ¬ G.cliqueTransversalNumber ≤ n - Erdos151.H n)
    (diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w)
    (K : CoreData G U) (strong : ∀ u ∈ U, 20 ≤ linkSum G u) :
    ∃ u ∈ U, (N G u).card = 11 ∧
      (singles G u).card ≤ 6 + (∑ x ∈ N G u, (11 - (N G x).card)) := by
  refine FewSingles.exists_low G 11 K ?_ ?_ (high_full_exists G hn he fail diam K strong)
  · intro u v C cover
    change _ < 12
    rw [← he]
    by_contra! large
    exact fail ((union_of_two_neighbors G u v C cover).trans (Nat.sub_le_sub_left large _))
  · intro v
    change _ < 12
    rw [← he]
    exact lt_of_not_ge (fun h => fail (neighborhood_bound G v h))

end E151Next
#print axioms E151Next.FewSingles.exists_low
#print axioms E151Next.high_low_singles
