import Degree11

/- The equality case of the degree-deficit double count in Arrows11.
   Keep the size of the link and the coincidences at distance two. -/
namespace E151Next.Frontier49
open E151Bounded
open SimpleGraph Finset
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))

private noncomputable def tFull (U : Finset (Fin n)) :=
  U.filter fun x => (N G x).card = 10

private def tCover : Prop :=
  ∀ (u v : Fin n) (C : Finset (Fin n)),
    (∀ x y, G.Adj u x → ¬ G.Adj v x → G.Adj v y → ¬ G.Adj u y →
      G.Adj x y → x ∈ C ∨ y ∈ C) →
    (univ.filter fun x => (G.Adj u x ∨ G.Adj v x) ∧ x ∉ C).card < 11

private def tCore (U : Finset (Fin n)) : Prop :=
  ∀ u ∈ U, 8 ≤ (links G U u).card ∧ 18 ≤ ∑ x ∈ N G u, c G u x

private def tSends (U : Finset (Fin n)) (u x : Fin n) : Prop :=
  x ∈ links G U u ∧ ∃ y ∈ singles G u, G.Adj x y

private lemma tLinks_sub (U : Finset (Fin n)) (u : Fin n) :
    links G U u ⊆ N G u :=
  (filter_subset _ _).trans (filter_subset_filter _ (subset_univ _))

private lemma tSing_eq {u x y z : Fin n} (hs : y ∈ singles G u)
    (hu : G.Adj u x) (hxy : G.Adj x y) (hz : G.Adj u z) (hzy : G.Adj z y) : z = x := by
  have hc : ((N G u).filter (G.Adj y)).card = 1 := (mem_filter.mp hs).2.2.2
  obtain ⟨w,hw⟩ := card_eq_one.mp hc
  have h1 : x ∈ (N G u).filter (G.Adj y) := mem_filter.mpr ⟨(memN G).mpr hu,hxy.symm⟩
  have h2 : z ∈ (N G u).filter (G.Adj y) := mem_filter.mpr ⟨(memN G).mpr hz,hzy.symm⟩
  rw [hw,mem_singleton] at h1 h2
  exact h2.trans h1.symm

private lemma tSing_cap (cover : tCover G) {u x : Fin n}
    (hd : (N G u).card = 10) (hx : x ∈ N G u) :
    ((singles G u).filter (G.Adj x)).card ≤ 1 := by
  have h := charge G (h := 11) cover u x {x} ((singles G u).filter (G.Adj x))
      (singleton_subset_iff.mpr hx) (by
    intro y hy
    obtain ⟨hs,hxy⟩ := mem_filter.mp hy
    refine ⟨(mem_filter.mp hs).2.2.1,hxy,?_⟩
    intro z hz _ hzy
    exact mem_singleton.mpr (tSing_eq G hs ((memN G).mp hx) hxy hz hzy))
  rw [card_singleton] at h
  omega

/-- With a degree-ten source, the second edge of a singly reached
two-step path cannot lie in any triangle. -/
private lemma tNoTriangle (cover : tCover G) {u x y : Fin n}
    (hd : (N G u).card = 10) (hx : x ∈ N G u)
    (hs : y ∈ singles G u) (hxy : G.Adj x y) :
    ∀ v, G.Adj x v → ¬ G.Adj y v := by
  intro v hxv hyv
  have h := charge G (h := 11) cover u v ∅ {y} (empty_subset _) (by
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

private lemma tMany
    (diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w)
    (deg : ∀ v, (N G v).card < 11) {u : Fin n}
    (hd : (N G u).card = 10) :
    2*n + linkSum G u + excess G u + defect G u ≤ 112 + (singles G u).card := by
  unfold linkSum excess
  have h := reach G diam u
  rw [csum G u univ,hd] at h
  have he : (∑ x ∈ N G u, (univ.filter (G.Adj x)).card) + defect G u = 100 := by
    unfold defect
    rw [← sum_add_distrib]
    trans ∑ _x ∈ N G u, 10
    · apply sum_congr rfl
      intro x _
      change (N G x).card + (10 - (N G x).card) = 10
      have := deg x
      omega
    · simp [hd]
  omega

private noncomputable def outsideDef (U : Finset (Fin n)) (u : Fin n) :=
  ∑ y ∈ N G u \ links G U u, (10 - (N G y).card)

/-- Discard a nonfull triangle neighbour at the expense of one unit
of the *inside* deficit, leaving the outside deficit untouched. -/
private lemma tOut
    (diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w)
    (cover : tCover G) (deg : ∀ v, (N G v).card < 11)
    {U : Finset (Fin n)} (u : Fin n) (hu : u ∈ tFull G U) :
    2*n + linkSum G u + excess G u + (links G U u).card + outsideDef G U u ≤
      122 + ((tFull G U).filter (tSends G U u)).card := by
  have hd := (mem_filter.mp hu).2
  let F := fun x => ((singles G u).filter (G.Adj x)).card
  let A := (N G u).filter fun x => 0 < F x
  let B := (tFull G U).filter (tSends G U u)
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
      have hx' : F x ≤ 1 := tSing_cap G cover hd hx
      split <;> omega
    · rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  let L := links G U u
  let D := N G u \ L
  let W := L.filter fun x => (N G x).card ≠ 10
  have sub : L ⊆ N G u := tLinks_sub G U u
  have hs : A ⊆ B ∪ W ∪ D := by
    intro x hx
    obtain ⟨hx,hpos⟩ := mem_filter.mp hx
    by_cases hlx : x ∈ L
    · apply mem_union_left
      by_cases hd' : (N G x).card = 10
      · obtain ⟨y,hy⟩ := card_pos.mp hpos
        have hxU := (mem_filter.mp (mem_filter.mp hlx).1).1
        have send : tSends G U u x := ⟨hlx,y,mem_filter.mp hy⟩
        exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hxU,hd'⟩,send⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hlx,hd'⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,hlx⟩)
  have hle := (card_le_card hs).trans (card_union_le _ _)
  have hle' := card_union_le B W
  have hD : D.card + L.card = 10 := by
    have e : D.card = (N G u).card - L.card := card_sdiff_of_subset sub
    have := card_le_card sub
    omega
  have hW : W.card ≤ ∑ x ∈ L, (10 - (N G x).card) := by
    calc
      W.card = ∑ _x ∈ W, (1 : ℕ) := by simp
      _ ≤ ∑ x ∈ W, (10 - (N G x).card) := by
        apply sum_le_sum
        intro x hx
        have hx' : (N G x).card ≠ 10 := (mem_filter.mp hx).2
        have hdx := deg x
        omega
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have he : outsideDef G U u + (∑ x ∈ L, (10 - (N G x).card)) = defect G u :=
    sum_sdiff sub
  have hm := tMany G diam deg hd
  change 2*n + linkSum G u + excess G u + L.card + outsideDef G U u ≤ 122 + B.card
  omega

/-- Split the senders at x according to their outside witness y.
There can now be two such witnesses. -/
private lemma tIn (cover : tCover G) {U : Finset (Fin n)} (core : tCore G U)
    (x : Fin n) (hx : x ∈ tFull G U) :
    ((tFull G U).filter (fun u => tSends G U u x)).card ≤ 2 + outsideDef G U x := by
  let T := (tFull G U).filter fun u => tSends G U u x
  let D := N G x \ links G U x
  let P := fun y => T.filter fun a => y ∈ singles G a ∧
    G.Adj x y ∧ ∀ v, G.Adj x v → ¬ G.Adj y v
  obtain ⟨hxU,h10⟩ := mem_filter.mp hx
  have hD : D.card ≤ 2 := by
    have e : D.card = (N G x).card - (links G U x).card :=
      card_sdiff_of_subset (tLinks_sub G U x)
    have h8 := (core x hxU).1
    omega
  have hsub : T ⊆ D.biUnion P := by
    intro a ha
    obtain ⟨haS,hl,y,hy,hxy⟩ := mem_filter.mp ha
    have hnt := tNoTriangle G cover (mem_filter.mp haS).2 (tLinks_sub G U a hl) hy hxy
    exact mem_biUnion.mpr ⟨y,tOutside G hxy hnt,mem_filter.mpr ⟨ha,hy,hxy,hnt⟩⟩
  have bound (y : Fin n) (_hy : y ∈ D) : (P y).card ≤ 1 + (10 - (N G y).card) := by
    rcases (P y).eq_empty_or_nonempty with he|⟨a,ha⟩
    · simp [he]
    obtain ⟨_,_,hxy,hnt⟩ := mem_filter.mp ha
    have hP : P y ⊆ N G x := by
      intro v hv
      have ht : v ∈ T := (mem_filter.mp hv).1
      have hs : tSends G U v x := (mem_filter.mp ht).2
      exact (memN G).mpr ((memN G).mp (tLinks_sub G U v hs.1)).symm
    have hb := charge G (h := 11) cover x y (N G x \ P y) ((N G y).erase x)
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
    _ ≤ ∑ y ∈ D, (1 + (10 - (N G y).card)) := sum_le_sum bound
    _ = D.card + outsideDef G U x := by rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one]; rfl
    _ ≤ _ := Nat.add_le_add_right hD _

/-- At the last possible order, *every* degree-ten vertex of the core
has exactly eight core triangle neighbours and nine edges in its
neighbourhood. Every distance-two vertex has at most two witnesses. -/
theorem all_tight {U : Finset (Fin n)} (H : DegreeData G) (K : CoreData G U)
    (hn : 49 ≤ n) {u : Fin n} (hu : u ∈ U) (hd : (N G u).card = 10) :
    n = 49 ∧ (links G U u).card = 8 ∧ linkSum G u = 18 ∧ excess G u = 0 := by
  let S := tFull G U
  have hs : u ∈ S := mem_filter.mpr ⟨hu,hd⟩
  have hc : tCore G U := fun v hv => ⟨K.eight v hv, K.sum v hv⟩
  have each (v : Fin n) (hv : v ∈ S) :
      (S.filter fun a => tSends G U a v).card ≤ (S.filter (tSends G U v)).card ∧
      ((S.filter (tSends G U v)).card ≤ (S.filter fun a => tSends G U a v).card →
        n = 49 ∧ (links G U v).card = 8 ∧ linkSum G v = 18 ∧ excess G v = 0) := by
    have h1 := tOut G H.diam H.cover H.deg (U := U) v hv
    have h2 := tIn G H.cover (U := U) hc v hv
    have h8 := K.eight v (mem_filter.mp hv).1
    have h18 := K.sum v (mem_filter.mp hv).1
    unfold S
    omega
  apply (each u hs).2
  by_contra! bad
  have lt := Finset.sum_lt_sum (s := S)
    (f := fun v => (S.filter fun a => tSends G U a v).card)
    (g := fun v => (S.filter (tSends G U v)).card)
    (fun v hv => (each v hv).1) ⟨u,hs,bad⟩
  have eq (p : Fin n → Prop) [DecidablePred p] :
      (S.filter p).card = ∑ v ∈ S, if p v then 1 else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  simp only [eq] at lt
  rw [sum_comm] at lt
  exact lt_irrefl _ lt

theorem exists_tight {U : Finset (Fin n)} (H : DegreeData G) (K : CoreData G U)
    (hn : 49 ≤ n) : ∃ u ∈ U, (N G u).card = 10 ∧ linkSum G u = 18 := by
  obtain ⟨u,hu,hd⟩ := full_exists G H K (by omega)
  exact ⟨u,hu,hd,(all_tight G H K hn hu hd).2.2.1⟩

end E151Next.Frontier49
#print axioms E151Next.Frontier49.exists_tight
#print axioms E151Next.Frontier49.all_tight
