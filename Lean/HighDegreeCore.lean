import Degree11

namespace E151Next.HighDegree

open E151Bounded SimpleGraph Finset
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))

structure Data (U : Finset (Fin n)) : Prop where
  order : 52 ≤ n
  diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w
  cover : ∀ (u v : Fin n) (C : Finset (Fin n)),
    (∀ x y, G.Adj u x → ¬ G.Adj v x → G.Adj v y → ¬ G.Adj u y →
      G.Adj x y → x ∈ C ∨ y ∈ C) →
    (univ.filter fun x => (G.Adj u x ∨ G.Adj v x) ∧ x ∉ C).card < 12
  degree : ∀ v, (N G v).card < 12
  core : CoreData G U
  strong : ∀ u ∈ U, 20 ≤ linkSum G u
  localBound : ∀ u ∈ U, (N G u).card ≤ 10

noncomputable def ten (U : Finset (Fin n)) :=
  U.filter fun x => (N G x).card = 10

noncomputable def shortfall (u : Fin n) := ∑ x ∈ N G u, (11 - (N G x).card)

noncomputable def outerDef (U : Finset (Fin n)) (u : Fin n) :=
  ∑ x ∈ N G u \ links G U u, (11 - (N G x).card)

def exceptionalPath (u y : Fin n) : Prop :=
  ∃ x ∈ N G u, G.Adj x y ∧ ∃ z, G.Adj x z ∧ G.Adj y z

noncomputable def good (u : Fin n) :=
  (singles G u).filter fun y => ¬ exceptionalPath G u y

noncomputable def paths (u x : Fin n) :=
  ((good G u).filter fun y => G.Adj u x ∧ G.Adj x y).card

variable {U : Finset (Fin n)}

/-- If the core has no degree-eleven vertex, it contains a degree-ten
vertex: otherwise its eight internal neighbours already cost sixteen. -/
theorem ten_nonempty (D : Data G U) : (ten G U).Nonempty := by
  by_contra none
  have low (v : Fin n) (hv : v ∈ U) : (N G v).card ≤ 9 := by
    have hne : (N G v).card ≠ 10 := fun h => none ⟨v,mem_filter.mpr ⟨hv,h⟩⟩
    have := D.localBound v hv
    omega
  obtain ⟨u,hu⟩ := D.core.ne
  have h8 := D.core.eight u hu
  have hsum : 16 ≤ ∑ v ∈ N G u, (11 - (N G v).card) := by
    calc
      16 ≤ (links G U u).card * 2 := by omega
      _ = ∑ _v ∈ links G U u, (2 : ℕ) := by simp
      _ ≤ ∑ v ∈ links G U u, (11 - (N G v).card) := by
        apply sum_le_sum
        intro v hv
        have := low v (links_core G U u hv)
        omega
      _ ≤ _ := sum_le_sum_of_subset (links_sub G U u)
  have hb := budget G (h := 12) D.cover D.diam D.degree u
  rw [show (12 : ℕ) - 1 = 11 by decide] at hb
  have hl : 20 ≤ ∑ x ∈ N G u, c G u x := D.strong u hu
  have hmin := h8.trans (card_le_card (links_sub G U u))
  have hmax := low u hu
  have hn := D.order
  have cases : (N G u).card = 8 ∨ (N G u).card = 9 := by omega
  rcases cases with h|h <;> rw [h] at hb <;> omega

private lemma tSing_eq {u x y z : Fin n} (hs : y ∈ singles G u)
    (hu : G.Adj u x) (hxy : G.Adj x y) (hz : G.Adj u z) (hzy : G.Adj z y) : z = x := by
  have hc : ((N G u).filter (G.Adj y)).card = 1 := (mem_filter.mp hs).2.2.2
  obtain ⟨w,hw⟩ := card_eq_one.mp hc
  have h1 : x ∈ (N G u).filter (G.Adj y) := mem_filter.mpr ⟨(memN G).mpr hu,hxy.symm⟩
  have h2 : z ∈ (N G u).filter (G.Adj y) := mem_filter.mpr ⟨(memN G).mpr hz,hzy.symm⟩
  rw [hw,mem_singleton] at h1 h2
  exact h2.trans h1.symm

private lemma tSing_cap (D : Data G U) {u x : Fin n}
    (hd : (N G u).card = 10) (hx : x ∈ N G u) :
    ((singles G u).filter (G.Adj x)).card ≤ 2 := by
  have h := charge G (h := 12) D.cover u x {x} ((singles G u).filter (G.Adj x))
      (singleton_subset_iff.mpr hx) (by
    intro y hy
    obtain ⟨hs,hxy⟩ := mem_filter.mp hy
    refine ⟨(mem_filter.mp hs).2.2.1,hxy,?_⟩
    intro z hz _ hzy
    exact mem_singleton.mpr (tSing_eq G hs ((memN G).mp hx) hxy hz hzy))
  rw [card_singleton] at h
  omega


private lemma many (D : Data G U) {u : Fin n} (hu : u ∈ U)
    (hd : (N G u).card = 10) :
    2*n + shortfall G u ≤ 102 + (singles G u).card := by
  have h := reach G D.diam u
  rw [csum G u univ,hd] at h
  have he : (∑ x ∈ N G u, (univ.filter (G.Adj x)).card) + shortfall G u = 110 := by
    unfold shortfall
    rw [← sum_add_distrib]
    trans ∑ _x ∈ N G u, 11
    · apply sum_congr rfl
      intro x _
      change (N G x).card + (11 - (N G x).card) = 11
      have := D.degree x
      omega
    · simp [hd]
  have hl : 20 ≤ ∑ x ∈ N G u, c G u x := D.strong u hu
  omega

private lemma outside {u x y : Fin n} (hy : y ∈ good G u)
    (ux : G.Adj u x) (xy : G.Adj x y) :
    y ∈ N G x \ links G U x := by
  refine mem_sdiff.mpr ⟨(memN G).mpr xy,?_⟩
  intro h
  obtain ⟨z,hz,hyz⟩ := (mem_filter.mp h).2
  exact (mem_filter.mp hy).2 ⟨x,(memN G).mpr ux,xy,z,(mem_filter.mp hz).2,hyz⟩

private lemma paths_le (D : Data G U) {u x : Fin n} (hd : (N G u).card = 10)
    (hx : x ∈ N G u) : paths G u x ≤ 2 := by
  refine le_trans (card_le_card ?_) (tSing_cap G D hd hx)
  intro y hy
  obtain ⟨hy,_,xy⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨(mem_filter.mp hy).1,xy⟩

private lemma paths_inside (D : Data G U) (u : Fin n) {x : Fin n} (hx : x ∈ U) :
    paths G u x ≤ (N G x).card - 8 := by
  have sub : ((good G u).filter fun y => G.Adj u x ∧ G.Adj x y) ⊆ N G x \ links G U x := by
    intro y hy
    obtain ⟨hy,ux,xy⟩ := mem_filter.mp hy
    exact outside G hy ux xy
  refine (card_le_card sub).trans ?_
  rw [card_sdiff_of_subset (links_sub G U x)]
  have := D.core.eight x hx
  omega

private lemma paths_total (u : Fin n) :
    (good G u).card = ∑ x ∈ N G u, paths G u x := by
  have he : ∑ y ∈ good G u, c G u y = (good G u).card := by
    simpa using (sum_congr (s₁ := good G u) (s₂ := good G u)
      (f := c G u) (g := fun _ => 1) rfl
      (fun _ hy => (mem_filter.mp (mem_filter.mp hy).1).2.2.2))
  rw [← he,csum]
  apply sum_congr rfl
  intro x hx
  unfold paths
  simp only [(memN G).mp hx,true_and]


/-- Keep only paths to other degree-ten core vertices. The degree
shortfalls of the internal neighbours pay for all deleted paths, with
one extra unit saved at each of at least eight triangle neighbours. -/
theorem outgoing (D : Data G U) {u : Fin n} (hu : u ∈ ten G U)
    (he : ((singles G u).filter (exceptionalPath G u)).card ≤ 2) :
    4 + outerDef G U u ≤ ∑ x ∈ ten G U, paths G u x := by
  obtain ⟨hu,hd⟩ := mem_filter.mp hu
  let L := links G U u
  let T := N G u \ L
  let S := ten G U
  let f := paths G u
  let k (x : Fin n) := 11 - (N G x).card
  have sub : L ⊆ N G u := links_sub G U u
  have h8 : 8 ≤ L.card := D.core.eight u hu
  have ht : T.card ≤ 2 := by
    have h : T.card = (N G u).card - L.card := card_sdiff_of_subset sub
    omega
  have part : (∑ x ∈ T, f x) + ∑ x ∈ L, f x = (good G u).card :=
    (sum_sdiff sub).trans (paths_total G u).symm
  have splitDef : outerDef G U u + ∑ x ∈ L, k x = shortfall G u := sum_sdiff sub
  have outerBound : (∑ x ∈ T, f x) ≤ 4 := by
    calc
      _ ≤ ∑ _x ∈ T, (2 : ℕ) := sum_le_sum fun x hx => paths_le G D hd (mem_sdiff.mp hx).1
      _ = T.card * 2 := by simp
      _ ≤ 4 := by omega
  have inside : (∑ x ∈ L, f x) + L.card ≤ (∑ x ∈ L, k x) + ∑ x ∈ S, f x := by
    calc
      _ = ∑ x ∈ L, (f x + 1) := by simp [sum_add_distrib]
      _ ≤ ∑ x ∈ L, (k x + if x ∈ S then f x else 0) := by
        apply sum_le_sum
        intro x hx
        have hxu := links_core G U u hx
        have localMax := D.localBound x hxu
        have hp : f x ≤ (N G x).card - 8 := paths_inside G D u hxu
        unfold k
        split
        · omega
        · next h =>
          have hne : (N G x).card ≠ 10 := fun e => h (mem_filter.mpr ⟨hxu,e⟩)
          omega
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_filter]
        exact Nat.add_le_add le_rfl (sum_le_sum_of_subset (fun _ h => (mem_filter.mp h).2))
  have eq : ((singles G u).filter (exceptionalPath G u)).card + (good G u).card =
      (singles G u).card := card_filter_add_card_filter_not (exceptionalPath G u)
  have hm := many G D hu hd
  have hn := D.order
  change 4 + outerDef G U u ≤ ∑ x ∈ S, f x
  omega

/-- Count incoming paths by their last vertex. For a fixed ending edge
xy, all possible sources avoid every neighbour of y other than x.
The two-neighbourhood cover inequality bounds the size of each group. -/
theorem incoming (D : Data G U) {x : Fin n} (hx : x ∈ ten G U) :
    (∑ u ∈ ten G U, paths G u x) ≤ 2 + outerDef G U x := by
  let S := ten G U
  let T := N G x \ links G U x
  let P := fun y => S.filter fun u => y ∈ good G u ∧ G.Adj u x ∧ G.Adj x y
  obtain ⟨hxU,h10⟩ := mem_filter.mp hx
  have ht : T.card ≤ 2 := by
    have e : T.card = (N G x).card - (links G U x).card :=
      card_sdiff_of_subset (links_sub G U x)
    have h8 := D.core.eight x hxU
    omega
  have bound (y : Fin n) (_hy : y ∈ T) : (P y).card ≤ 1 + (11 - (N G y).card) := by
    rcases (P y).eq_empty_or_nonempty with he|⟨a,ha⟩
    · simp [he]
    obtain ⟨_,hay,hax,hxy⟩ := mem_filter.mp ha
    have hnt (z : Fin n) (hxz : G.Adj x z) (hyz : G.Adj y z) : False :=
      (mem_filter.mp hay).2 ⟨x,(memN G).mpr hax,hxy,z,hxz,hyz⟩
    have hP : P y ⊆ N G x := by
      intro v hv
      exact (memN G).mpr (mem_filter.mp hv).2.2.1.symm
    have hb := charge G (h := 12) D.cover x y (N G x \ P y) ((N G y).erase x)
      sdiff_subset (by
        intro w hw
        obtain ⟨hwx,hw⟩ := mem_erase.mp hw
        have hyw := (memN G).mp hw
        refine ⟨fun hxw => hnt w hxw hyw,hyw,?_⟩
        intro v hxv _ hvw
        refine mem_sdiff.mpr ⟨(memN G).mpr hxv,?_⟩
        intro hv
        have sy : y ∈ singles G v := (mem_filter.mp (mem_filter.mp hv).2.1).1
        exact hwx (tSing_eq G sy hxv.symm hxy hvw hyw.symm))
    rw [card_sdiff_of_subset hP] at hb
    have hc := card_erase_add_one ((memN G).mpr hxy.symm)
    have hm := card_le_card hP
    omega
  have eq (u : Fin n) : paths G u x =
      (T.filter fun y => y ∈ good G u ∧ G.Adj u x ∧ G.Adj x y).card := by
    apply congrArg Finset.card
    ext y
    simp only [mem_filter]
    constructor
    · rintro ⟨hy,ux,xy⟩
      exact ⟨outside G hy ux xy,hy,ux,xy⟩
    · exact fun h => h.2
  calc
    _ = ∑ y ∈ T, (P y).card := by
      unfold P S
      simp only [eq,card_filter]
      rw [sum_comm]
    _ ≤ ∑ y ∈ T, (1 + (11 - (N G y).card)) := sum_le_sum bound
    _ = T.card + outerDef G U x := by rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one]; rfl
    _ ≤ _ := Nat.add_le_add_right ht _

theorem impossible (D : Data G U)
    (exc : ∀ u, (N G u).card = 10 → ((singles G u).filter (exceptionalPath G u)).card ≤ 2) :
    False := by
  obtain ⟨w,hw⟩ := ten_nonempty G D
  have each (v : Fin n) (hv : v ∈ ten G U) :
      (∑ u ∈ ten G U, paths G u v) < ∑ x ∈ ten G U, paths G v x := by
    have hi := incoming G D hv
    have ho := outgoing G D hv (exc v (mem_filter.mp hv).2)
    omega
  have lt := Finset.sum_lt_sum (s := ten G U)
    (f := fun v => ∑ u ∈ ten G U, paths G u v)
    (g := fun v => ∑ x ∈ ten G U, paths G v x)
    (fun v hv => (each v hv).le) ⟨w,hw,each w hw⟩
  rw [sum_comm] at lt
  exact lt_irrefl _ lt

end E151Next.HighDegree
#print axioms E151Next.HighDegree.impossible
