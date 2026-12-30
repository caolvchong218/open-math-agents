import High13Exceptional

namespace E151Next.Sparse13

open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))

structure Data (d : ℕ) (U : Finset (Fin n)) : Prop where
  order : 61 ≤ n
  degreeCase : d = 10 ∨ d = 11
  diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w
  cover : ∀ (u v : Fin n) (C : Finset (Fin n)),
    (∀ x y, G.Adj u x → ¬ G.Adj v x → G.Adj v y → ¬ G.Adj u y →
      G.Adj x y → x ∈ C ∨ y ∈ C) →
    (univ.filter fun x => (G.Adj u x ∨ G.Adj v x) ∧ x ∉ C).card < 13
  degree : ∀ v, (N G v).card < 13
  core : CoreData G U
  strong : ∀ u ∈ U, 20 ≤ linkSum G u
  localBound : ∀ u ∈ U, (N G u).card ≤ d
  fail : ¬ G.cliqueTransversalNumber ≤ n - 13

noncomputable def full (d : ℕ) (U : Finset (Fin n)) :=
  U.filter fun x => (N G x).card = d

noncomputable def shortfall (u : Fin n) := ∑ x ∈ N G u, (12 - (N G x).card)

noncomputable def outerDef (U : Finset (Fin n)) (u : Fin n) :=
  ∑ x ∈ N G u \ links G U u, (12 - (N G x).card)

def exceptionalPath (u y : Fin n) : Prop :=
  ∃ x ∈ N G u, G.Adj x y ∧ ∃ z, G.Adj x z ∧ G.Adj y z

noncomputable def good (u : Fin n) :=
  (singles G u).filter fun y => ¬ exceptionalPath G u y

noncomputable def paths (u x : Fin n) :=
  ((good G u).filter fun y => G.Adj u x ∧ G.Adj x y).card

variable {U : Finset (Fin n)} {d : ℕ}

private lemma tSing_eq {u x y z : Fin n} (hs : y ∈ singles G u)
    (hu : G.Adj u x) (hxy : G.Adj x y) (hz : G.Adj u z) (hzy : G.Adj z y) : z = x := by
  have hc : ((N G u).filter (G.Adj y)).card = 1 := (mem_filter.mp hs).2.2.2
  obtain ⟨w,hw⟩ := card_eq_one.mp hc
  have h1 : x ∈ (N G u).filter (G.Adj y) := mem_filter.mpr ⟨(memN G).mpr hu,hxy.symm⟩
  have h2 : z ∈ (N G u).filter (G.Adj y) := mem_filter.mpr ⟨(memN G).mpr hz,hzy.symm⟩
  rw [hw,mem_singleton] at h1 h2
  exact h2.trans h1.symm

private lemma tSing_cap (D : Data G d U) {u x : Fin n}
    (hd : (N G u).card = d) (hx : x ∈ N G u) :
    ((singles G u).filter (G.Adj x)).card ≤ 13 - d := by
  have h := charge G (h := 13) D.cover u x {x} ((singles G u).filter (G.Adj x))
      (singleton_subset_iff.mpr hx) (by
    intro y hy
    obtain ⟨hs,hxy⟩ := mem_filter.mp hy
    refine ⟨(mem_filter.mp hs).2.2.1,hxy,?_⟩
    intro z hz _ hzy
    exact mem_singleton.mpr (tSing_eq G hs ((memN G).mp hx) hxy hz hzy))
  rw [card_singleton] at h
  omega


private lemma many (D : Data G d U) {u : Fin n} (_hu : u ∈ U)
    (hd : (N G u).card = d) :
    2*n + linkSum G u + excess G u + shortfall G u ≤ 2 + 13*d + (singles G u).card := by
  have h := reach G D.diam u
  rw [csum G u univ,hd] at h
  have he : (∑ x ∈ N G u, (univ.filter (G.Adj x)).card) + shortfall G u = d * 12 := by
    unfold shortfall
    rw [← sum_add_distrib]
    trans ∑ _x ∈ N G u, 12
    · apply sum_congr rfl
      intro x _
      change (N G x).card + (12 - (N G x).card) = 12
      have := D.degree x
      omega
    · simp [hd]
  unfold linkSum excess
  omega

private lemma outside {u x y : Fin n} (hy : y ∈ good G u)
    (ux : G.Adj u x) (xy : G.Adj x y) :
    y ∈ N G x \ links G U x := by
  refine mem_sdiff.mpr ⟨(memN G).mpr xy,?_⟩
  intro h
  obtain ⟨z,hz,hyz⟩ := (mem_filter.mp h).2
  exact (mem_filter.mp hy).2 ⟨x,(memN G).mpr ux,xy,z,(mem_filter.mp hz).2,hyz⟩

private lemma paths_le (D : Data G d U) {u x : Fin n} (hd : (N G u).card = d)
    (hx : x ∈ N G u) : paths G u x ≤ 13 - d := by
  refine le_trans (card_le_card ?_) (tSing_cap G D hd hx)
  intro y hy
  obtain ⟨hy,_,xy⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨(mem_filter.mp hy).1,xy⟩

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

/-- Count incoming paths by their last vertex. For a fixed ending edge
xy, all possible sources avoid every neighbour of y other than x.
The two-neighbourhood cover inequality bounds the size of each group. -/
theorem incoming (D : Data G d U) {x : Fin n} :
    (∑ u ∈ full G d U, paths G u x) + (links G U x).card ≤ (N G x).card + outerDef G U x := by
  let S := full G d U
  let T := N G x \ links G U x
  let P := fun y => S.filter fun u => y ∈ good G u ∧ G.Adj u x ∧ G.Adj x y
  have ht : T.card + (links G U x).card = (N G x).card := by
    have e : T.card = (N G x).card - (links G U x).card :=
      card_sdiff_of_subset (links_sub G U x)
    have h8 := card_le_card (links_sub G U x)
    omega
  have bound (y : Fin n) (_hy : y ∈ T) : (P y).card ≤ 1 + (12 - (N G y).card) := by
    rcases (P y).eq_empty_or_nonempty with he|⟨a,ha⟩
    · simp [he]
    obtain ⟨_,hay,hax,hxy⟩ := mem_filter.mp ha
    have hnt (z : Fin n) (hxz : G.Adj x z) (hyz : G.Adj y z) : False :=
      (mem_filter.mp hay).2 ⟨x,(memN G).mpr hax,hxy,z,hxz,hyz⟩
    have hP : P y ⊆ N G x := by
      intro v hv
      exact (memN G).mpr (mem_filter.mp hv).2.2.1.symm
    have hb := charge G (h := 13) D.cover x y (N G x \ P y) ((N G y).erase x)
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
  suffices step : (∑ u ∈ full G d U, paths G u x) ≤ T.card + outerDef G U x by omega
  calc
    _ = ∑ y ∈ T, (P y).card := by
      unfold P S
      simp only [eq,card_filter]
      rw [sum_comm]
    _ ≤ ∑ y ∈ T, (1 + (12 - (N G y).card)) := sum_le_sum bound
    _ = T.card + outerDef G U x := by rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one]; rfl


private lemma bounded (D : Data G d U) {x : Fin n} (hx : x ∈ U) (u : Fin n) :
    paths G u x ≤ (N G x).card - 8 := by
  have sub : ((good G u).filter fun y => G.Adj u x ∧ G.Adj x y) ⊆ N G x \ links G U x := by
    intro y hy
    obtain ⟨hy,ux,xy⟩ := mem_filter.mp hy
    exact outside G hy ux xy
  refine (card_le_card sub).trans ?_
  rw [card_sdiff_of_subset (links_sub G U x)]
  have := D.core.eight x hx
  omega

/-- Pick a full degree-d vertex where the outgoing count does not
exceed the incoming count, and keep track of the deleted endpoints. -/
theorem low (D : Data G d U) (exists_d : ∃ u ∈ U, (N G u).card = d) :
    ∃ u ∈ U, (N G u).card = d ∧
      ((d = 10 ∧ (singles G u).card ≤ 2 + shortfall G u) ∨
       (d = 11 ∧ (singles G u).card + 5 ≤ 2 * shortfall G u)) := by
  let S := full G d U
  obtain ⟨w,hw,hdw⟩ := exists_d
  have hwS : w ∈ S := mem_filter.mpr ⟨hw,hdw⟩
  obtain ⟨u,huS,bal⟩ : ∃ u ∈ S, (∑ x ∈ S, paths G u x) ≤ ∑ v ∈ S, paths G v u := by
    by_contra! strict
    have lt := sum_lt_sum (s := S)
      (f := fun x => ∑ v ∈ S, paths G v x) (g := fun v => ∑ x ∈ S, paths G v x)
      (fun v hv => (strict v hv).le) ⟨w,hwS,strict w hwS⟩
    rw [sum_comm] at lt
    exact lt_irrefl _ lt
  obtain ⟨hu,hd⟩ := mem_filter.mp huS
  refine ⟨u,hu,hd,?_⟩
  let L := links G U u
  let T := N G u \ L
  let f := paths G u
  let k (x : Fin n) := 12 - (N G x).card
  have sub : L ⊆ N G u := links_sub G U u
  have h8 : 8 ≤ L.card := D.core.eight u hu
  have ht : T.card + L.card = d := by
    have h : T.card = (N G u).card - L.card := card_sdiff_of_subset sub
    have := card_le_card sub
    omega
  have part : (∑ x ∈ T, f x) + ∑ x ∈ L, f x = (good G u).card :=
    (sum_sdiff sub).trans (paths_total G u).symm
  have splitDef : outerDef G U u + ∑ x ∈ L, k x = shortfall G u := sum_sdiff sub
  have outerBound : (∑ x ∈ T, f x) ≤ T.card * (13 - d) := by
    simpa using (sum_le_sum (s := T) (f := f) (g := fun _ => 13 - d)
      (fun _ hx => paths_le G D hd (mem_sdiff.mp hx).1))
  have inside : (∑ x ∈ L, f x) + L.card * 2 ≤
      (d - 9) * (∑ x ∈ L, k x) + ∑ x ∈ S, f x := by
    calc
      _ = ∑ x ∈ L, (f x + 2) := by simp [sum_add_distrib]
      _ ≤ ∑ x ∈ L, ((d - 9) * k x + if x ∈ S then f x else 0) := by
        apply sum_le_sum
        intro x hx
        have hxu := links_core G U u hx
        have localMax := D.localBound x hxu
        have hp : f x ≤ (N G x).card - 8 := bounded G D hxu u
        unfold k
        by_cases hf : x ∈ S
        · rw [if_pos hf]
          rcases D.degreeCase with hd' | hd' <;> rw [hd'] <;> omega
        · rw [if_neg hf]
          have hne : (N G x).card ≠ d := fun e => hf (mem_filter.mpr ⟨hxu,e⟩)
          rcases D.degreeCase with hd' | hd' <;> rw [hd'] <;> omega
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_filter, ← mul_sum]
        exact Nat.add_le_add le_rfl (sum_le_sum_of_subset (fun _ h => (mem_filter.mp h).2))
  have hinc : (∑ v ∈ S, paths G v u) + L.card ≤ d + outerDef G U u := by
    rw [← hd]
    exact incoming G D
  have count : (∑ x ∈ S, f x) + L.card ≤ d + outerDef G U u :=
    (Nat.add_le_add bal le_rfl).trans hinc
  have e : (singles G u).filter (exceptionalPath G u) = exceptional G u := by
    ext x
    simp only [exceptional,exceptionalPath,mem_filter]
  have eq : ((singles G u).filter (exceptionalPath G u)).card + (good G u).card =
      (singles G u).card := card_filter_add_card_filter_not (exceptionalPath G u)
  rw [e] at eq
  rcases D.degreeCase with h10|h11
  · have he := exceptional_ten G D.fail D.cover (hd.trans h10)
    rw [h10] at outerBound inside
    omega
  · have he := exceptional_general G (d := 11) D.fail u (hd.trans h11)
    rw [h11] at outerBound inside
    omega

private theorem degree_eleven (D : Data G 11 U) :
    ∃ u ∈ U, (N G u).card = 11 := by
  by_contra none
  have cap (v : Fin n) (hv : v ∈ U) : (N G v).card ≤ 10 := by
    have hne : (N G v).card ≠ 11 := fun h => none ⟨v,hv,h⟩
    have := D.localBound v hv
    omega
  have hasTen : ∃ u ∈ U, (N G u).card = 10 := by
    by_contra noTen
    obtain ⟨u,hu⟩ := D.core.ne
    have lo (v : Fin n) (hv : v ∈ U) : (N G v).card ≤ 9 := by
      have hne : (N G v).card ≠ 10 := fun h => noTen ⟨v,hv,h⟩
      have := cap v hv
      omega
    have h8 := D.core.eight u hu
    have hsum : 24 ≤ ∑ v ∈ N G u, (12 - (N G v).card) := by
      calc
        24 ≤ (links G U u).card * 3 := by omega
        _ = ∑ _v ∈ links G U u, (3 : ℕ) := by simp
        _ ≤ ∑ v ∈ links G U u, (12 - (N G v).card) := by
          apply sum_le_sum
          intro v hv
          have := lo v (links_core G U u hv)
          omega
        _ ≤ _ := sum_le_sum_of_subset (links_sub G U u)
    have hb := budget G (h := 13) D.cover D.diam D.degree u
    rw [show (13 : ℕ) - 1 = 12 by decide] at hb
    have hs : 20 ≤ ∑ x ∈ N G u, c G u x := D.strong u hu
    have hmin := h8.trans (card_le_card (links_sub G U u))
    have hmax := lo u hu
    have hn := D.order
    have cases : (N G u).card = 8 ∨ (N G u).card = 9 := by omega
    rcases cases with h|h <;> rw [h] at hb <;> omega
  have D10 : Data G 10 U := ⟨D.order,Or.inl rfl,D.diam,D.cover,D.degree,D.core,D.strong,cap,D.fail⟩
  obtain ⟨v,hv,hd,hs⟩ := low G D10 hasTen
  have := many G D10 hv hd
  have hn := D.order
  have hl := D.strong v hv
  omega

theorem few_eleven (D : Data G 11 U) : ∃ u ∈ U, (N G u).card = 11 ∧
    (singles G u).card + 5 ≤ 2 * shortfall G u := by
  obtain ⟨u,hu,hd,hs⟩ := low G D (degree_eleven G D)
  exact ⟨u,hu,hd,by omega⟩

end E151Next.Sparse13

namespace E151Next

open SimpleGraph Finset E151Bounded OMA.R_Erdos151_erdos_151_R3
open scoped Classical

theorem high13_low_eleven {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}
    (hn : 61 ≤ n) (he : Erdos151.H n = 13)
    (fail : ¬ G.cliqueTransversalNumber ≤ n - Erdos151.H n)
    (diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w)
    (K : CoreData G U) (strong : ∀ u ∈ U, 20 ≤ linkSum G u)
    (no : ∀ v ∈ U, (N G v).card ≤ 11) :
    ∃ u ∈ U, (N G u).card = 11 ∧
      (singles G u).card + 5 ≤ 2 * (∑ x ∈ N G u, (12 - (N G x).card)) := by
  apply Sparse13.few_eleven G (U := U)
  refine ⟨hn, Or.inr rfl, diam, ?_, ?_, K, strong, no, ?_⟩
  · intro u v C cover
    rw [← he]
    by_contra! large
    exact fail ((union_of_two_neighbors G u v C cover).trans (Nat.sub_le_sub_left large _))
  · intro v
    rw [← he]
    exact lt_of_not_ge (fun h => fail (neighborhood_bound G v h))
  · rwa [← he]

end E151Next

#print axioms E151Next.high13_low_eleven
