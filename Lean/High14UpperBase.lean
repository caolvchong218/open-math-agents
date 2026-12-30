import High13Full

namespace E151Next.Frontier14

open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))

structure Data (U : Finset (Fin n)) : Prop where
  order : 67 ≤ n
  diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w
  cover : ∀ (u v : Fin n) (C : Finset (Fin n)),
    (∀ x y, G.Adj u x → ¬ G.Adj v x → G.Adj v y → ¬ G.Adj u y →
      G.Adj x y → x ∈ C ∨ y ∈ C) →
    (univ.filter fun x => (G.Adj u x ∨ G.Adj v x) ∧ x ∉ C).card < 14
  degree : ∀ v, (N G v).card < 14
  core : CoreData G U
  strong : ∀ u ∈ U, 20 ≤ linkSum G u
  fail : ¬ G.cliqueTransversalNumber ≤ n - 14

noncomputable def shortfall (u : Fin n) := ∑ x ∈ N G u, (13 - (N G x).card)

noncomputable def outerDef (U : Finset (Fin n)) (u : Fin n) :=
  ∑ x ∈ N G u \ links G U u, (13 - (N G x).card)

variable {U : Finset (Fin n)} {d : ℕ}

private lemma tSing_eq {u x y z : Fin n} (hs : y ∈ singles G u)
    (hu : G.Adj u x) (hxy : G.Adj x y) (hz : G.Adj u z) (hzy : G.Adj z y) : z = x := by
  have hc : ((N G u).filter (G.Adj y)).card = 1 := (mem_filter.mp hs).2.2.2
  obtain ⟨w,hw⟩ := card_eq_one.mp hc
  have h1 : x ∈ (N G u).filter (G.Adj y) := mem_filter.mpr ⟨(memN G).mpr hu,hxy.symm⟩
  have h2 : z ∈ (N G u).filter (G.Adj y) := mem_filter.mpr ⟨(memN G).mpr hz,hzy.symm⟩
  rw [hw,mem_singleton] at h1 h2
  exact h2.trans h1.symm

private lemma tSing_cap (D : Data G U) {u x : Fin n}
    (hd : (N G u).card = d) (hx : x ∈ N G u) :
    ((singles G u).filter (G.Adj x)).card ≤ 14 - d := by
  have h := charge G (h := 14) D.cover u x {x} ((singles G u).filter (G.Adj x))
      (singleton_subset_iff.mpr hx) (by
    intro y hy
    obtain ⟨hs,hxy⟩ := mem_filter.mp hy
    refine ⟨(mem_filter.mp hs).2.2.1,hxy,?_⟩
    intro z hz _ hzy
    exact mem_singleton.mpr (tSing_eq G hs ((memN G).mp hx) hxy hz hzy))
  rw [card_singleton] at h
  omega


private lemma outside {u x y : Fin n} (hy : y ∈ good G u)
    (ux : G.Adj u x) (xy : G.Adj x y) :
    y ∈ N G x \ links G U x := by
  refine mem_sdiff.mpr ⟨(memN G).mpr xy,?_⟩
  intro h
  obtain ⟨z,hz,hyz⟩ := (mem_filter.mp h).2
  exact (mem_filter.mp hy).2 ⟨x,(memN G).mpr ux,xy,z,(mem_filter.mp hz).2,hyz⟩

private lemma paths_le (D : Data G U) {u x : Fin n} (hd : (N G u).card = d)
    (hx : x ∈ N G u) : paths G u x ≤ 14 - d := by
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


noncomputable def insideDef (U : Finset (Fin n)) (x : Fin n) :=
  ∑ u ∈ links G U x, (13 - (N G u).card)

noncomputable def lowLinks (U : Finset (Fin n)) (x : Fin n) :=
  ((links G U x).filter fun u => (N G u).card < 12).card

/-- Count actual nontriangle paths from high-degree sources. At the
other sources send two units to every triangle neighbour instead. -/
noncomputable def sent (U : Finset (Fin n)) (u x : Fin n) :=
  (if 12 ≤ (N G u).card ∧ x ∈ links G U u then paths G u x else 0) +
    2 * (if u ∈ links G U x ∧ (N G u).card < 12 then 1 else 0)

noncomputable def outflow (U : Finset (Fin n)) (u : Fin n) := ∑ x ∈ U, sent G U u x
noncomputable def inflow (U : Finset (Fin n)) (x : Fin n) := ∑ u ∈ U, sent G U u x

theorem incoming (D : Data G U) (x : Fin n) :
    inflow G U x ≤ 2 * outerDef G U x + 2 * lowLinks G U x ∧
    inflow G U x + (links G U x).card ≤
      (N G x).card + outerDef G U x + 2 * lowLinks G U x := by
  let T := N G x \ links G U x
  let P := fun y => U.filter fun u => (12 ≤ (N G u).card ∧ x ∈ links G U u) ∧
    y ∈ good G u ∧ G.Adj u x ∧ G.Adj x y
  have ht : T.card + (links G U x).card = (N G x).card := by
    have e : T.card = (N G x).card - (links G U x).card :=
      card_sdiff_of_subset (links_sub G U x)
    have h8 := card_le_card (links_sub G U x)
    omega
  have bound (y : Fin n) (_hy : y ∈ T) :
      (P y).card ≤ 2 * (13 - (N G y).card) ∧ (P y).card ≤ 1 + (13 - (N G y).card) := by
    rcases (P y).eq_empty_or_nonempty with he|⟨a,ha⟩
    · simp [he]
    obtain ⟨_,⟨_,hlink⟩,hay,hax,hxy⟩ := mem_filter.mp ha
    have hnt (z : Fin n) (hxz : G.Adj x z) (hyz : G.Adj y z) : False :=
      (mem_filter.mp hay).2 ⟨x,(memN G).mpr hax,hxy,z,hxz,hyz⟩
    have below : (N G y).card < 13 := by
      obtain ⟨z,hz,hxz⟩ := (mem_filter.mp hlink).2
      have haz := (mem_filter.mp hz).2
      have h := charge G (h := 14) D.cover y z ∅ {a} (empty_subset _) (by
        intro w hw
        obtain rfl : w = a := mem_singleton.mp hw
        refine ⟨fun h => (mem_filter.mp (mem_filter.mp hay).1).2.2.1 h.symm,haz.symm,?_⟩
        intro v hyv nzv hvw
        have vx := tSing_eq G (mem_filter.mp hay).1 hax hxy hvw.symm hyv.symm
        exact (nzv (vx.symm ▸ hxz.symm)).elim)
      rw [card_singleton,card_empty] at h
      omega
    have hP : P y ⊆ N G x := by
      intro v hv
      exact (memN G).mpr (mem_filter.mp hv).2.2.2.1.symm
    have hb := charge G (h := 14) D.cover x y (N G x \ P y) ((N G y).erase x)
      sdiff_subset (by
        intro w hw
        obtain ⟨hwx,hw⟩ := mem_erase.mp hw
        have hyw := (memN G).mp hw
        refine ⟨fun hxw => hnt w hxw hyw,hyw,?_⟩
        intro v hxv _ hvw
        refine mem_sdiff.mpr ⟨(memN G).mpr hxv,?_⟩
        intro hv
        have sy : y ∈ singles G v := (mem_filter.mp (mem_filter.mp hv).2.2.1).1
        exact hwx (tSing_eq G sy hxv.symm hxy hvw hyw.symm))
    rw [card_sdiff_of_subset hP] at hb
    have hc := card_erase_add_one ((memN G).mpr hxy.symm)
    have hm := card_le_card hP
    omega

  have eq (u : Fin n) :
      (if 12 ≤ (N G u).card ∧ x ∈ links G U u then paths G u x else 0) =
      (T.filter fun y => (12 ≤ (N G u).card ∧ x ∈ links G U u) ∧
        y ∈ good G u ∧ G.Adj u x ∧ G.Adj x y).card := by
    by_cases ok : 12 ≤ (N G u).card ∧ x ∈ links G U u
    · rw [if_pos ok]
      apply congrArg Finset.card
      ext y
      simp only [mem_filter]
      exact ⟨fun h => ⟨outside G h.1 h.2.1 h.2.2,ok,h⟩,fun h => h.2.2⟩
    · rw [if_neg ok]
      simp [ok]
  have total : inflow G U x = (∑ y ∈ T, (P y).card) + 2 * lowLinks G U x := by
    unfold inflow sent
    rw [sum_add_distrib]
    congr 1
    · unfold P
      simp only [eq,card_filter]
      rw [sum_comm]
    · rw [← mul_sum, ← card_filter]
      congr 1
      apply congrArg Finset.card
      ext u
      simp only [mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨links_core G U x h.1,h⟩⟩
  have first : (∑ y ∈ T, (P y).card) ≤ 2 * outerDef G U x := by
    unfold outerDef
    rw [mul_sum]
    exact sum_le_sum fun y hy => (bound y hy).1
  have second : (∑ y ∈ T, (P y).card) ≤ T.card + outerDef G U x := by
    refine (sum_le_sum (s := T) (fun y hy => (bound y hy).2)).trans_eq ?_
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one]
    rfl
  omega


theorem symmetric {x u : Fin n} (hu : u ∈ U) (hx : x ∈ links G U u) :
    u ∈ links G U x := by
  obtain ⟨hx,y,hy,hxy⟩ := mem_filter.mp hx
  obtain ⟨hy,huy⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hu,(mem_filter.mp hx).2.symm⟩,
    y,mem_filter.mpr ⟨hy,hxy⟩,huy⟩

theorem low_out {u : Fin n} (hu : u ∈ U) (hd : (N G u).card < 12) :
    2 * (links G U u).card ≤ outflow G U u := by
  calc
    _ = ∑ _x ∈ links G U u, (2 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ links G U u, sent G U u x := by
      apply sum_le_sum
      intro x hx
      unfold sent
      rw [if_pos (And.intro (symmetric G hu hx) hd)]
      omega
    _ ≤ _ := sum_le_sum_of_subset (links_core G U u)

theorem high_out (D : Data G U) {u : Fin n} (hd : (N G u).card = d) (hi : 12 ≤ d) :
    (singles G u).card ≤ (exceptional G u).card +
      (d - (links G U u).card) * (14 - d) + outflow G U u := by
  let L := links G U u
  let T := N G u \ L
  have sub : L ⊆ N G u := links_sub G U u
  have hT : T.card = d - (links G U u).card := by
    rw [← hd]
    exact card_sdiff_of_subset sub
  have out : (∑ x ∈ T, paths G u x) ≤ T.card * (14 - d) := by
    simpa using (sum_le_sum (s := T) (f := paths G u) (g := fun _ => 14 - d)
      (fun _ hx => paths_le G D hd (mem_sdiff.mp hx).1))
  rw [hT] at out
  have inc : (∑ x ∈ L, paths G u x) ≤ outflow G U u := by
    refine (sum_le_sum (g := sent G U u) ?_).trans (sum_le_sum_of_subset (links_core G U u))
    intro x hx
    unfold sent
    rw [if_pos (And.intro (show 12 ≤ (N G u).card by omega) hx)]
    exact Nat.le_add_right _ _
  have splitSum : (∑ x ∈ T, paths G u x) + ∑ x ∈ L, paths G u x = (good G u).card :=
    (sum_sdiff sub).trans (paths_total G u).symm
  have e : (singles G u).filter (exceptionalPath G u) = exceptional G u := by
    ext x
    simp only [exceptional,exceptionalPath,mem_filter]
  have eq : ((singles G u).filter (exceptionalPath G u)).card + (good G u).card =
      (singles G u).card := card_filter_add_card_filter_not (exceptionalPath G u)
  rw [e] at eq
  omega

private lemma full_no_exception (D : Data G U) {u : Fin n} (hd : (N G u).card = 13) :
    (exceptional G u).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hsy,x,hx,xy,z,xz,yz⟩ := mem_filter.mp hy
  have hb := charge G (h := 14) D.cover u z ∅ {y} (empty_subset _) (by
    intro w hw
    obtain rfl : w = y := mem_singleton.mp hw
    refine ⟨(mem_filter.mp hsy).2.2.1,yz.symm,?_⟩
    intro v huv nzv hvw
    have vx := tSing_eq G hsy ((memN G).mp hx) xy huv hvw
    exact (nzv (vx.symm ▸ xz.symm)).elim)
  rw [card_singleton,card_empty] at hb
  omega

lemma degsum (D : Data G U) (u : Fin n) :
    (∑ x ∈ N G u, (N G x).card) + shortfall G u = (N G u).card * 13 := by
  unfold shortfall
  rw [← sum_add_distrib]
  trans ∑ _x ∈ N G u, 13
  · apply sum_congr rfl
    intro x _
    exact Nat.add_sub_of_le (Nat.le_of_lt_succ (D.degree x))
  · simp

theorem full_required (D : Data G U) {u : Fin n}
    (hd : (N G u).card = 13) :
    4 * n + linkSum G u + 2 * shortfall G u + 7 * (links G U u).card ≤
      381 + (singles G u).card := by
  have h := HighSwap.four_count G (d := 13) D.fail D.core hd
  have he := degsum G D u
  rw [hd] at he
  omega

theorem near_required (D : Data G U) {u : Fin n}
    (hd : (N G u).card = 12) :
    4 * n + linkSum G u + 2 * shortfall G u + 7 * (links G U u).card ≤
      376 + (singles G u).card := by
  have h1 := HighSwap.near_units G (d := 12) D.fail D.diam hd
    (fun _ hx => HighSwap.weak_price_column G (d := 12) D.fail hd hx)
  have h2 := HighSwap.outside_walks G u
  have h3 := HighSwap.bare_capacity G D.core u
  have sz : (outer G u).card + (N G u).card + 1 = n := by
    have := HighSwap.outside_size G u (mem_univ u)
    rw [card_univ,Fintype.card_fin] at this
    exact this
  have h := degsum G D u
  rw [hd] at h
  omega

theorem low_charge (x : Fin n) : 2 * lowLinks G U x ≤ insideDef G U x := by
  unfold lowLinks insideDef
  rw [card_filter,mul_sum]
  apply sum_le_sum
  intro u _
  split <;> omega

/-- Bound each core contribution by 22 at order 77 and above.
A vertex of degree at most eleven sends two units per internal link.
This is paid for by the shortfall in its degree at every recipient. -/
theorem balance (D : Data G U) (hn : 77 ≤ n) {u : Fin n} (hu : u ∈ U) :
    linkSum G u + inflow G U u ≤ 22 + outflow G U u := by
  have splitDef : outerDef G U u + insideDef G U u = shortfall G u :=
    sum_sdiff (links_sub G U u)
  have aux := low_charge G (U := U) u
  obtain ⟨i1,i2⟩ := incoming G D u
  have h8 := D.core.eight u hu
  have hm := h8.trans (card_le_card (links_sub G U u))
  have hmax := D.degree u
  by_cases hd : (N G u).card = 13
  · have ho := high_out G D hd (by decide)
    have ex := full_no_exception G D hd
    have need := full_required G D hd
    omega
  by_cases h12 : (N G u).card = 12
  · have ho := high_out G D h12 (by decide)
    have ex := exceptional_general G (d := 12) D.fail u h12
    have need := near_required G D h12
    omega
  have ho := low_out G hu (by omega)
  have hb : 2*n + (N G u).card ^ 2 + linkSum G u + excess G u + shortfall G u ≤
      2 + 28 * (N G u).card := budget G (h := 14) D.cover D.diam D.degree u
  have cases : (N G u).card = 8 ∨ (N G u).card = 9 ∨
      (N G u).card = 10 ∨ (N G u).card = 11 := by omega
  rcases cases with h|h|h|h <;> rw [h] at hb <;> omega

theorem total (U : Finset (Fin n)) :
    (∑ u ∈ U, inflow G U u) = ∑ u ∈ U, outflow G U u := by
  unfold inflow outflow
  rw [sum_comm]

theorem order_bound (D : Data G U) (lower : 24 * U.card ≤ ∑ u ∈ U, linkSum G u) :
    n ≤ 76 := by
  by_contra! hn
  have h := sum_le_sum (s := U) fun _ hu => balance G D hn hu
  rw [sum_add_distrib,sum_add_distrib,total,sum_const,smul_eq_mul] at h
  have hne := card_pos.mpr D.core.ne
  omega

end E151Next.Frontier14
#print axioms E151Next.Frontier14.order_bound
