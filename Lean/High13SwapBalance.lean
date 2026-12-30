import High13Flow
import High13SwapLoss

namespace E151Next.NearFlow

open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))

structure Data (U : Finset (Fin n)) : Prop where
  order : 61 ≤ n
  diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w
  cover : ∀ (u v : Fin n) (C : Finset (Fin n)),
    (∀ x y, G.Adj u x → ¬ G.Adj v x → G.Adj v y → ¬ G.Adj u y →
      G.Adj x y → x ∈ C ∨ y ∈ C) →
    (univ.filter fun x => (G.Adj u x ∨ G.Adj v x) ∧ x ∉ C).card < 13
  degree : ∀ v, (N G v).card < 13
  core : CoreData G U
  strong : ∀ u ∈ U, 20 ≤ linkSum G u
  fail : ¬ G.cliqueTransversalNumber ≤ n - 13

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


private lemma many (D : Data G U) {u : Fin n} (_hu : u ∈ U)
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

private lemma paths_le (D : Data G U) {u x : Fin n} (hd : (N G u).card = d)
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


theorem incoming (D : Data G U) (x : Fin n) :
    inflow G U x ≤ 2 * outerDef G U x + lowLinks G U x ∧
    inflow G U x + (links G U x).card ≤
      (N G x).card + outerDef G U x + lowLinks G U x := by
  let T := N G x \ links G U x
  let P := fun y => U.filter fun u => (10 ≤ (N G u).card ∧ x ∈ links G U u) ∧
    y ∈ good G u ∧ G.Adj u x ∧ G.Adj x y
  have ht : T.card + (links G U x).card = (N G x).card := by
    have e : T.card = (N G x).card - (links G U x).card :=
      card_sdiff_of_subset (links_sub G U x)
    have h8 := card_le_card (links_sub G U x)
    omega
  have bound (y : Fin n) (_hy : y ∈ T) :
      (P y).card ≤ 2 * (12 - (N G y).card) ∧ (P y).card ≤ 1 + (12 - (N G y).card) := by
    rcases (P y).eq_empty_or_nonempty with he|⟨a,ha⟩
    · simp [he]
    obtain ⟨_,⟨_,hlink⟩,hay,hax,hxy⟩ := mem_filter.mp ha
    have hnt (z : Fin n) (hxz : G.Adj x z) (hyz : G.Adj y z) : False :=
      (mem_filter.mp hay).2 ⟨x,(memN G).mpr hax,hxy,z,hxz,hyz⟩
    have below : (N G y).card < 12 := by
      obtain ⟨z,hz,hxz⟩ := (mem_filter.mp hlink).2
      have haz := (mem_filter.mp hz).2
      have h := charge G (h := 13) D.cover y z ∅ {a} (empty_subset _) (by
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
    have hb := charge G (h := 13) D.cover x y (N G x \ P y) ((N G y).erase x)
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
      (if 10 ≤ (N G u).card ∧ x ∈ links G U u then paths G u x else 0) =
      (T.filter fun y => (10 ≤ (N G u).card ∧ x ∈ links G U u) ∧
        y ∈ good G u ∧ G.Adj u x ∧ G.Adj x y).card := by
    by_cases ok : 10 ≤ (N G u).card ∧ x ∈ links G U u
    · rw [if_pos ok]
      apply congrArg Finset.card
      ext y
      simp only [mem_filter]
      exact ⟨fun h => ⟨outside G h.1 h.2.1 h.2.2,ok,h⟩,fun h => h.2.2⟩
    · rw [if_neg ok]
      simp [ok]
  have total : inflow G U x = (∑ y ∈ T, (P y).card) + lowLinks G U x := by
    unfold inflow sent
    rw [sum_add_distrib]
    congr 1
    · unfold P
      simp only [eq,card_filter]
      rw [sum_comm]
    · rw [← card_filter]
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


theorem high_out (D : Data G U) {u : Fin n} (hd : (N G u).card = d) (hi : 10 ≤ d) :
    (singles G u).card ≤ (exceptional G u).card +
      (d - (links G U u).card) * (13 - d) + outflow G U u := by
  let L := links G U u
  let T := N G u \ L
  have sub : L ⊆ N G u := links_sub G U u
  have hT : T.card = d - (links G U u).card := by
    rw [← hd]
    exact card_sdiff_of_subset sub
  have out : (∑ x ∈ T, paths G u x) ≤ T.card * (13 - d) := by
    simpa using (sum_le_sum (s := T) (f := paths G u) (g := fun _ => 13 - d)
      (fun _ hx => paths_le G D hd (mem_sdiff.mp hx).1))
  rw [hT] at out
  have inc : (∑ x ∈ L, paths G u x) ≤ outflow G U u := by
    refine (sum_le_sum (g := sent G U u) ?_).trans (sum_le_sum_of_subset (links_core G U u))
    intro x hx
    unfold sent
    rw [if_pos (And.intro (show 10 ≤ (N G u).card by omega) hx)]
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

private lemma full_no_exception (D : Data G U) {u : Fin n} (hd : (N G u).card = 12) :
    (exceptional G u).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hsy,x,hx,xy,z,xz,yz⟩ := mem_filter.mp hy
  have hb := charge G (h := 13) D.cover u z ∅ {y} (empty_subset _) (by
    intro w hw
    obtain rfl : w = y := mem_singleton.mp hw
    refine ⟨(mem_filter.mp hsy).2.2.1,yz.symm,?_⟩
    intro v huv nzv hvw
    have vx := tSing_eq G hsy ((memN G).mp hx) xy huv hvw
    exact (nzv (vx.symm ▸ xz.symm)).elim)
  rw [card_singleton,card_empty] at hb
  omega

private lemma degsum (D : Data G U) (u : Fin n) :
    (∑ x ∈ N G u, (N G x).card) + shortfall G u = (N G u).card * 12 := by
  unfold shortfall
  rw [← sum_add_distrib]
  trans ∑ _x ∈ N G u, 12
  · apply sum_congr rfl
    intro x _
    exact Nat.add_sub_of_le (Nat.le_of_lt_succ (D.degree x))
  · simp


/-- Extra nonbare edges at neighbours of u. These may come from
the support of the minimal graph or from anywhere else in G. -/
noncomputable def triangleLoss (U : Finset (Fin n)) (u : Fin n) :=
  (∑ x ∈ N G u, triangleDegree G x) - (triangleDegree G u + 7 * (links G U u).card)

lemma triangle_loss_eq (K : CoreData G U) (u : Fin n) :
    triangleDegree G u + 7 * (links G U u).card + triangleLoss G U u =
      ∑ x ∈ N G u, triangleDegree G x := by
  unfold triangleLoss
  apply Nat.add_sub_of_le
  have := bare_capacity G K u
  have := bare_identity G u
  omega

/-- Twice the unavoidable deficit. The low-degree term is kept
separate because incoming single paths then use a different bound. -/
noncomputable def penalty (U : Finset (Fin n)) (u : Fin n) : ℕ :=
  let k := (links G U u).card
  let r := (N G u).card
  let di := insideDef G U u
  let do' := outerDef G U u
  let lo := lowLinks G U u
  let i := inflow G U u
  let o := outflow G U u
  let s := (singles G u).card
  2 * (di - lo) + 8 * (k - 8) +
  if 11 ≤ r then
    2 * (di + triangleLoss G U u + (2 * do' + lo - i)) +
    if r = 12 then
      totalLoss G u + 2 * (12 - k + o - s)
    else
      2 * (1 + (k - 8) + (2 + (11 - k) * 2 + o - s))
  else
    4 * (63 - n) + 2 * (r + do' + lo - (k + i)) + 2 * excess G u +
    if r = 10 then 2 * (10 + (10 - k) * 3 + o - s) else
    if r = 8 then 24 else 0

private lemma near_required (D : Data G U) {u : Fin n} (hd : (N G u).card = 11) :
    linkSum G u + 2 * shortfall G u + 7 * (links G U u).card + triangleLoss G U u ≤
      71 + (singles G u).card + 4 * (63 - n) := by
  have h1 := near_units G (d := 11) D.fail D.diam hd
    (fun _ hx => weak_price_column G (d := 11) D.fail hd hx)
  have h2 := outside_walks G u
  have h3 := bare_identity G u
  have h4 := triangle_loss_eq G D.core u
  have sz : (outer G u).card + (N G u).card + 1 = n := by
    have := outside_size G u (mem_univ u)
    rw [card_univ,Fintype.card_fin] at this
    exact this
  have hi := degsum G D u
  rw [hd] at hi
  omega

private lemma full_required (D : Data G U) {u : Fin n} (hd : (N G u).card = 12) :
    2 * (linkSum G u + 2 * shortfall G u + 7 * (links G U u).card + triangleLoss G U u) +
      totalLoss G u ≤ 152 + 2 * (singles G u).card + 8 * (63 - n) := by
  have h := four_exact G (d := 12) D.fail hd
  have h4 := triangle_loss_eq G D.core u
  have hi := degsum G D u
  rw [hd] at hi
  have hn := D.order
  omega

set_option maxHeartbeats 2400000 in
theorem balance (D : Data G U) {u : Fin n} (hu : u ∈ U) :
    2 * (linkSum G u + inflow G U u) + penalty G U u ≤
      48 + 8 * (63 - n) + 2 * outflow G U u := by
  have splitDef : outerDef G U u + insideDef G U u = shortfall G u :=
    sum_sdiff (links_sub G U u)
  have aux := low_charge G (U := U) u
  obtain ⟨i1,i2⟩ := incoming G D u
  have h8 := D.core.eight u hu
  have hm := h8.trans (card_le_card (links_sub G U u))
  have hk := card_le_card (links_sub G U u)
  have hmax := D.degree u
  have hn := D.order
  by_cases hd : (N G u).card = 12
  · have ho := high_out G D hd (by decide)
    have ex := full_no_exception G D hd
    have need := full_required G D hd
    simp only [penalty,hd,show 11 ≤ 12 by decide,if_true]
    omega
  by_cases h11 : (N G u).card = 11
  · have ho := high_out G D h11 (by decide)
    have ex := exceptional_general G (d := 11) D.fail u h11
    have need := near_required G D h11
    simp only [penalty,h11,le_refl,if_true,show ¬ (11:ℕ) = 12 by decide,if_false]
    omega
  by_cases h10 : (N G u).card = 10
  · have ho := high_out G D h10 (by decide)
    have ex := exceptional_ten G D.fail D.cover h10
    have need := many G D hu h10
    simp only [penalty,h10,show ¬ 11 ≤ 10 by decide,if_true,if_false]
    omega
  have ho := low_out G hu (by omega)
  have hb : 2*n + (N G u).card ^ 2 + linkSum G u + excess G u + shortfall G u ≤
      2 + 26 * (N G u).card := budget G (h := 13) D.cover D.diam D.degree u
  have cases : (N G u).card = 8 ∨ (N G u).card = 9 := by omega
  rcases cases with h|h <;> rw [h] at hb <;> simp [penalty,h] <;> omega

theorem aggregate (D : Data G U) :
    2 * (∑ u ∈ U, linkSum G u) + (∑ u ∈ U, penalty G U u) ≤
      (48 + 8 * (63 - n)) * U.card := by
  have total : (∑ u ∈ U, inflow G U u) = ∑ u ∈ U, outflow G U u := by
    unfold inflow outflow
    rw [sum_comm]
  have h := sum_le_sum (s := U) (fun u hu => balance G D hu)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,total,sum_add_distrib,
      sum_const,smul_eq_mul,← mul_sum,Nat.mul_comm U.card] at h
  omega

theorem total_bound (D : Data G U) (lower : 24 * U.card ≤ ∑ u ∈ U, linkSum G u) :
    (∑ u ∈ U, penalty G U u) ≤ 8 * (63 - n) * U.card := by
  have h := aggregate G D
  rw [Nat.add_mul] at h
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.total_bound
