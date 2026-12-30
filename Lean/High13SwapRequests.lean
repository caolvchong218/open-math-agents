import High13SwapExterior

namespace E151Next.Swap63

open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

private lemma tSing_eq {u x y z : Fin n} (hs : y ∈ singles G u)
    (hu : G.Adj u x) (hxy : G.Adj x y) (hz : G.Adj u z) (hzy : G.Adj z y) : z = x := by
  have hc : ((N G u).filter (G.Adj y)).card = 1 := (mem_filter.mp hs).2.2.2
  obtain ⟨w,hw⟩ := card_eq_one.mp hc
  have h1 : x ∈ (N G u).filter (G.Adj y) := mem_filter.mpr ⟨(memN G).mpr hu,hxy.symm⟩
  have h2 : z ∈ (N G u).filter (G.Adj y) := mem_filter.mpr ⟨(memN G).mpr hz,hzy.symm⟩
  rw [hw,mem_singleton] at h1 h2
  exact h2.trans h1.symm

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

private lemma outside {u x y : Fin n} (hy : y ∈ good G u)
    (ux : G.Adj u x) (xy : G.Adj x y) :
    y ∈ N G x \ links G U x := by
  refine mem_sdiff.mpr ⟨(memN G).mpr xy,?_⟩
  intro h
  obtain ⟨z,hz,hyz⟩ := (mem_filter.mp h).2
  exact (mem_filter.mp hy).2 ⟨x,(memN G).mpr ux,xy,z,(mem_filter.mp hz).2,hyz⟩

/-- Equality in the total flow inequalities implies equality in each
of the upper bounds on incoming paths. -/
private lemma saturated (D : Exact G U) (A : Data G U) {x : Fin n} (hx : x ∈ U) :
    inflow G U x = 2 * outerDef G U x + lowLinks G U x := by
  have total : (∑ u ∈ U, inflow G U u) = ∑ u ∈ U, outflow G U u := by
    unfold inflow outflow
    rw [sum_comm]
  have eq : 24 + outflow G U x ≤ linkSum G x + inflow G U x := by
    by_contra! bad
    have h := sum_lt_sum (s := U) (fun v hv => (balance G A hv).1) ⟨x,hx,bad⟩
    rw [sum_add_distrib,sum_add_distrib,total,sum_const,smul_eq_mul,Nat.mul_comm U.card,D.tot] at h
    omega
  have full := D.full x hx
  have ho := high_out G A full (by decide)
  have he := full_no_exception G A full
  have inc := (incoming G A x).1
  have lt := D.eight x hx
  have defle : outerDef G U x ≤ shortfall G x := sum_le_sum_of_subset sdiff_subset
  have lo : lowLinks G U x = 0 := by
    unfold lowLinks
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨hl,hlo⟩ := mem_filter.mp hu
    exact (D.full u (links_core G U x hl)).not_lt (lt_of_lt_of_le hlo (by decide : 10 ≤ 12))
  have st : linkSum G x + 2 * shortfall G x = 20 + (singles G x).card := D.tight x hx
  omega

private noncomputable def group (U : Finset (Fin n)) (x y : Fin n) :=
  U.filter fun u => (10 ≤ (N G u).card ∧ x ∈ links G U u) ∧
    y ∈ good G u ∧ G.Adj u x ∧ G.Adj x y

/-- Every deficit on an outer edge can be only one. If there is one,
exactly two paths through the core end on that edge. -/
private lemma paid (D : Exact G U) (A : Data G U) {x : Fin n} (hx : x ∈ U)
    {z : Fin n} (hz : z ∈ N G x \ links G U x) (small : (N G z).card < 12) :
    (N G z).card = 11 ∧ (group G U x z).card = 2 := by
  let T := N G x \ links G U x
  let P := group G U x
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
      have h := charge G (h := 13) A.cover y z ∅ {a} (empty_subset _) (by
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
    have hb := charge G (h := 13) A.cover x y (N G x \ P y) ((N G y).erase x)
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
    · unfold P group
      simp only [eq,card_filter]
      rw [sum_comm]
    · rw [← card_filter]
      apply congrArg Finset.card
      ext u
      simp only [mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨links_core G U x h.1,h⟩⟩
  have sat := saturated G D A hx
  have h : 2 * (12 - (N G z).card) ≤ (P z).card := by
    by_contra! lt
    have strict := sum_lt_sum (s := T) (fun y hy => (bound y hy).1) ⟨z,hz,lt⟩
    rw [← mul_sum] at strict
    change (∑ y ∈ T, (P y).card) < 2 * outerDef G U x at strict
    omega
  have cap := (bound z hz).2
  change (N G z).card = 11 ∧ (P z).card = 2
  omega

private lemma group_exception {x z : Fin n} : group G U x z ⊆ exceptional G z := by
  intro u hu
  obtain ⟨_,⟨_,hl⟩,hg,ux,xz⟩ := mem_filter.mp hu
  obtain ⟨w,hw,xw⟩ := (mem_filter.mp hl).2
  have uw := (mem_filter.mp hw).2
  have hs : z ∈ singles G u := (mem_filter.mp hg).1
  obtain ⟨_,zu,nu,ce⟩ := mem_filter.mp hs
  have eq : c G z u = c G u z := by
    unfold c
    congr 1
    ext a
    simp [N,and_comm]
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Ne.symm zu,fun h => nu h.symm,eq.trans ce⟩,
    x,(memN G).mpr xz.symm,ux.symm,w,xw,uw⟩

/-- An exterior point with two neighbours in the support has full degree.
Otherwise each of two terminal edges would require both exceptional
paths, contradicting uniqueness of their middle vertices. -/
theorem near (D : Exact G U) (A : Data G U) (z : Fin n) (zo : z ∉ U)
    (many : 2 ≤ ((N G z) ∩ U).card) : (N G z).card = 12 := by
  by_contra notFull
  have small := lt_of_le_of_ne (D.deg z) notFull
  obtain ⟨x,y,hx,hy,xy⟩ := one_lt_card_iff.mp many
  obtain ⟨xn,xu⟩ := mem_inter.mp hx
  obtain ⟨yn,yu⟩ := mem_inter.mp hy
  have xz := ((memN G).mp xn).symm
  have yz := ((memN G).mp yn).symm
  obtain ⟨dz,px⟩ := paid G D A xu (z := z)
    (mem_sdiff.mpr ⟨(memN G).mpr xz,fun h => zo (links_core G U x h)⟩) small
  have py := (paid G D A yu (z := z)
    (mem_sdiff.mpr ⟨(memN G).mpr yz,fun h => zo (links_core G U y h)⟩) small).2
  have cap := exceptional_general G (d := 11) D.bad z dz
  have eq : group G U x z = exceptional G z := eq_of_subset_of_card_le
    (group_exception G) (cap.trans px.ge)
  obtain ⟨u,uy⟩ := card_pos.mp (show 0 < (group G U y z).card by omega)
  have ux : u ∈ group G U x z := eq.symm ▸ group_exception G uy
  obtain ⟨_,_,hg,uy',_⟩ := mem_filter.mp uy
  obtain ⟨_,_,_,ux',_⟩ := mem_filter.mp ux
  exact xy (tSing_eq G (mem_filter.mp hg).1 uy' yz ux' xz)

end E151Next.Swap63
#print axioms E151Next.Swap63.near
