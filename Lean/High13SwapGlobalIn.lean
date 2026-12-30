import High13SwapGlobalDefs

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

private lemma path_unique {u x y z : Fin n} (hs : y ∈ singles G u)
    (hu : G.Adj u x) (hxy : G.Adj x y) (hz : G.Adj u z) (hzy : G.Adj z y) : z = x := by
  have hc : ((N G u).filter (G.Adj y)).card = 1 := (mem_filter.mp hs).2.2.2
  obtain ⟨w,hw⟩ := card_eq_one.mp hc
  have h1 : x ∈ (N G u).filter (G.Adj y) := mem_filter.mpr ⟨(memN G).mpr hu,hxy.symm⟩
  have h2 : z ∈ (N G u).filter (G.Adj y) := mem_filter.mpr ⟨(memN G).mpr hz,hzy.symm⟩
  rw [hw,mem_singleton] at h1 h2
  exact h2.trans h1.symm

private lemma path_outside {u x y : Fin n} (hy : y ∈ good G u)
    (ux : G.Adj u x) (xy : G.Adj x y) :
    y ∈ N G x \ links G U x := by
  refine mem_sdiff.mpr ⟨(memN G).mpr xy,?_⟩
  intro h
  obtain ⟨z,hz,hyz⟩ := (mem_filter.mp h).2
  exact (mem_filter.mp hy).2 ⟨x,(memN G).mpr ux,xy,z,(mem_filter.mp hz).2,hyz⟩


noncomputable def tag (U : Finset (Fin n)) (z x : Fin n) :=
  (active G U z).filter fun u => (N G z).filter (G.Adj u) = {x}

noncomputable def cutDef (U : Finset (Fin n)) (x : Fin n) :=
  2 * (∑ z ∈ N G x ∩ Uᶜ, (12 - (N G z).card)) -
    (∑ z ∈ N G x ∩ Uᶜ, (tag G U z x).card)

lemma cutDef_le (D : Data G U) (hn : n = 62) (x : Fin n) :
    cutDef G U x ≤ deficit G U x ∧
    cutDef G U x + (links G U x).card + inflow G U x ≤
      (N G x).card + outerDef G U x + lowLinks G U x + 4 * (N G x ∩ Uᶜ).card := by
  let T := N G x \ links G U x
  let P := fun y => U.filter fun u => (10 ≤ (N G u).card ∧ x ∈ links G U u) ∧
    y ∈ good G u ∧ G.Adj u x ∧ G.Adj x y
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
        have vx := path_unique G (mem_filter.mp hay).1 hax hxy hvw.symm hyv.symm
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
        exact hwx (path_unique G sy hxv.symm hxy hvw hyw.symm))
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
      exact ⟨fun h => ⟨path_outside G h.1 h.2.1 h.2.2,ok,h⟩,fun h => h.2.2⟩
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


  have col (y : Fin n) : (P y).card ≤ (tag G U y x).card := by
    apply card_le_card
    intro u hu
    obtain ⟨uU,⟨ut,xl⟩,good',ux,xy⟩ := mem_filter.mp hu
    have s := (mem_filter.mp good').1
    have uy := (mem_filter.mp s).2.2.1
    have uniq : (N G y).filter (G.Adj u) = {x} := by
      ext a
      constructor
      · intro h
        obtain ⟨an,ua⟩ := mem_filter.mp h
        exact mem_singleton.mpr (path_unique G s ux xy ua ((memN G).mp an).symm)
      intro h
      obtain rfl := mem_singleton.mp h
      exact mem_filter.mpr ⟨(memN G).mpr xy.symm,ux⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨uU,fun h => uy ((memN G).mp h).symm⟩,ut,x,xl,uniq⟩,uniq⟩
  have incl : N G x ∩ Uᶜ ⊆ T := by
    intro y hy
    obtain ⟨yn,yo⟩ := mem_inter.mp hy
    exact mem_sdiff.mpr ⟨yn,fun h => mem_compl.mp yo (links_core G U x h)⟩
  have part := sum_sdiff (f := fun y => (P y).card) incl
  have full := sum_sdiff (f := fun y => 12 - (N G y).card) incl
  have inner : (∑ y ∈ T \ (N G x ∩ Uᶜ), (P y).card) ≤
      2 * (∑ y ∈ T \ (N G x ∩ Uᶜ), (12 - (N G y).card)) := by
    rw [mul_sum]
    exact sum_le_sum fun _ hy => (bound _ (mem_sdiff.mp hy).1).1
  have outer := sum_le_sum (s := N G x ∩ Uᶜ) (fun y _ => col y)
  have inner2 := sum_le_sum (s := T \ (N G x ∩ Uᶜ)) fun _ hy => (bound _ (mem_sdiff.mp hy).1).2
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset incl] at inner2
  have limit : (∑ y ∈ N G x ∩ Uᶜ, (12 - (N G y).card)) ≤ (N G x ∩ Uᶜ).card * 5 := by
    trans ∑ _y ∈ N G x ∩ Uᶜ, 5
    · exact sum_le_sum (fun y _ => by have := minimum_seven G D hn y; omega)
    rw [sum_const,smul_eq_mul]
  have size := card_le_card incl
  have cap : T.card = (N G x).card - (links G U x).card :=
    card_sdiff_of_subset (links_sub G U x)
  have sizeL := card_le_card (links_sub G U x)
  have id : outerDef G U x = ∑ y ∈ T, (12 - (N G y).card) := rfl
  have inc := (incoming G D x).2
  unfold deficit cutDef
  omega

lemma tags_le (U : Finset (Fin n)) (z : Fin n) :
    (∑ x ∈ N G z ∩ U, (tag G U z x).card) ≤ (active G U z).card := by
  have dis : Set.PairwiseDisjoint (↑(N G z ∩ U) : Set (Fin n)) (tag G U z) := by
    intro h _ k _ ne
    exact Finset.disjoint_left.mpr fun _ a b =>
      ne (singleton_injective ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2))
  rw [← card_biUnion dis]
  apply card_le_card
  intro u hu
  obtain ⟨x,_,h⟩ := mem_biUnion.mp hu
  exact (mem_filter.mp h).1

theorem cut_incoming (U : Finset (Fin n)) :
    2 * (∑ z ∈ Uᶜ, (12 - (N G z).card) * (N G z ∩ U).card) ≤
      (∑ z ∈ Uᶜ, (active G U z).card) + ∑ x ∈ U, cutDef G U x := by
  have local' (x : Fin n) (_hx : x ∈ U) :
      2 * (∑ z ∈ N G x ∩ Uᶜ, (12 - (N G z).card)) ≤
      (∑ z ∈ N G x ∩ Uᶜ, (tag G U z x).card) + cutDef G U x := by
    unfold cutDef
    omega
  have h := sum_le_sum (s := U) local'
  rw [← mul_sum,sum_add_distrib,reverse_edges G U Uᶜ (fun _ z => 12 - (N G z).card),
    reverse_edges G U Uᶜ (fun x z => (tag G U z x).card)] at h
  simp only [sum_const,smul_eq_mul] at h
  have a := h.trans (add_le_add (sum_le_sum (s := Uᶜ) (fun z _ => tags_le G U z)) (le_refl _))
  simpa only [Nat.mul_comm] using a

end E151Next.NearFlow
#print axioms E151Next.NearFlow.cut_incoming
