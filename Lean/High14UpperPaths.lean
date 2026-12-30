import High14UpperDefs

namespace E151Next.Frontier14
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

/-- Retain only unique paths whose final edge is bare.
Both the initial and the final vertex may belong to the core. -/
noncomputable def received (U : Finset (Fin n)) (z : Fin n) :=
  (active14 G U z).filter fun u => ∃ h ∈ N G z ∩ U, G.Adj u h ∧ Bare G z h

noncomputable def starts (U : Finset (Fin n)) (u : Fin n) :=
  univ.filter fun z => u ∈ active14 G U z

noncomputable def sends (U : Finset (Fin n)) (u : Fin n) :=
  univ.filter fun z => u ∈ received G U z

noncomputable def fees (U : Finset (Fin n)) (z : Fin n) :=
  ∑ u ∈ active14 G U z, NearFlow.bareCore G U u

noncomputable def own (U : Finset (Fin n)) (u : Fin n) :=
  (starts G U u).card * NearFlow.bareCore G U u

private lemma flip (x y : Fin n) :
    (N G x).filter (G.Adj y) = (N G y).filter (G.Adj x) := by
  ext w
  simp only [mem_filter,memN,and_comm]

private noncomputable def via (x h : Fin n) :=
  univ.filter fun z => ¬ G.Adj x z ∧ (N G x).filter (G.Adj z) = {h}

private lemma via_le (D : Data G U) (u : Fin n) {h : Fin n} (hx : h ∈ N G u) :
    (via G u h).card ≤ 14 - (N G u).card := by
  have a := charge G (h := 14) D.cover u h {h} (via G u h)
    (singleton_subset_iff.mpr hx) (by
      intro y hy
      obtain ⟨_,ny,eq⟩ := mem_filter.mp hy
      have hx' : h ∈ (N G u).filter (G.Adj y) := by rw [eq,mem_singleton]
      refine ⟨ny,(mem_filter.mp hx').2.symm,?_⟩
      intro z hz _ hzy
      rw [← eq]
      exact mem_filter.mpr ⟨(memN G).mpr hz,hzy.symm⟩)
  rw [card_singleton] at a
  omega

lemma starts_le (D : Data G U) (u : Fin n) :
    (starts G U u).card ≤ (links G U u).card * (14 - (N G u).card) := by
  have sub : starts G U u ⊆ (links G U u).biUnion (via G u) := by
    intro z hz
    obtain ⟨hu,_,h,hl,eq⟩ := mem_filter.mp (mem_filter.mp hz).2
    refine mem_biUnion.mpr ⟨h,hl,mem_filter.mpr ⟨mem_univ _,?_,(flip G u z).trans eq⟩⟩
    exact fun uz => (mem_sdiff.mp hu).2 ((memN G).mpr uz.symm)
  refine ((card_le_card sub).trans card_biUnion_le).trans ?_
  calc
    _ ≤ ∑ _h ∈ links G U u, (14 - (N G u).card) :=
      sum_le_sum fun _ h => via_le G D u (links_sub G U u h)
    _ = _ := by rw [sum_const,smul_eq_mul]

lemma starts_empty (u : Fin n) (hd : (N G u).card < 12) :
    (starts G U u).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  exact (not_le.mpr hd) (mem_filter.mp (mem_filter.mp hz).2).2.1

lemma received_le (D : Data G U) (z : Fin n) :
    (received G U z).card ≤ NearFlow.bareCore G U z * (14 - (N G z).card) := by
  let B := (N G z ∩ U).filter (Bare G z)
  have sub : received G U z ⊆ B.biUnion (via G z) := by
    intro u hu
    obtain ⟨ha,h,hh,uh,b⟩ := mem_filter.mp hu
    obtain ⟨hn,_,k,_,eq⟩ := mem_filter.mp ha
    have he : h ∈ (N G z).filter (G.Adj u) := mem_filter.mpr ⟨(mem_inter.mp hh).1,uh⟩
    rw [eq,mem_singleton] at he
    refine mem_biUnion.mpr ⟨h,mem_filter.mpr ⟨hh,b⟩,mem_filter.mpr ⟨mem_univ _,?_,by rwa [he]⟩⟩
    exact fun hzu => (mem_sdiff.mp hn).2 ((memN G).mpr hzu)
  refine ((card_le_card sub).trans card_biUnion_le).trans ?_
  calc
    _ ≤ ∑ _h ∈ B, (14 - (N G z).card) :=
      sum_le_sum fun _ h => via_le G D z (mem_inter.mp (mem_filter.mp h).1).1
    _ = _ := by rw [sum_const,smul_eq_mul]; rfl

lemma received_sub (U : Finset (Fin n)) (z : Fin n) :
    received G U z ⊆ active14 G U z := filter_subset _ _

lemma fees_eq (U : Finset (Fin n)) : (∑ z, fees G U z) = ∑ u ∈ U, own G U u := by
  have eq (z : Fin n) : fees G U z =
      ∑ u ∈ U, if u ∈ active14 G U z then NearFlow.bareCore G U u else 0 := by
    have le : U.filter (fun u => u ∈ active14 G U z) = active14 G U z := by
      ext u
      exact mem_filter.trans ⟨fun p => p.2,fun h => ⟨(mem_sdiff.mp (mem_filter.mp h).1).1,h⟩⟩
    rw [← sum_filter,le]
    rfl
  rw [sum_congr rfl (fun z _ => eq z),sum_comm]
  simp only [← sum_filter,sum_const,smul_eq_mul,own,starts]

lemma sends_eq (U : Finset (Fin n)) :
    (∑ z, (received G U z).card) = ∑ u ∈ U, (sends G U u).card := by
  have eq (z : Fin n) : U.filter (fun u => u ∈ received G U z) = received G U z := by
    ext u
    refine mem_filter.trans ⟨fun p => p.2,fun h => ⟨?_,h⟩⟩
    exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  unfold sends
  simp only [card_filter]
  rw [sum_comm]
  simp only [← card_filter,eq]

private lemma tSing_eq {u x y z : Fin n} (hs : y ∈ singles G u)
    (hu : G.Adj u x) (hxy : G.Adj x y) (hz : G.Adj u z) (hzy : G.Adj z y) : z = x := by
  have hc : ((N G u).filter (G.Adj y)).card = 1 := (mem_filter.mp hs).2.2.2
  obtain ⟨w,hw⟩ := card_eq_one.mp hc
  have h1 : x ∈ (N G u).filter (G.Adj y) := mem_filter.mpr ⟨(memN G).mpr hu,hxy.symm⟩
  have h2 : z ∈ (N G u).filter (G.Adj y) := mem_filter.mpr ⟨(memN G).mpr hz,hzy.symm⟩
  rw [hw,mem_singleton] at h1 h2
  exact h2.trans h1.symm

private lemma tSing_cap {d : ℕ} (D : Data G U) {u x : Fin n}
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


lemma full_no_exception14 (D : Data G U) {u : Fin n} (hd : (N G u).card = 13) :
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

lemma singles_bound (D : Data G U) {u : Fin n} (hu : u ∈ U) (high : 12 ≤ (N G u).card) :
    (singles G u).card ≤ (exceptional G u).card +
      ((N G u).card - (links G U u).card) * (14 - (N G u).card) + (sends G U u).card := by
  let L := N G u \ links G U u
  let W := L.biUnion fun h => (singles G u).filter (G.Adj h)
  have sub : singles G u ⊆ (exceptional G u ∪ W) ∪ sends G U u := by
    intro z hz
    have hc : ((N G u).filter (G.Adj z)).card = 1 := (mem_filter.mp hz).2.2.2
    obtain ⟨h,eq⟩ := card_eq_one.mp hc
    have hm : h ∈ (N G u).filter (G.Adj z) := by rw [eq,mem_singleton]
    obtain ⟨hn,zh⟩ := mem_filter.mp hm
    by_cases li : h ∈ links G U u
    · by_cases br : Bare G z h
      · refine mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨?_,h,?_,(memN G).mp hn,br⟩⟩))
        · refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,?_⟩,high,h,li,(flip G z u).trans eq⟩
          exact fun n => (mem_filter.mp hz).2.2.1 ((memN G).mp n).symm
        · exact mem_inter.mpr ⟨(memN G).mpr zh,links_core G U u li⟩
      refine mem_union.mpr (.inl (mem_union.mpr (.inl (mem_filter.mpr ⟨hz,h,hn,zh.symm,?_⟩))))
      by_contra miss
      exact br ⟨zh,fun w zw hw => miss ⟨w,hw,zw⟩⟩
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_biUnion.mpr
        ⟨h,mem_sdiff.mpr ⟨hn,li⟩,mem_filter.mpr ⟨hz,zh.symm⟩⟩))))
  have cap : W.card ≤ ((N G u).card - (links G U u).card) * (14 - (N G u).card) := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _h ∈ L, (14 - (N G u).card) :=
        sum_le_sum fun _ h => tSing_cap G D rfl (mem_sdiff.mp h).1
      _ = _ := by rw [sum_const,smul_eq_mul]; unfold L; rw [card_sdiff_of_subset (links_sub G U u)]
  have a := (card_le_card sub).trans (card_union_le _ _)
  have b := card_union_le (exceptional G u) W
  omega

end E151Next.Frontier14
#print axioms E151Next.Frontier14.singles_bound
