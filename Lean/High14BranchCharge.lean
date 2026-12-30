import High14BranchInsert
import High14BranchPair
import High13Hot22

namespace E151Next.Frontier14.Slope
open E151Next.NearFlow (bareCore spill cross)
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.Outside.Counting E151Next.Outside.Global
open E151Next.Outside.Joint
open scoped Classical

variable {n d : ℕ} (G : SimpleGraph (Fin n)) {U S : Finset (Fin n)} {z : Fin n}

open E151Next.Outside.JointColumns
open E151Next.Outside.Flexible14 (prize)
open E151Next.NearFlow.Press22 (spokes spokes_ind spokes_link)

private lemma link_plus (U : Finset (Fin n)) (x : Fin n) :
    (links G U x).card + bareCore G U x ≤ (N G x ∩ U).card := by
  have dis : Disjoint (links G U x) ((N G x ∩ U).filter (Bare G x)) := by
    apply Finset.disjoint_left.mpr
    intro v vl vb
    obtain ⟨w,hw,vw⟩ := (mem_filter.mp vl).2
    exact (mem_filter.mp vb).2.2 w (mem_filter.mp hw).2 vw
  have sub : links G U x ⊆ N G x ∩ U :=
    fun _ h => mem_inter.mpr ⟨links_sub G U x h,links_core G U x h⟩
  have h := card_le_card (union_subset sub (filter_subset (Bare G x) _))
  rw [card_union_of_disjoint dis] at h
  exact h

/-- Incidences to the eliminated labels remain available for the walk
count. In addition to eight per label there is an extra incidence for
every bare internal edge at a label. -/
theorem hub_pressure (K : CoreData G U) {h : Fin n} (hub : h ∈ bareLabels G U z) {allowance : ℕ}
    (cost : 2*(sites G U z).card ≤
      (∑ w ∈ columns G U z, (N G w ∩ sites G U z).card) + allowance) :
    8*(bareLabels G U z).card + ((links G U h).card - 8) + (active G U z).card ≤
      spill G U z + (∑ x ∈ bareLabels G U z, bareCore G U x) + allowance := by
  let A := U \ N G z
  let C := bareLabels G U z
  let D := omitted G U z
  let S := columns G U z
  let B := ∑ x ∈ C, bareCore G U x
  have cn : C ⊆ N G z := (filter_subset _ _).trans inter_subset_left
  have ct : C ⊆ N G z ∩ U := filter_subset _ _
  have low (x : Fin n) (hx : x ∈ C) : (links G U x).card + bareCore G U x ≤ (A.filter (G.Adj x)).card := by
    refine (link_plus G U x).trans (card_le_card ?_)
    intro u hu
    obtain ⟨xu,uU⟩ := mem_inter.mp hu
    have ux := (memN G).mp xu
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨uU,fun h =>
      (mem_filter.mp hx).2.2 u ((memN G).mp h) ux⟩,ux⟩
  have lows := sum_le_sum (s := C) low
  rw [sum_add_distrib] at lows
  have budget : 8*C.card + ((links G U h).card - 8) ≤ ∑ x ∈ C, (links G U x).card := by
    have h8 := K.eight h (mem_inter.mp (ct hub)).2
    have many : 0 < C.card := card_pos.mpr ⟨h,hub⟩
    have r := sum_le_sum (s := C.erase h) (f := fun _ => (8 : ℕ))
      (g := fun x => (links G U x).card)
      (fun x hx => K.eight x (mem_inter.mp (ct (mem_of_mem_erase hx))).2)
    rw [sum_const,smul_eq_mul,card_erase_of_mem (show h ∈ C from hub)] at r
    rw [← sum_erase_add _ _ (show h ∈ C from hub)]
    omega
  have sizeD : D.card ≤ B := card_biUnion_le
  have inc : (A ∩ D).card ≤ D.card := card_le_card inter_subset_right
  have size : (sites G U z).card + (A ∩ D).card = A.card :=
    card_sdiff_add_card_inter A D
  have paths := csum G z A
  have split := sum_sdiff cn (f := fun w => (A.filter (G.Adj w)).card)
  have upper : (∑ w ∈ S, (N G w ∩ sites G U z).card) ≤
      ∑ w ∈ S, (A.filter (G.Adj w)).card := by
    apply sum_le_sum
    intro w _
    apply card_le_card
    intro u hu
    obtain ⟨wu,us⟩ := mem_inter.mp hu
    exact mem_filter.mpr ⟨(mem_sdiff.mp us).1,(memN G).mp wu⟩
  have rows : (∑ u ∈ A, c G z u) + (active G U z).card ≤ spill G U z + 2*A.card := by
    have h := sum_le_sum (s := A)
      (f := fun u => c G z u + if u ∈ active G U z then 1 else 0)
      (g := fun u => (c G u z - 2) + 2) (by
        intro u _
        split
        · next ua =>
            obtain ⟨_,x,_,_,e⟩ := active_in G ua
            have one : c G z u = 1 := by unfold c; rw [e,card_singleton]
            omega
        · rw [cc G z u]; omega)
    have eq : A.filter (fun u => u ∈ active G U z) = active G U z :=
      Finset.Subset.antisymm (fun _ h => (mem_filter.mp h).2)
        (fun _ h => mem_filter.mpr ⟨(active_in G h).1,h⟩)
    rw [sum_add_distrib,← card_filter,eq,sum_add_distrib,sum_const,smul_eq_mul,
      Nat.mul_comm _ 2] at h
    exact h
  change 8*C.card + ((links G U h).card - 8) + (active G U z).card ≤ spill G U z + B + allowance
  change 2*(sites G U z).card ≤ (∑ w ∈ S, (N G w ∩ sites G U z).card) + allowance at cost
  change (∑ w ∈ S, (A.filter (G.Adj w)).card) +
    (∑ x ∈ C, (A.filter (G.Adj x)).card) = _ at split
  change (∑ x ∈ C, (links G U x).card) + B ≤ _ at lows
  omega


theorem boosted74 (D : Frontier14.Data G U) (W : NearFlow.Witness22 G U)
    (hz : z ∉ U) (hd : (N G z).card = 12) (ht : (N G z ∩ U).card = 3)
    (p : cross G U z = 0) {a : Fin n} (aa : a ∈ active G U z) :
    7 + (received G U z).card ≤ spill G U z +
      (∑ x ∈ bareLabels G U z, bareCore G U x) + bareCore G U a := by
  obtain ⟨am,h,hh,hl,eq⟩ := active_in G aa
  have ah := (memN G).mp (links_sub G U a hl)
  have hub : h ∈ bareLabels G U z := by
    refine mem_filter.mpr ⟨hh,?_⟩
    by_contra no
    have pos : 0 < cross G U z := card_pos.mpr ⟨h,mem_filter.mpr ⟨hh,no⟩⟩
    omega
  have fr := Labels.slot_free_local G hz (active_sub G)
    (fun _ t => active_clean G t) hh
    (mem_filter.mpr ⟨mem_sdiff.mpr ⟨aa,(mem_sdiff.mp am).2⟩,eq⟩)
  have rev := Insert.live_plus G D.fail (U := sites G U z)
    (fun t => hz (site_core G t)) (S := columns G U z) sdiff_subset
    (discardable G U z) hd fr (mem_sdiff.mp am).2 (active_clean G aa h hh) (by
      intro v hv av
      have t : v ∈ (N G z).filter (G.Adj a) := mem_filter.mpr ⟨hv,av⟩
      rwa [eq,mem_singleton] at t)
  have eqSites : sites G U z \ N G z = sites G U z := by
    ext x
    exact mem_sdiff.trans ⟨fun t => t.1,fun t => ⟨t,site_out G t⟩⟩
  rw [eqSites] at rev
  let X := ((sites G U z \ freeSet G z).filter (prize G a h))
  have inc : X ⊆ spokes G U a h ∪ ((N G a ∩ U).filter (Bare G a)) := by
    intro x hx
    obtain ⟨m,pr⟩ := mem_filter.mp hx
    have xu := site_core G (mem_sdiff.mp m).1
    rcases pr with bare|win
    · exact mem_union_right _ (mem_filter.mpr
        ⟨mem_inter.mpr ⟨(memN G).mpr bare.1,xu⟩,bare⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨xu,win⟩)
  have bound : X.card ≤ (spokes G U a h).card + bareCore G U a :=
    (card_le_card inc).trans (card_union_le _ _)
  obtain ⟨E,le,no,mini,inside⟩ := W.minimal
  have cap := Spokes.leave_four E G le no mini inside (mem_inter.mp hh).2
    (spokes_link G (mem_sdiff.mp am).1 ah) (spokes_ind G U a h)
  have cost := card_sdiff_add_card_inter (sites G U z) (freeSet G z)
  have pay := hub_pressure G D.core hub
    (allowance := (columns G U z).card + X.card + 2*(sites G U z ∩ freeSet G z).card)
    (by unfold X; omega)
  have lc : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card := labels_card G U z
  have sc := columns_card G U z
  have sz : (sites G U z ∩ freeSet G z).card ≤ 2 :=
    (card_le_card inter_subset_right).trans (small_live74 G D hz hd ⟨a,aa⟩)
  have sub := card_le_card (received_sub G U z)
  omega

theorem triple74 (D : Frontier14.Data G U) (W : NearFlow.Witness22 G U) (hz : z ∉ U)
    (hd : (N G z).card = 12) (ht : (N G z ∩ U).card = 3)
    (hs : 0 < (received G U z).card) :
    12*(received G U z).card + 6 ≤ extra74 G U z := by
  have inc := received_sub G U z
  have cap := active_one G D hd
  have le := card_le_card inc
  by_contra! bad
  unfold extra74 at bad
  have p : cross G U z = 0 := by omega
  have lc : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card := labels_card G U z
  have tax := rate_labels74 G U z
  by_cases cheap : ∃ a ∈ received G U z, bareCore G U a ≤ 3
  · obtain ⟨a,ar,small⟩ := cheap
    have press := boosted74 G D W hz hd ht p (inc ar)
    omega
  push Not at cheap
  have fees := sum_le_sum (s := received G U z) (f := fun _ => (12 : ℕ))
    (g := fee74 G U z) (by
      intro x hx
      have := cheap x hx
      unfold fee74 rate74
      split_ifs <;> omega)
  rw [sum_const,smul_eq_mul] at fees
  have slack := slack74 G D hz hd
  have sz : (sites G U z ∩ freeSet G z).card ≤ 2 :=
    (card_le_card inter_subset_right).trans (small_live74 G D hz hd (card_pos.mp (hs.trans_le le)))
  omega

end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.triple74
