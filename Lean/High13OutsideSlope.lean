import High13ActiveBound

namespace E151Next.NearFlow
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.Outside.Counting E151Next.Outside.Global
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z : Fin n}

private lemma inner_plus (K : CoreData G U) (x : Fin n) (hx : x ∈ U) :
    8 + bareCore G U x ≤ (N G x ∩ U).card := by
  have dis : Disjoint (links G U x) ((N G x ∩ U).filter (Bare G x)) := by
    apply Finset.disjoint_left.mpr
    intro v vl vb
    obtain ⟨w,hw,vw⟩ := (mem_filter.mp vl).2
    exact (mem_filter.mp vb).2.2 w (mem_filter.mp hw).2 vw
  have sub : links G U x ⊆ N G x ∩ U :=
    fun _ h => mem_inter.mpr ⟨links_sub G U x h,links_core G U x h⟩
  have h := card_le_card (union_subset sub (filter_subset (Bare G x) _))
  rw [card_union_of_disjoint dis] at h
  exact (Nat.add_le_add_right (K.eight x hx) _).trans h

/-- Incidences to the eliminated labels remain available for the walk
count. In addition to eight per label there is an extra incidence for
every bare internal edge at a label. -/
theorem active_pressure (K : CoreData G U) {allowance : ℕ}
    (cost : 2*(sites G U z).card ≤
      (∑ w ∈ columns G U z, (N G w ∩ sites G U z).card) + allowance) :
    8*(bareLabels G U z).card + (active G U z).card ≤
      spill G U z + (∑ x ∈ bareLabels G U z, bareCore G U x) + allowance := by
  let A := U \ N G z
  let C := bareLabels G U z
  let D := omitted G U z
  let S := columns G U z
  let B := ∑ x ∈ C, bareCore G U x
  have cn : C ⊆ N G z := (filter_subset _ _).trans inter_subset_left
  have ct : C ⊆ N G z ∩ U := filter_subset _ _
  have low (x : Fin n) (hx : x ∈ C) : 8 + bareCore G U x ≤ (A.filter (G.Adj x)).card := by
    refine (inner_plus G K x (mem_inter.mp (ct hx)).2).trans (card_le_card ?_)
    intro u hu
    obtain ⟨xu,uU⟩ := mem_inter.mp hu
    have ux := (memN G).mp xu
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨uU,fun h =>
      (mem_filter.mp hx).2.2 u ((memN G).mp h) ux⟩,ux⟩
  have lows := sum_le_sum (s := C) low
  rw [sum_add_distrib,sum_const,smul_eq_mul] at lows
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
  change 8*C.card + (active G U z).card ≤ spill G U z + B + allowance
  change 2*(sites G U z).card ≤ (∑ w ∈ S, (N G w ∩ sites G U z).card) + allowance at cost
  change (∑ w ∈ S, (A.filter (G.Adj w)).card) +
    (∑ x ∈ C, (A.filter (G.Adj x)).card) = _ at split
  change C.card * 8 + B ≤ _ at lows
  omega


lemma rough_discount (D : Data G U) (hz : z ∉ U) :
    2*(∑ x ∈ bareLabels G U z, bareCore G U x) ≤
      3*(bareLabels G U z).card + ∑ x ∈ N G z ∩ U, mass G U x := by
  have row (x : Fin n) (hx : x ∈ bareLabels G U z) :
      2*bareCore G U x ≤ 3 + mass G U x := by
    obtain ⟨xz,xu⟩ := mem_inter.mp (mem_filter.mp hx).1
    have e : z ∈ N G x := (memN G).mpr ((memN G).mp xz).symm
    have le := card_le_card (insert_subset e (show N G x ∩ U ⊆ N G x from inter_subset_left))
    rw [card_insert_of_notMem (fun h => hz (mem_inter.mp h).2)] at le
    have inc := inner_plus G D.core x xu
    have deg := D.degree x
    unfold mass
    split <;> omega
  have hh := sum_le_sum (s := bareLabels G U z) row
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm _ 3] at hh
  exact hh.trans (Nat.add_le_add_left (sum_le_sum_of_subset (filter_subset _ _)) _)

/-- Full degree exterior vertices permit the stronger three-incidence
estimate. Interior degree one in the bare graph of labels is free. -/
theorem active_full61 (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 12) :
    4*(active G U z).card + 12*(N G z ∩ U).card ≤
      12 + 4*spill G U z + 12*cross G U z + 2*(∑ x ∈ N G z ∩ U, mass G U x) := by
  have rev := Outside.full_bound G (d := 12) D.fail (U := sites G U z)
    (fun h => hz (site_core G h)) hd (S := columns G U z) sdiff_subset (discardable G U z)
  have eq : sites G U z \ N G z = sites G U z := by
    ext x
    exact mem_sdiff.trans ⟨fun h => h.1,fun h => ⟨h,site_out G h⟩⟩
  rw [eq] at rev
  have h := active_pressure G D.core rev
  have lc : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card :=
    labels_card G U z
  have sc := columns_card G U z
  have disc := rough_discount G D hz
  rw [full_empty G D hz hd]
  omega

private lemma pool_free (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 11)
    (one : (active G U z).Nonempty) : (freeSet G z).card ≤ 2 := by
  obtain ⟨u,hu⟩ := one
  obtain ⟨m,h,ht,_,e⟩ := active_in G hu
  have fr := Labels.slot_free_local G hz (active_sub G)
    (fun _ h => active_clean G h) ht
    (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,(mem_sdiff.mp m).2⟩,e⟩)
  have sp := free_sperner G (d := 11) D.fail hd fr
  have hc : c G z u = 1 := by unfold c; rw [e,card_singleton]
  rw [hc] at sp
  simpa using sp

private lemma row_free (D : Data G U) (hd : (N G z).card = 11) :
    (freeSet G z).card ≤ 13 := by
  rcases (freeSet G z).eq_empty_or_nonempty with e|⟨x,hx⟩
  · simp [e]
  have inc : freeSet G z ⊆ insert x (N G x) := by
    intro y hy
    by_cases eq : y = x
    · exact mem_insert.mpr (.inl eq)
    exact mem_insert_of_mem ((memN G).mpr (free_adj G (d := 11) D.fail hd hx hy (Ne.symm eq)))
  have le := (card_le_card inc).trans (card_insert_le _ _)
  have := D.degree x
  omega

private lemma row_small (D : Data G U) (hd : (N G z).card = 11)
    (small : spill G U z ≤ 1) :
    (sites G U z ∩ freeSet G z).card ≤ 4 := by
  rcases (sites G U z ∩ freeSet G z).eq_empty_or_nonempty with e|⟨x,hx⟩
  · simp [e]
  obtain ⟨xs,xf⟩ := mem_inter.mp hx
  have le : c G x z - 2 ≤ spill G U z := single_le_sum (f := fun u => c G u z - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mp xs).1
  rw [cc G x z] at le
  have hc : c G z x ≤ 3 := by omega
  have sp := free_sperner G (d := 11) D.fail hd xf
  refine (card_le_card inter_subset_right).trans (sp.trans ?_)
  interval_cases c G z x <;> decide

/-- At degree eleven the only critical case has two bare labels
and two active rows. -/
theorem active_many61 (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 11)
    (many : 3 ≤ (bareLabels G U z).card) :
    4*(active G U z).card + 12*(N G z ∩ U).card ≤
      12 + 8*(N G z ∩ U).card + 4*spill G U z + 12*cross G U z +
      2*(∑ x ∈ N G z ∩ U, mass G U x) := by
  have rev := Outside.live_bound G (d := 12) D.fail (U := sites G U z)
    (fun h => hz (site_core G h)) (S := columns G U z) sdiff_subset (discardable G U z)
  have eq : sites G U z \ N G z = sites G U z := by
    ext x
    exact mem_sdiff.trans ⟨fun h => h.1,fun h => ⟨h,site_out G h⟩⟩
  rw [eq,hd] at rev
  have sc := columns_card G U z
  have cost := card_sdiff_add_card_inter (sites G U z) (freeSet G z)
  have h := active_pressure G (z := z) D.core
    (allowance := 2*(columns G U z).card + 2*(sites G U z ∩ freeSet G z).card) (by omega)
  have lc : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card :=
    labels_card G U z
  have disc := rough_discount G D hz
  have fr : (sites G U z ∩ freeSet G z).card ≤ (freeSet G z).card :=
    card_le_card inter_subset_right
  rcases (active G U z).eq_empty_or_nonempty with e|one
  · rw [e,card_empty]
    by_cases small : spill G U z ≤ 1
    · have le := row_small G D hd small
      omega
    have sz := row_free G D hd
    omega
  have pool := pool_free G D hz hd one
  have cap := active_one G D hz hd
  have add : 3*(∑ x ∈ bareLabels G U z, bareCore G U x) ≤
      3*(bareLabels G U z).card + 2*(∑ x ∈ N G z ∩ U, mass G U x) := by
    have row (x : Fin n) (hx : x ∈ bareLabels G U z) :
        3*bareCore G U x ≤ 3 + 2*mass G U x := by
      obtain ⟨xz,xu⟩ := mem_inter.mp (mem_filter.mp hx).1
      have e : z ∈ N G x := (memN G).mpr ((memN G).mp xz).symm
      have le := card_le_card (insert_subset e (show N G x ∩ U ⊆ N G x from inter_subset_left))
      rw [card_insert_of_notMem (fun h => hz (mem_inter.mp h).2)] at le
      have inc := inner_plus G D.core x xu
      have deg := D.degree x
      unfold mass
      split <;> omega
    have hh := sum_le_sum (s := bareLabels G U z) row
    rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm _ 3,← mul_sum] at hh
    exact hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2
      (sum_le_sum_of_subset (filter_subset _ _))) _)
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.active_full61
#print axioms E151Next.NearFlow.active_many61
