import High13OutsideNext

namespace E151Next.Outside.Global
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside.Counting E151Next.Outside.Joint
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z : Fin n}

/-- The core labels whose edges to the exterior centre are bare. -/
noncomputable def bareLabels (U : Finset (Fin n)) (z : Fin n) :=
  (N G z ∩ U).filter (Bare G z)

/-- The columns that remain available after suppressing the bare labels. -/
noncomputable def columns (U : Finset (Fin n)) (z : Fin n) :=
  N G z \ bareLabels G U z

/-- Sites lost because one of the suppressed labels has a bare core edge. -/
noncomputable def omitted (U : Finset (Fin n)) (z : Fin n) :=
  (bareLabels G U z).biUnion fun x => (N G x ∩ U).filter (Bare G x)

noncomputable def sites (U : Finset (Fin n)) (z : Fin n) :=
  (U \ N G z) \ omitted G U z

lemma site_core {u : Fin n} (h : u ∈ sites G U z) : u ∈ U :=
  (mem_sdiff.mp (mem_sdiff.mp h).1).1

lemma site_out {u : Fin n} (h : u ∈ sites G U z) : u ∉ N G z :=
  (mem_sdiff.mp (mem_sdiff.mp h).1).2

lemma labels_card (U : Finset (Fin n)) (z : Fin n) :
    (bareLabels G U z).card + Next.mixed G U z = (N G z ∩ U).card :=
  card_filter_add_card_filter_not (Bare G z)

lemma columns_card (U : Finset (Fin n)) (z : Fin n) :
    (columns G U z).card + (bareLabels G U z).card = (N G z).card := by
  have sub : bareLabels G U z ⊆ N G z :=
    (filter_subset _ _).trans inter_subset_left
  unfold columns
  rw [card_sdiff_of_subset sub]
  exact Nat.sub_add_cancel (card_le_card sub)

lemma discardable (U : Finset (Fin n)) (z : Fin n) :
    ∀ w ∈ N G z, w ∉ columns G U z → Discardable G (sites G U z) z w := by
  intro w hw miss
  have wb : w ∈ bareLabels G U z :=
    not_not.mp (fun e => miss (mem_sdiff.mpr ⟨hw,e⟩))
  refine ⟨(mem_filter.mp wb).2,?_⟩
  intro u hu bare
  exact (mem_sdiff.mp hu).2 (mem_biUnion.mpr ⟨w,wb,mem_filter.mpr
    ⟨mem_inter.mpr ⟨(memN G).mpr bare.1.symm,site_core G hu⟩,bare_reverse G bare⟩⟩)

private lemma inner_plus (K : CoreData G U) (x : Fin n) (hx : x ∈ U) :
    8 + beta G U x ≤ (N G x ∩ U).card := by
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
theorem pressure (K : CoreData G U) {allowance : ℕ}
    (cost : 2*(sites G U z).card ≤
      (∑ w ∈ columns G U z, (N G w ∩ sites G U z).card) + allowance) :
    8*(bareLabels G U z).card ≤ over G U z + reserve G U z + allowance := by
  let A := U \ N G z
  let C := bareLabels G U z
  let D := omitted G U z
  let S := columns G U z
  let B := ∑ x ∈ C, beta G U x
  have cn : C ⊆ N G z := (filter_subset _ _).trans inter_subset_left
  have ct : C ⊆ N G z ∩ U := filter_subset _ _
  have bR : B ≤ reserve G U z := sum_le_sum_of_subset ct
  have low (x : Fin n) (hx : x ∈ C) : 8 + beta G U x ≤ (A.filter (G.Adj x)).card := by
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
  have rows : (∑ u ∈ A, c G z u) ≤ over G U z + 2*A.card := by
    have h := sum_le_sum (s := A)
      (f := fun u => c G z u) (g := fun u => (c G u z - 2) + 2)
      (fun u _ => by rw [cc G z u]; omega)
    rw [sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm _ 2] at h
    exact h
  change 8*C.card ≤ _
  change 2*(sites G U z).card ≤ (∑ w ∈ S, (N G w ∩ sites G U z).card) + allowance at cost
  change (∑ w ∈ S, (A.filter (G.Adj w)).card) +
    (∑ x ∈ C, (A.filter (G.Adj x)).card) = _ at split
  change C.card * 8 + B ≤ _ at lows
  omega

theorem full_bound (bad : ¬ G.cliqueTransversalNumber ≤ n - 13)
    (K : CoreData G U) (hz : z ∉ U) (hd : (N G z).card = 12) :
    9*(N G z ∩ U).card ≤ 12 + reserve G U z + 9*Next.mixed G U z + over G U z := by
  have rev := Outside.full_bound G (d := 12) bad (U := sites G U z)
    (fun h => hz (site_core G h)) hd (S := columns G U z) sdiff_subset (discardable G U z)
  have eq : sites G U z \ N G z = sites G U z := by
    ext x
    exact mem_sdiff.trans ⟨fun h => h.1,fun h => ⟨h,site_out G h⟩⟩
  rw [eq] at rev
  have h := pressure G K rev
  have lc := labels_card G U z
  have sc := columns_card G U z
  omega

end E151Next.Outside.Global

#print axioms E151Next.Outside.Global.pressure
#print axioms E151Next.Outside.Global.full_bound
