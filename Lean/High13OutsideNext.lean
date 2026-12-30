import High13OutsideJointFinal

namespace E151Next.Outside.Next

open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside.Counting E151Next.Outside.Joint
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

noncomputable abbrev mixed (U : Finset (Fin n)) (z : Fin n) :=
  ((N G z ∩ U).filter (fun w => ¬ Bare G z w)).card

private lemma core_exact (deg : ∀ x, (N G x).card ≤ 12) (K : CoreData G U)
    {x : Fin n} (hx : x ∈ U) :
    (N G x ∩ Uᶜ).card * (N G x ∩ U).card +
      (N G x ∩ Uᶜ).card * (13 - (N G x).card) + squareCost G U x =
    9*(N G x ∩ Uᶜ).card + 3*outsideShort G U x := by
  have h := split_degree G U x
  have h2 := deg x
  have h3 := outside_four G deg K hx
  have r : (N G x ∩ Uᶜ).card ≤ 4 := by omega
  unfold squareCost outsideShort
  interval_cases (N G x ∩ Uᶜ).card <;> omega

/-- The quadratic walk bound before evaluation at any particular
support order. The complement size is left as a separate factor. -/
theorem total
    (bad : ¬ G.cliqueTransversalNumber ≤ n - 13)
    (diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w)
    (deg : ∀ u, (N G u).card ≤ 12) (K : CoreData G U) :
    17*(∑ x ∈ U, outsideShort G U x) + (∑ x ∈ U, squareCost G U x) +
      (∑ z ∈ Uᶜ, over G U z) + (∑ z ∈ Uᶜ, contacts G U z) +
      (∑ z ∈ Uᶜ, (12 - (N G z).card) * (N G z ∩ U).card) +
      (∑ z ∈ Uᶜ, Q (N G z ∩ U).card) + (Uᶜ).card*(2*U.card) ≤
    80*U.card + (Uᶜ).card*2 + (∑ z ∈ Uᶜ, singlesAt G U U z) := by
  have rows := sum_congr (s₁ := Uᶜ) rfl (fun _ hz =>
    row_identity G diam (U := U) (mem_compl.mp hz))
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at rows
  rw [weighted G Uᶜ U,weighted G Uᶜ Uᶜ] at rows
  have j := slot_bound G bad Uᶜ U Uᶜ
  have prod := sum_congr (s₁ := Uᶜ) rfl (fun z _ => outside_product G deg U z)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at prod
  have core := sum_congr (s₁ := U) rfl (fun _ hx => core_exact G deg K hx)
  simp only [sum_add_distrib,← mul_sum] at core
  rw [edge_sum G U Uᶜ] at core
  have cut := cut_eq G deg K
  unfold over contacts singlesAt Labels.slot
  omega

theorem small_shortfall
    (hn : n = 62) (bad : ¬ G.cliqueTransversalNumber ≤ n - 13)
    (diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w)
    (deg : ∀ u, (N G u).card ≤ 12) (K : CoreData G U)
    (size : U.card = 22) :
    (∑ x ∈ U, outsideShort G U x) ≤ 9 := by
  have h := total G bad diam deg K
  have cut := cut_eq G deg K
  have per (z : Fin n) (_hz : z ∈ Uᶜ) :
      singlesAt G U U z ≤
        (12 - (N G z).card) * (N G z ∩ U).card + (N G z ∩ U).card := by
    have eq : 13 - (N G z).card = 12 - (N G z).card + 1 := by have := deg z; omega
    have hi := Labels.singles_cap_raw G bad U U z
    rw [eq,Nat.add_mul,one_mul] at hi
    exact hi
  have bound := sum_le_sum per
  rw [sum_add_distrib] at bound
  have q : (Uᶜ).card = 40 := by rw [card_compl,Fintype.card_fin,size]; omega
  rw [q,size] at h
  omega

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

theorem walk_strength
    (diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w)
    (K : CoreData G U) {z : Fin n} (hz : z ∉ U) :
    10*(N G z ∩ U).card + singlesAt G U U z + reserve G U z +
      (∑ w ∈ N G z ∩ Uᶜ, (N G w ∩ U).card) ≤
    over G U z + contacts G U z + 2*U.card := by
  have low := sum_le_sum (s := N G z ∩ U) (fun x hx => inner_plus G K x (mem_inter.mp hx).2)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at low
  have rows := row_identity G diam hz
  unfold over contacts reserve singlesAt Labels.slot
  omega

/-- The non-bare labels are retained, costing at most eleven incidences
plus one potential single column each. The extra internal incidences at
bare-edge endpoints pay one of the two costs of discarding them. -/
theorem full_estimate
    (bad : ¬ G.cliqueTransversalNumber ≤ n - 13)
    (diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w)
    (deg : ∀ x, (N G x).card ≤ 12)
    (K : CoreData G U) {z : Fin n} (hz : z ∉ U) (hd : (N G z).card = 12) :
    9*(N G z ∩ U).card ≤
      over G U z + contacts G U z + reserve G U z + 12 + 12*mixed G U z := by
  let T := N G z ∩ U
  let B := T.filter fun w => ¬ Bare G z w
  let S := (N G z ∩ Uᶜ) ∪ B
  let D := T.biUnion fun x => (N G x ∩ U).filter (Bare G x)
  have dU : D ⊆ U := by
    intro a ha
    obtain ⟨x,_,ax⟩ := mem_biUnion.mp ha
    exact (mem_inter.mp (mem_filter.mp ax).1).2
  have cost : D.card ≤ reserve G U z := card_biUnion_le
  have bs : B ⊆ N G z ∩ U := filter_subset _ _
  have inc : S ⊆ N G z := union_subset inter_subset_left (bs.trans inter_subset_left)
  have rev := full_bound G (d := 12) bad (U := U \ D)
    (fun h => hz (mem_sdiff.mp h).1) hd inc (by
      intro w wn miss
      have hu : w ∈ U := by
        by_contra h
        exact miss (mem_union_left _ (mem_inter.mpr ⟨wn,mem_compl.mpr h⟩))
      have wt : w ∈ T := mem_inter.mpr ⟨wn,hu⟩
      refine ⟨not_not.mp (fun no => miss (mem_union_right _ (mem_filter.mpr ⟨wt,no⟩))),?_⟩
      intro a ha br
      obtain ⟨ha,nd⟩ := mem_sdiff.mp ha
      exact nd (mem_biUnion.mpr ⟨w,wt,mem_filter.mpr
        ⟨mem_inter.mpr ⟨(memN G).mpr br.1.symm,ha⟩,bare_reverse G br⟩⟩))
  have dis : Disjoint (N G z ∩ Uᶜ) B := by
    apply Finset.disjoint_left.mpr
    intro w hw wb
    exact mem_compl.mp (mem_inter.mp hw).2 (mem_inter.mp (bs wb)).2
  have upper : (∑ w ∈ S, (N G w ∩ (U \ D)).card) ≤
      ∑ w ∈ S, (N G w ∩ U).card := by
    apply sum_le_sum
    intro w _
    exact card_le_card (inter_subset_inter (Subset.refl _) sdiff_subset)
  have small : (∑ w ∈ B, (N G w ∩ U).card) ≤ B.card * 11 := by
    trans ∑ _w ∈ B, (11 : ℕ)
    · apply sum_le_sum
      intro w hw
      have zw := (memN G).mp (mem_inter.mp (bs hw)).1
      have pos : 0 < (N G w ∩ Uᶜ).card :=
        card_pos.mpr ⟨z,mem_inter.mpr ⟨(memN G).mpr zw.symm,mem_compl.mpr hz⟩⟩
      have := split_degree G U w
      have := deg w
      omega
    simp
  unfold S at upper rev
  rw [sum_union dis (f := fun w => (N G w ∩ U).card)] at upper
  rw [card_union_of_disjoint dis] at rev
  have part := card_sdiff_add_card_inter (U \ D) (N G z)
  rw [card_sdiff_of_subset dU] at part
  have le : ((U \ D) ∩ N G z).card ≤ (N G z ∩ U).card := by
    rw [inter_comm]
    exact card_le_card (inter_subset_inter (Subset.refl _) sdiff_subset)
  have count := split_degree G U z
  have cap := walk_strength G diam K hz
  have eq : B.card = mixed G U z := rfl
  omega

private lemma mix_quad (t : ℕ) : 5*t ≤ Q t + 14 := by
  have q := Q_eq t
  rcases le_or_gt t 7 with h|h
  · interval_cases t <;> decide
  nlinarith

theorem full_column
    (bad : ¬ G.cliqueTransversalNumber ≤ n - 13)
    (diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w)
    (deg : ∀ x, (N G x).card ≤ 12)
    (K : CoreData G U) {z : Fin n} (hz : z ∉ U) (hd : (N G z).card = 12) :
    5*(N G z ∩ U).card ≤ over G U z + contacts G U z + Q (N G z ∩ U).card +
      4*mixed G U z + reserve G U z + 6 := by
  have h := full_estimate G bad diam deg K hz hd
  have q := mix_quad (N G z ∩ U).card
  have p : (N G z ∩ U).card = 3 → Q (N G z ∩ U).card = 2 := by
    intro ht
    rw [ht]
    decide
  by_cases m0 : mixed G U z = 0
  · omega
  by_cases m1 : mixed G U z = 1
  · omega
  omega

end E151Next.Outside.Next

#print axioms E151Next.Outside.Next.small_shortfall
#print axioms E151Next.Outside.Next.full_column



namespace E151Next.Outside.Next
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside.Counting E151Next.Outside.Joint
open scoped Classical

private lemma quad (t : ℕ) : 2*t ≤ Q t + 4 ∧ (t ≠ 3 → 3*t ≤ Q t + 6) := by
  rcases le_or_gt t 6 with h|h
  · interval_cases t <;> decide
  have q := Q_eq t
  have : 4*t ≤ Q t := by nlinarith
  omega

lemma point22 {t δ s e m r b : ℕ}
    (raw : s ≤ (δ+1)*t)
    (zero : δ = 0 → s = 0)
    (one : δ = 1 → s ≤ 2)
    (two : δ = 2 → s ≤ 4)
    (three : δ = 3 → 2 ≤ t → s ≤ 3*t)
    (full : δ = 0 → 5*t ≤ e + m + Q t + 4*b + r + 6)
    (walk : 10*t+s ≤ e+m+44)
    (critical : δ = 1 → 2 ≤ t → s = 2 → b = 0 → 2 ≤ e+r) :
    5*t + 2*s ≤ e + m + Q t + 3*(δ*t) + 4*b + r + 6 := by
  obtain ⟨a,q⟩ := quad t
  rw [Nat.add_mul,one_mul] at raw
  by_cases h : δ = 0
  · have := zero h
    have := full h
    omega
  by_cases h1 : δ = 1
  · have := one h1
    rw [h1,one_mul] at raw ⊢
    by_cases ht : 2 ≤ t
    · by_cases hs : s = 2
      · by_cases b0 : b = 0
        · have := critical h1 ht hs b0
          omega
        omega
      omega
    omega
  by_cases h2 : δ = 2
  · have := two h2
    rw [h2] at raw ⊢
    omega
  by_cases h3 : δ = 3
  · have := three h3
    rw [h3] at raw ⊢
    omega
  have lo := Nat.mul_le_mul_right t (show 4 ≤ δ by omega)
  by_cases ht : t = 3
  · have q3 : Q t = 2 := by rw [ht]; decide
    omega
  have := q ht
  omega

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

lemma mixed_zero {z : Fin n} (h : mixed G U z = 0) : contacts G U z = 0 := by
  unfold contacts
  apply sum_eq_zero
  intro x hx
  have br : Bare G z x := by
    by_contra no
    have pos : 0 < mixed G U z := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,no⟩⟩
    omega
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨hw,zw⟩ := mem_filter.mp hw
  exact br.2 w zw ((memN G).mp hw)

theorem impossible
    (hn : n = 62) (bad : ¬ G.cliqueTransversalNumber ≤ n - 13)
    (diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w)
    (deg : ∀ u, (N G u).card ≤ 12) (K : CoreData G U)
    (size : U.card = 22)
    (flow : 2*(∑ z ∈ Uᶜ, (12-(N G z).card)*(N G z ∩ U).card) +
        7*(hub G U).card + 3*((hub G U).filter (fun u => (N G u).card < 12)).card +
        4*(∑ z ∈ Uᶜ, mixed G U z) ≤ 4*U.card + ∑ z ∈ Uᶜ, singlesAt G U U z)
    (loss : (∑ z ∈ Uᶜ, singlesAt G U U z) ≤
      (∑ z ∈ Uᶜ, singlesAt G U (U \ hub G U) z) +
      ∑ x ∈ hub G U, (N G x ∩ U).card*(13-(N G x).card))
    (three : ∀ z ∉ U, (N G z).card = 9 → 2 ≤ (N G z ∩ U).card →
        singlesAt G U (U \ hub G U) z ≤ 3*(N G z ∩ U).card)
    (critical : ∀ z ∉ U, (N G z).card = 11 → 2 ≤ (N G z ∩ U).card →
      singlesAt G U (U \ hub G U) z = 2 → contacts G U z = 0 →
      2 ≤ over G U z + reserve G U z) :
    False := by
  have no (u : Fin n) (hu : u ∈ U \ hub G U) (v : Fin n) (hv : v ∈ U) :
      ¬ Bare G u v := by
    obtain ⟨um,miss⟩ := mem_sdiff.mp hu
    intro br
    exact miss (mem_filter.mpr ⟨um,v,mem_inter.mpr ⟨(memN G).mpr br.1,hv⟩,br⟩)
  have point (z : Fin n) (hz : z ∈ Uᶜ) :
      5*(N G z ∩ U).card + 2*singlesAt G U (U \ hub G U) z ≤
      over G U z + contacts G U z + Q (N G z ∩ U).card +
        3*((12-(N G z).card)*(N G z ∩ U).card) +
        4*mixed G U z + reserve G U z + 6 := by
    have zo := mem_compl.mp hz
    have dz := deg z
    apply point22
    · rw [show 12 - (N G z).card + 1 = 13 - (N G z).card by omega]
      exact Labels.singles_cap_raw G bad U (U \ hub G U) z
    · intro d
      exact Labels.singles_zero_local G bad zo sdiff_subset
        (fun u hu v hv => no u hu v (mem_inter.mp hv).2) (by omega)
    · intro d
      exact (Labels.singles_one G bad zo sdiff_subset no (by omega)).1
    · intro d
      exact Labels.singles_two G bad zo sdiff_subset no (by omega)
    · intro d
      exact three z zo (by omega)
    · intro d
      exact Next.full_column G bad diam deg K zo (by omega)
    · have h := walk_strength G diam K zo
      have le : singlesAt G U (U \ hub G U) z ≤ singlesAt G U U z := by
        apply sum_le_sum
        intro w _
        apply card_le_card
        intro v hv
        obtain ⟨vm,eq⟩ := mem_filter.mp hv
        obtain ⟨vU,vn⟩ := mem_sdiff.mp vm
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp vU).1,vn⟩,eq⟩
      omega
    intro d ht hs mb
    exact critical z zo (by omega) ht hs (mixed_zero G mb)
  have cols := sum_le_sum point
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at cols
  have walk := total G bad diam deg K
  have p := Next.small_shortfall G hn bad diam deg K size
  have h := hub_small G deg K
  have cut := cut_eq G deg K
  have pay := payment_all G deg K
  have count : (Uᶜ).card = 40 := by rw [card_compl,Fintype.card_fin,size]; omega
  rw [count,size] at walk
  omega

end E151Next.Outside.Next

#print axioms E151Next.Outside.Next.impossible
