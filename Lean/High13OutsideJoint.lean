import High13OutsideTotals
import High13SwapSinglesLocal

namespace E151Next.Outside.Joint

open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside.Counting
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

noncomputable abbrev hub (U : Finset (Fin n)) :=
  U.filter fun u => ∃ x ∈ N G u ∩ U, Bare G u x

noncomputable abbrev singlesAt (U V : Finset (Fin n)) (z : Fin n) :=
  ∑ h ∈ N G z ∩ U, (Labels.slot G V z h).card

noncomputable abbrev contacts (U : Finset (Fin n)) (z : Fin n) :=
  ∑ x ∈ N G z ∩ U, c G x z

noncomputable abbrev over (U : Finset (Fin n)) (z : Fin n) :=
  ∑ u ∈ U \ N G z, (c G u z - 2)

noncomputable abbrev beta (U : Finset (Fin n)) (x : Fin n) :=
  ((N G x ∩ U).filter (Bare G x)).card

noncomputable abbrev reserve (U : Finset (Fin n)) (z : Fin n) :=
  ∑ x ∈ N G z ∩ U, beta G U x

noncomputable abbrev squareCost (U : Finset (Fin n)) (x : Fin n) :=
  outsideShort G U x * (outsideShort G U x - 1)

theorem cut_eq (deg : ∀ x, (N G x).card ≤ 12) (K : CoreData G U) :
    (∑ z ∈ Uᶜ, (N G z ∩ U).card) + (∑ x ∈ U, outsideShort G U x) = 4*U.card := by
  have h := sum_congr (s₁ := U) rfl (fun _ hx => outside_four G deg K hx)
  rw [sum_add_distrib,sum_const,smul_eq_mul,edge_sum] at h
  omega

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

theorem joint_budget
    (hn : n = 62) (bad : ¬ G.cliqueTransversalNumber ≤ n - 13)
    (diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w)
    (deg : ∀ u, (N G u).card ≤ 12) (K : CoreData G U)
    (size : U.card = 20 ∨ U.card = 21) :
    17*(∑ x ∈ U, outsideShort G U x) + (∑ x ∈ U, squareCost G U x) +
      (∑ z ∈ Uᶜ, over G U z) + (∑ z ∈ Uᶜ, contacts G U z) +
      (∑ z ∈ Uᶜ, (12 - (N G z).card) * (N G z ∩ U).card) +
      (∑ z ∈ Uᶜ, Q (N G z ∩ U).card) ≤
    4 + 36*(U.card - 20) + (∑ z ∈ Uᶜ, singlesAt G U U z) := by
  have q : (Uᶜ).card = 62 - U.card := by rw [card_compl,Fintype.card_fin]; omega
  have rows := sum_congr (s₁ := Uᶜ) rfl (fun _ hz =>
    row_identity G diam (U := U) (mem_compl.mp hz))
  simp only [sum_add_distrib,sum_const,smul_eq_mul,q,← mul_sum] at rows
  rw [weighted G Uᶜ U,weighted G Uᶜ Uᶜ] at rows
  have j := slot_bound G bad Uᶜ U Uᶜ
  have prod := sum_congr (s₁ := Uᶜ) rfl (fun z _ => outside_product G deg U z)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,q,← mul_sum] at prod
  have core := sum_congr (s₁ := U) rfl (fun _ hx => core_exact G deg K hx)
  simp only [sum_add_distrib,← mul_sum] at core
  rw [edge_sum G U Uᶜ] at core
  have cut := cut_eq G deg K
  unfold over contacts singlesAt Labels.slot
  rcases size with h|h <;> rw [h] at rows prod cut ⊢ <;> omega

theorem small_shortfall
    (hn : n = 62) (bad : ¬ G.cliqueTransversalNumber ≤ n - 13)
    (diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w)
    (deg : ∀ u, (N G u).card ≤ 12) (K : CoreData G U)
    (size : U.card = 20 ∨ U.card = 21) :
    (∑ x ∈ U, outsideShort G U x) ≤ 6 := by
  have h := joint_budget G hn bad diam deg K size
  have cut := cut_eq G deg K
  have per (z : Fin n) (_hz : z ∈ Uᶜ) :
      singlesAt G U U z ≤
        (12 - (N G z).card) * (N G z ∩ U).card + (N G z ∩ U).card := by
    have eq : 13 - (N G z).card = 12 - (N G z).card + 1 := by have := deg z; omega
    have hi := Labels.singles_cap_raw G bad U U z
    rw [eq,Nat.add_mul,one_mul] at hi
    exact hi
  have total := sum_le_sum per
  rw [sum_add_distrib] at total
  omega

/-- Removing all endpoints of internal bare edges costs one row for
each of their single arrivals, plus the reverse deficits at each label. -/
private lemma payment {k r d p b : ℕ} (split : r+k=d) (cap : d ≤ 12)
    (inner : 8+b ≤ k) (pos : 0 < b) (sh : p+r=4) :
    2*(k*(13-d)) + r*b ≤ 13*p + p*(p-1) + 8 + (if d < 12 then 3 else 0) := by
  have sp : p = 4-r := by omega
  rw [sp]
  have k9 : 9 ≤ k := by omega
  have k12 : k ≤ 12 := by omega
  have r3 : r ≤ 3 := by omega
  interval_cases k <;> interval_cases r <;> split <;> omega

theorem payment_all (deg : ∀ x, (N G x).card ≤ 12) (K : CoreData G U) :
    2*(∑ x ∈ hub G U, (N G x ∩ U).card * (13-(N G x).card)) +
      (∑ z ∈ Uᶜ, reserve G U z) ≤
    13*(∑ x ∈ U, outsideShort G U x) + (∑ x ∈ U, squareCost G U x) +
      8*(hub G U).card + 3*((hub G U).filter fun x => (N G x).card < 12).card := by
  let H := hub G U
  have row (u : Fin n) (hu : u ∈ U) :
      (if u ∈ H then 2*((N G u ∩ U).card * (13-(N G u).card)) else 0) +
        (N G u ∩ Uᶜ).card * beta G U u ≤
      13*outsideShort G U u + squareCost G U u +
      (if u ∈ H then 8 else 0) + (if u ∈ H then (if (N G u).card < 12 then 3 else 0) else 0) := by
    by_cases uh : u ∈ H
    · have pos : 0 < beta G U u := by
        obtain ⟨v,hv,b⟩ := (mem_filter.mp uh).2
        exact card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,b⟩⟩
      have inner : 8 + beta G U u ≤ (N G u ∩ U).card := by
        have dis : Disjoint (links G U u) ((N G u ∩ U).filter (Bare G u)) := by
          apply Finset.disjoint_left.mpr
          intro v vl vb
          obtain ⟨w,hw,vw⟩ := (mem_filter.mp vl).2
          exact (mem_filter.mp vb).2.2 w (mem_filter.mp hw).2 vw
        have sub : links G U u ⊆ N G u ∩ U :=
          fun _ h => mem_inter.mpr ⟨links_sub G U u h,links_core G U u h⟩
        have h := card_le_card (union_subset sub (filter_subset (Bare G u) _))
        rw [card_union_of_disjoint dis] at h
        exact (Nat.add_le_add_right (K.eight u hu) _).trans h
      simp only [if_pos uh]
      exact payment (split_degree G U u) (deg u) inner pos (outside_four G deg K hu)
    have zero : beta G U u = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact uh (mem_filter.mpr ⟨hu,v,mem_filter.mp hv⟩)
    simp [zero,uh]
  have fh : U.filter (· ∈ H) = H := by
    ext x
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
  have sum := sum_le_sum row
  simp only [sum_add_distrib,← sum_filter,fh,← mul_sum,sum_const,smul_eq_mul] at sum
  unfold reserve
  rw [weighted]
  rw [Nat.mul_comm 8,Nat.mul_comm 3]
  exact sum

theorem hub_small (deg : ∀ x, (N G x).card ≤ 12) (K : CoreData G U) :
    (hub G U).card ≤ ∑ x ∈ U, outsideShort G U x := by
  trans ∑ x ∈ hub G U, outsideShort G U x
  · trans ∑ _x ∈ hub G U, (1 : ℕ)
    · simp
    apply sum_le_sum
    intro x hx
    obtain ⟨hu,v,hv,b⟩ := mem_filter.mp hx
    exact le_trans (card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,b⟩⟩) (bare_point G deg K hu)
  exact sum_le_sum_of_subset (filter_subset _ _)

theorem full_column
    (bad : ¬ G.cliqueTransversalNumber ≤ n - 13) (K : CoreData G U)
    {z : Fin n} (hz : z ∉ U) (hd : (N G z).card = 12)
    (empty : contacts G U z = 0) :
    9*(N G z ∩ U).card ≤ over G U z + 12 + 2*reserve G U z := by
  let T := N G z ∩ U
  let D := T.biUnion fun x => (N G x ∩ U).filter (Bare G x)
  have dU : D ⊆ U := by
    intro a ha
    obtain ⟨x,_,ax⟩ := mem_biUnion.mp ha
    exact (mem_inter.mp (mem_filter.mp ax).1).2
  have cost : D.card ≤ reserve G U z := card_biUnion_le
  have rev := full_bound G (d := 12) bad (U := U \ D)
    (fun h => hz (mem_sdiff.mp h).1) hd
    (show N G z ∩ Uᶜ ⊆ N G z from inter_subset_left) (by
      intro w wn out
      have hu : w ∈ U := by
        by_contra h
        exact out (mem_inter.mpr ⟨wn,mem_compl.mpr h⟩)
      have wt : w ∈ T := mem_inter.mpr ⟨wn,hu⟩
      refine ⟨clean_bare G wt empty,?_⟩
      intro a ha br
      obtain ⟨ha,nd⟩ := mem_sdiff.mp ha
      exact nd (mem_biUnion.mpr ⟨w,wt,mem_filter.mpr
        ⟨mem_inter.mpr ⟨(memN G).mpr br.1.symm,ha⟩,bare_reverse G br⟩⟩))
  have upper : (∑ w ∈ N G z ∩ Uᶜ, (N G w ∩ (U \ D)).card) ≤
      ∑ w ∈ N G z ∩ Uᶜ, (N G w ∩ U).card := by
    apply sum_le_sum
    intro w _
    exact card_le_card (inter_subset_inter (Subset.refl _) sdiff_subset)
  have part := card_sdiff_add_card_inter (U \ D) (N G z)
  rw [card_sdiff_of_subset dU] at part
  have le : ((U \ D) ∩ N G z).card ≤ (N G z ∩ U).card := by
    rw [inter_comm]
    exact card_le_card (inter_subset_inter (Subset.refl _) sdiff_subset)
  have count := split_degree G U z
  have paths := walk_components G U z
  have low := sum_le_sum (s := N G z ∩ U)
    (fun _ hx => inner_eight G K (mem_inter.mp hx).2)
  rw [sum_const,smul_eq_mul] at low
  have rows : (∑ u ∈ U \ N G z, c G u z) ≤ over G U z + 2*(U \ N G z).card := by
    have h := sum_le_sum (s := U \ N G z)
      (f := fun u => c G u z) (g := fun u => (c G u z - 2) + 2)
      (fun _ _ => by omega)
    rw [sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm _ 2] at h
    exact h
  have h := card_sdiff_add_card_inter U (N G z)
  rw [inter_comm] at h
  unfold contacts at empty
  omega

end E151Next.Outside.Joint

#print axioms E151Next.Outside.Joint.joint_budget
#print axioms E151Next.Outside.Joint.small_shortfall
#print axioms E151Next.Outside.Joint.hub_small
