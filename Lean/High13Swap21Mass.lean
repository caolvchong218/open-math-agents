import High13Swap21Defs
import High13Swap22Base
import High13Swap20Budget

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}



noncomputable def arrivals21 (U : Finset (Fin n)) (u : Fin n) :=
  (Uᶜ).filter (fun z => u ∈ active G U z)

noncomputable def drop21 (U : Finset (Fin n)) (u : Fin n) :=
  (13 - (N G u).card) * (if 10 ≤ (N G u).card then gap G U u else (N G u ∩ U).card)

noncomputable def medium21 (U : Finset (Fin n)) (u : Fin n) :=
  if 10 ≤ (N G u).card then
    if bareCore G U u = 0 then 0 else
      if bareCore G U u = 1 then (13 - (N G u).card) *
        ((links G U u).card + 3 * (if (links G U u).card = 8 then 2 else
          if (N G u).card = 12 then 5 else (links G U u).card))
      else 4 * ((13 - (N G u).card) * (links G U u).card)
  else 0

lemma slots_small21 (D : Data G U) {u : Fin n} (hu : u ∈ U) :
    (∑ h ∈ N G u ∩ U, (slot G Uᶜ u h).card) ≤ (arrivals21 G U u).card + drop21 G U u := by
  let K := N G u ∩ U
  have all (T : Finset (Fin n)) (sub : T ⊆ K) :
      (∑ h ∈ T, (slot G Uᶜ u h).card) ≤ (13 - (N G u).card) * T.card := by
    have le := sum_le_sum (s := T) (fun _ hh =>
      slot_cap G (V := Uᶜ) D.fail (mem_inter.mp (sub hh)).1)
    rw [sum_const,smul_eq_mul,Nat.mul_comm] at le
    exact le
  unfold drop21
  by_cases d : 10 ≤ (N G u).card
  · rw [if_pos d]
    have inc : links G U u ⊆ K := fun _ h => mem_inter.mpr ⟨links_sub G U u h,links_core G U u h⟩
    have dis : Set.PairwiseDisjoint (↑(links G U u) : Set (Fin n)) (slot G Uᶜ u) := by
      intro h _ k _ ne
      exact Finset.disjoint_left.mpr fun _ a b =>
        ne (singleton_injective ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2))
    have main : (∑ h ∈ links G U u, (slot G Uᶜ u h).card) ≤ (arrivals21 G U u).card := by
      rw [← card_biUnion dis]
      apply card_le_card
      intro z hz
      obtain ⟨h,hl,hs⟩ := mem_biUnion.mp hz
      obtain ⟨m,e⟩ := mem_filter.mp hs
      obtain ⟨zo,nz⟩ := mem_sdiff.mp m
      have uz : u ∉ N G z := fun m => nz ((memN G).mpr ((memN G).mp m).symm)
      exact mem_filter.mpr ⟨zo,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,uz⟩,d,h,hl,
        (shared_eq G z u).trans e⟩⟩
    have small := all (K \ links G U u) sdiff_subset
    have eq := sum_sdiff (f := fun h => (slot G Uᶜ u h).card) inc
    change (∑ h ∈ K, _) ≤ _ + (13 - (N G u).card) * (K \ links G U u).card
    omega
  rw [if_neg d]
  exact (all _ (Subset.refl _)).trans (Nat.le_add_left _ _)

lemma active_small21 (D : Data G U) (bound : HotBound21 G U) {u : Fin n} (hu : u ∈ U) :
    (∑ z ∈ arrivals21 G U u, add21 G U z u) ≤ medium21 G U u := by
  by_cases d : 10 ≤ (N G u).card
  · have inc : arrivals21 G U u ⊆ (links G U u).biUnion (slot G Uᶜ u) := by
      intro z hz
      obtain ⟨zo,a⟩ := mem_filter.mp hz
      obtain ⟨_,_,h,hl,e⟩ := mem_filter.mp a
      exact mem_biUnion.mpr ⟨h,hl,actives_via G zo a e⟩
    have cap := (card_le_card inc).trans card_biUnion_le
    have pay := sum_le_sum (s := links G U u)
      (fun _ hh => slot_cap G (V := Uᶜ) D.fail (links_sub G U u hh))
    rw [sum_const,smul_eq_mul,Nat.mul_comm] at pay
    have T := cap.trans pay
    unfold medium21
    rw [if_pos d]
    by_cases b0 : bareCore G U u = 0
    · simp [b0,add21]
    rw [if_neg b0]
    by_cases b1 : bareCore G U u = 1
    · rw [if_pos b1,mul_add]
      let R := arrivals21 G U u
      have each (z : Fin n) (_hz : z ∈ R) :
          add21 G U z u = 1 + (if hot22 G U z u then 3 else 0) := by
        by_cases hot : hot22 G U z u <;> norm_num [add21,b1,hot]
      have p := bound u hu d (Or.inl b1)
      change (∑ z ∈ R, _) ≤ _
      rw [sum_congr rfl each,sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
      unfold R arrivals21
      rw [filter_filter]
      unfold arrivals21 at T
      rw [Nat.mul_left_comm (13 - (N G u).card) 3]
      omega
    simp only [add21,b0,b1,false_and,if_false,sum_const,smul_eq_mul]
    omega
  have empty : arrivals21 G U u = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun _ hz => d (mem_filter.mp (mem_filter.mp hz).2).2.1
  simp [medium21,d,empty]

set_option maxHeartbeats 3500000 in
lemma numeric_pay21 (D : Data G U) {u : Fin n} (hu : u ∈ U) :
    2 * drop21 G U u + 4 * ((N G u ∩ Uᶜ).card * bareCore G U u) + medium21 G U u ≤
      29 * outsideShort G U u := by
  have low := D.core.eight u hu
  have high := D.degree u
  have hk := gap_card G U u
  have hs := split_degree G U u
  have hb := bare_gap G U u
  have low' : 8 ≤ (N G u).card := by omega
  have cap : bareCore G U u ≤ 4 := by omega
  unfold medium21 drop21 outsideShort
  interval_cases (N G u).card <;> interval_cases bareCore G U u <;> norm_num <;>
    (first | omega | (split_ifs <;> omega))

private lemma active_filter21 (U : Finset (Fin n)) (z : Fin n) :
    U.filter (fun u => u ∈ active G U z) = active G U z := by
  ext u
  exact mem_filter.trans ⟨fun p => p.2,fun h => ⟨(mem_sdiff.mp (mem_filter.mp h).1).1,h⟩⟩

lemma swap_active21 (U : Finset (Fin n)) (f : Fin n → Fin n → ℕ) :
    (∑ u ∈ U, ∑ z ∈ arrivals21 G U u, f z u) =
      ∑ z ∈ Uᶜ, ∑ u ∈ active G U z, f z u := by
  unfold arrivals21
  simp only [sum_filter]
  rw [sum_comm]
  simp only [← sum_filter,active_filter21]

lemma swap_arrows21 (D : Data G U) (bound : HotBound21 G U) :
    2 * (∑ z ∈ Uᶜ, singlesAt G U U z) + (∑ z ∈ Uᶜ, tax21 G U z) ≤
      2 * (∑ z ∈ Uᶜ, (active G U z).card) + 29 * (∑ x ∈ U, outsideShort G U x) := by
  have raw := sum_le_sum (s := U) fun _ h => slots_small21 G D h
  have sup := sum_le_sum (s := U) fun _ h => active_small21 G D bound h
  have tax := sum_le_sum (s := U) fun _ h => numeric_pay21 G D h
  have eq := swap_active21 G U (fun _ _ => 1)
  rw [sum_add_distrib] at raw
  rw [swap_active21] at sup
  simp only [sum_add_distrib,← mul_sum] at tax
  simp only [sum_const,smul_eq_mul,mul_one] at eq
  have flip : (∑ z ∈ Uᶜ, singlesAt G U U z) =
      ∑ u ∈ U, ∑ h ∈ N G u ∩ U, (slot G Uᶜ u h).card := slot_swap G Uᶜ U U
  unfold tax21
  rw [sum_add_distrib,← mul_sum,rough_sum,flip]
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.swap_arrows21
