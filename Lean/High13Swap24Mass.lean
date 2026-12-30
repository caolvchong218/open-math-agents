import High13Swap24Base

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}



noncomputable def source24 (U : Finset (Fin n)) (u : Fin n) :=
  if 10 ≤ (N G u).card then source61 G U u else 0

noncomputable def support24 (U : Finset (Fin n)) (u : Fin n) :=
  if Poor G U u then 4 * nearHigh G U u else 0

noncomputable def shared24 (U : Finset (Fin n)) (u : Fin n) :=
  if 11 ≤ (N G u).card then 6 * nearPoor G U u else 0

private noncomputable def tip24 (U : Finset (Fin n)) (u h : Fin n) :=
  if 11 ≤ (N G h).card ∧ Poor G U u then 6 else 0

private lemma slot_cost24 (D : Data G U) {u : Fin n} (hu : u ∈ U)
    (hd : 10 ≤ (N G u).card) {h : Fin n} (hh : h ∈ links G U u) :
    (slot G Uᶜ u h).card * alpha61 G U u ≤
      (if (N G u).card = 12 then 1 else 2) * alpha61 G U u + (if 11 ≤ (N G h).card ∧ Poor G U u then 2 else 0) := by
  have cap := slot_cap G (V := Uᶜ) D.fail (links_sub G U u hh)
  have d := D.degree u
  by_cases full : (N G u).card = 12
  · rw [if_pos full]
    exact (Nat.mul_le_mul_right _ (show (slot G Uᶜ u h).card ≤ 1 by omega)).trans
      (Nat.le_add_right _ _)
  rw [if_neg full]
  by_cases small : (slot G Uᶜ u h).card ≤ 2
  · exact (Nat.mul_le_mul_right _ small).trans (Nat.le_add_right _ _)
  have atThree : (slot G Uᶜ u h).card = 3 := by omega
  have degTen : (N G u).card = 10 := by omega
  have via : slot G Uᶜ u h ⊆ N G h ∩ Uᶜ := by
    intro z hz
    exact mem_inter.mpr ⟨(memN G).mpr (slot_adj G hz).symm,(mem_sdiff.mp (mem_filter.mp hz).1).1⟩
  have x := card_le_card via
  have y := inner_eight G D.core (links_core G U u hh)
  have p := split_degree G U h
  have high : 11 ≤ (N G h).card := by omega
  have : bareCore G U u ≤ 2 := by
    have := bare_gap G U u
    have := D.core.eight u hu
    have := gap_card G U u
    have := split_degree G U u
    omega
  unfold alpha61 Poor
  rw [atThree]
  split_ifs <;> omega

private lemma mass_vertex24 (D : Data G U) {u : Fin n} (hu : u ∈ U) :
    ((Uᶜ).filter (fun z => u ∈ active G U z)).card * alpha61 G U u + support24 G U u ≤
      source24 G U u + ∑ h ∈ links G U u, tip24 G U u h := by
  by_cases hd : 10 ≤ (N G u).card
  · have inc : (Uᶜ).filter (fun z => u ∈ active G U z) ⊆ (links G U u).biUnion (slot G Uᶜ u) := by
      intro z hz
      obtain ⟨zo,um⟩ := mem_filter.mp hz
      obtain ⟨xm,_,h,hl,eq⟩ := mem_filter.mp um
      have zn : z ∉ N G u := fun hy =>
        (mem_sdiff.mp xm).2 ((memN G).mpr ((memN G).mp hy).symm)
      have rev : (N G u).filter (G.Adj z) = (N G z).filter (G.Adj u) := by
        ext y
        simp only [mem_filter,memN,and_comm]
      exact mem_biUnion.mpr ⟨h,hl,mem_filter.mpr ⟨mem_sdiff.mpr ⟨zo,zn⟩,rev.trans eq⟩⟩
    have a := Nat.mul_le_mul_right (alpha61 G U u) ((card_le_card inc).trans card_biUnion_le)
    have b := sum_le_sum (s := links G U u) (fun _ hh => slot_cost24 G D hu hd hh)
    rw [← sum_mul,sum_add_distrib,sum_const,smul_eq_mul,← Nat.mul_assoc] at b
    have main := a.trans b
    unfold source24 support24 tip24
    rw [if_pos hd]
    by_cases poor : Poor G U u
    · simp only [poor,and_true,if_true,← sum_filter,sum_const,smul_eq_mul] at main ⊢
      unfold source61 nearHigh
      omega
    simp only [poor,and_false,if_false,sum_const_zero,add_zero] at main ⊢
    exact main
  have empty : (Uᶜ).filter (fun z => u ∈ active G U z) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact hd (mem_filter.mp (mem_filter.mp hz).2).2.1
  have np : ¬ Poor G U u := fun p => hd (le_of_eq p.1.symm)
  simp [empty,support24,np]

private lemma tipexact24 (U : Finset (Fin n)) :
    (∑ u ∈ U, ∑ h ∈ links G U u, tip24 G U u h) = ∑ h ∈ U, shared24 G U h := by
  have select (u : Fin n) : U.filter (· ∈ links G U u) = links G U u := by
    ext v
    exact mem_filter.trans ⟨fun p => p.2,fun p => ⟨links_core G U u p,p⟩⟩
  calc
    _ = ∑ u ∈ U, ∑ h ∈ U, if h ∈ links G U u then tip24 G U u h else 0 := by
      simp only [← sum_filter,select]
    _ = ∑ h ∈ U, ∑ u ∈ U, if u ∈ links G U h then tip24 G U u h else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro h hh
      apply sum_congr rfl
      intro u hu
      have iff : h ∈ links G U u ↔ u ∈ links G U h :=
        ⟨AllFlow.symmetric G hu,AllFlow.symmetric G hh⟩
      simp only [iff]
    _ = _ := by
      apply sum_congr rfl
      intro h _
      rw [← sum_filter,select]
      by_cases hi : 11 ≤ (N G h).card <;> simp [shared24,tip24,hi,nearPoor,← sum_filter,Nat.mul_comm]

theorem active_mass24 (D : Data G U) :
    (∑ z ∈ Uᶜ, ∑ u ∈ active G U z, alpha61 G U u) + (∑ u ∈ U, support24 G U u) ≤
      (∑ u ∈ U, source24 G U u) + ∑ u ∈ U, shared24 G U u := by
  have eq (z : Fin n) :
      (∑ u ∈ active G U z, alpha61 G U u) =
      ∑ u ∈ U, if u ∈ active G U z then alpha61 G U u else 0 := by
    have le : U.filter (fun u => u ∈ active G U z) = active G U z := by
      ext u
      exact mem_filter.trans ⟨fun p => p.2,fun h => ⟨(mem_sdiff.mp (mem_filter.mp h).1).1,h⟩⟩
    rw [← sum_filter,le]
  rw [sum_congr rfl (fun z _ => eq z),sum_comm,← tipexact24,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro u hu
  rw [← sum_filter,sum_const,smul_eq_mul]
  exact mass_vertex24 G D hu

end E151Next.NearFlow
#print axioms E151Next.NearFlow.active_mass24
