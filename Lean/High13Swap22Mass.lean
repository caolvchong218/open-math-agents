import High13Swap22Defs

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


private noncomputable def oldTip22 (U : Finset (Fin n)) (u h : Fin n) :=
  if 11 ≤ (N G h).card ∧ Poor G U u then 6 else 0

private lemma slot_cost22 (D : Data G U) {u : Fin n} (hu : u ∈ U)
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

private lemma coarse22 (D : Data G U) {u : Fin n} (hu : u ∈ U) :
    ((Uᶜ).filter (fun z => u ∈ active G U z)).card * alpha61 G U u + support24 G U u ≤
      source24 G U u + ∑ h ∈ links G U u, oldTip22 G U u h := by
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
    have b := sum_le_sum (s := links G U u) (fun _ hh => slot_cost22 G D hu hd hh)
    rw [← sum_mul,sum_add_distrib,sum_const,smul_eq_mul,← Nat.mul_assoc] at b
    have main := a.trans b
    unfold source24 support24 oldTip22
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


private lemma vertex_bound22 (D : Data G U) {u : Fin n} (hu : u ∈ U) :
    ((Uᶜ).filter (fun z => u ∈ active G U z)).card * alpha61 G U u + support23 G U u ≤
      source24 G U u + nearHigh G U u * fee23 G U u := by
  have v := coarse22 G D hu
  by_cases po : Poor G U u
  · have e := po.1
    have b : bareCore G U u ≠ 0 := by have := po.2; omega
    simp only [support24,oldTip22,po,and_true,if_true,← sum_filter,sum_const,smul_eq_mul] at v
    simp only [support23,fee23,b,e,po,if_true,if_false]
    unfold nearHigh
    unfold nearHigh at v
    omega
  simp only [support24,oldTip22,po,and_false,if_false,sum_const_zero,add_zero] at v
  simp only [support23,po,if_false,tsub_zero]
  rw [Nat.mul_comm (fee23 G U u)]
  exact Nat.add_le_add_right v _

private noncomputable def tip22 (U : Finset (Fin n)) (u h : Fin n) :=
  if 11 ≤ (N G h).card then fee23 G U u else 0

private lemma tipexact22 (U : Finset (Fin n)) :
    (∑ u ∈ U, nearHigh G U u * fee23 G U u) = ∑ h ∈ U, shared23 G U h := by
  have select (u : Fin n) : U.filter (· ∈ links G U u) = links G U u := by
    ext v
    exact mem_filter.trans ⟨fun p => p.2,fun p => ⟨links_core G U u p,p⟩⟩
  calc
    _ = ∑ u ∈ U, ∑ h ∈ U, if h ∈ links G U u then tip22 G U u h else 0 := by
      simp only [← sum_filter,select,tip22,nearHigh,sum_const,smul_eq_mul]
    _ = ∑ h ∈ U, ∑ u ∈ U, if u ∈ links G U h then tip22 G U u h else 0 := by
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
      by_cases hi : 11 ≤ (N G h).card <;> simp [shared23,tip22,hi]


private lemma select22 (U : Finset (Fin n)) (z : Fin n) :
    U.filter (fun u => u ∈ active G U z) = active G U z := by
  ext u
  exact mem_filter.trans ⟨fun p => p.2,fun h => ⟨(mem_sdiff.mp (mem_filter.mp h).1).1,h⟩⟩


noncomputable def claim22 (U : Finset (Fin n)) (u : Fin n) :=
  (if Marked G U u then (links G U u).card else source24 G U u) +
    (if 10 ≤ (N G u).card ∧ (bareCore G U u = 2 ∨ Marked G U u) then
      (13 - (N G u).card) * (if (links G U u).card = 8 then 2 else
        (if (N G u).card = 12 then 5 else (links G U u).card)) else 0)

private lemma mass_vertex22 (D : Data G U) (bound : HotBound22 G U) {u : Fin n} (hu : u ∈ U) :
    (∑ z ∈ Uᶜ, if u ∈ active G U z then price22 G U z u else 0) +
      support23 G U u ≤ claim22 G U u + nearHigh G U u * fee23 G U u := by
  have pay := vertex_bound22 G D hu
  by_cases d : 10 ≤ (N G u).card
  · by_cases hot : bareCore G U u = 2 ∨ Marked G U u
    · have cap := bound u hu d hot
      have eq (z : Fin n) : (if u ∈ active G U z then price22 G U z u else 0) =
          (if u ∈ active G U z then (if Marked G U u then 1 else 2) else 0) +
          (if u ∈ active G U z ∧ hot22 G U z u then 1 else 0) := by
        rcases hot with b|m
        · by_cases c : u ∈ active G U z <;> by_cases h : hot22 G U z u <;>
            norm_num [price22,Marked,b,c,h]
        have b := m.2
        have dd := m.1
        by_cases c : u ∈ active G U z <;> by_cases h : hot22 G U z u <;>
          norm_num [price22,Marked,b,c,h,dd]
      rw [sum_congr rfl (fun z _ => eq z),sum_add_distrib,← sum_filter,← sum_filter,
        sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one]
      unfold claim22
      rw [if_pos (And.intro d hot)]
      by_cases mark : Marked G U u
      · have full := mark.1
        have b := mark.2
        norm_num [mark,source24,source61,support23,fee23,alpha61,full,b] at pay cap ⊢
        omega
      have two := hot.resolve_right mark
      simp only [mark,if_false]
      norm_num [alpha61,two] at pay
      omega
    have eq (z : Fin n) : price22 G U z u = alpha61 G U u := by
      unfold Marked at hot
      have a : ¬ (bareCore G U u = 1 ∧ (N G u).card = 12) := by tauto
      have b : bareCore G U u ≠ 2 := by tauto
      simp [price22,a,b]
    have no : ¬ Marked G U u := fun h => hot (Or.inr h)
    have b : bareCore G U u ≠ 2 := fun h => hot (Or.inl h)
    simp only [eq,← sum_filter,sum_const,smul_eq_mul,claim22,no,b,if_false,and_false,or_false,add_zero]
    exact pay
  have empty (z : Fin n) : u ∉ active G U z := fun h => d (mem_filter.mp h).2.1
  have no : ¬ Marked G U u := fun h => d (by have := h.1; omega)
  simp only [empty,if_false,sum_const_zero,zero_add,claim22,no,d,false_and,add_zero]
  omega

theorem active_mass22 (D : Data G U) (bound : HotBound22 G U) :
    (∑ z ∈ Uᶜ, ∑ u ∈ active G U z, price22 G U z u) +
    (∑ u ∈ U, support23 G U u) ≤
      (∑ u ∈ U, claim22 G U u) + ∑ u ∈ U, shared23 G U u := by
  have h := sum_le_sum (s := U) (fun _ hu => mass_vertex22 G D bound hu)
  simp only [sum_add_distrib] at h
  rw [sum_comm,tipexact22] at h
  simpa only [← sum_filter,select22] using h

end E151Next.NearFlow
#print axioms E151Next.NearFlow.active_mass22
