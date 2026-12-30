import High13Swap23Risk

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


private noncomputable def oldTip23 (U : Finset (Fin n)) (u h : Fin n) :=
  if 11 ≤ (N G h).card ∧ Poor G U u then 6 else 0

private lemma slot_cost23 (D : Data G U) {u : Fin n} (hu : u ∈ U)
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

private lemma coarse23 (D : Data G U) {u : Fin n} (hu : u ∈ U) :
    ((Uᶜ).filter (fun z => u ∈ active G U z)).card * alpha61 G U u + support24 G U u ≤
      source24 G U u + ∑ h ∈ links G U u, oldTip23 G U u h := by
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
    have b := sum_le_sum (s := links G U u) (fun _ hh => slot_cost23 G D hu hd hh)
    rw [← sum_mul,sum_add_distrib,sum_const,smul_eq_mul,← Nat.mul_assoc] at b
    have main := a.trans b
    unfold source24 support24 oldTip23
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


private lemma vertex_bound23 (D : Data G U) {u : Fin n} (hu : u ∈ U) :
    ((Uᶜ).filter (fun z => u ∈ active G U z)).card * alpha61 G U u + support23 G U u ≤
      source24 G U u + nearHigh G U u * fee23 G U u := by
  have v := coarse23 G D hu
  by_cases po : Poor G U u
  · have e := po.1
    have b : bareCore G U u ≠ 0 := by have := po.2; omega
    simp only [support24,oldTip23,po,and_true,if_true,← sum_filter,sum_const,smul_eq_mul] at v
    simp only [support23,fee23,b,e,po,if_true,if_false]
    unfold nearHigh
    unfold nearHigh at v
    omega
  simp only [support24,oldTip23,po,and_false,if_false,sum_const_zero,add_zero] at v
  simp only [support23,po,if_false,tsub_zero]
  rw [Nat.mul_comm (fee23 G U u)]
  exact Nat.add_le_add_right v _

private lemma hit_bound23 {u : Fin n} (hu : u ∈ U) :
    (riskHits G U u).card * bareCore G U u ≤
      (if bareCore G U u = 1 then (N G u ∩ Uᶜ).card else 0) := by
  by_cases b : bareCore G U u = 1
  · rw [if_pos b,b,mul_one]
    exact card_le_card (filter_subset _ _)
  rw [if_neg b]
  by_cases b0 : bareCore G U u = 0
  · simp [b0]
  have empty : riskHits G U u = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨m,r⟩ := mem_filter.mp hz
    have e : u ∈ N G z ∩ U :=
      mem_inter.mpr ⟨(memN G).mpr ((memN G).mp (mem_inter.mp m).1).symm,hu⟩
    have := r.2.2.2.2.2 u e
    omega
  simp [empty]

lemma mass_vertex23 (D : Data G U) (bound : RiskRowsBound G U) {u : Fin n} (hu : u ∈ U) :
    4 * (∑ z ∈ Uᶜ, if u ∈ active G U z then price23 G U z u else 0) +
      4 * support23 G U u + 2 * ((riskHits G U u).card * bareCore G U u) ≤
      claim23 G U u + 4 * (nearHigh G U u * fee23 G U u) + ∑ z ∈ riskRows G U u, rough G U z := by
  have v := vertex_bound23 G D hu
  by_cases mark : Marked G U u
  · have d := mark.1
    have b := mark.2
    have eq (z : Fin n) : (if u ∈ active G U z then price23 G U z u else 0) =
        (if u ∈ active G U z then 1 else 0) +
        (if Risk G U z ∧ u ∈ active G U z then 1 else 0) := by
      by_cases r : Risk G U z <;> by_cases c : u ∈ active G U z <;>
        norm_num [r,c,price23,d,b,alpha61,light61]
    rw [sum_congr rfl (fun z _ => eq z),sum_add_distrib,← sum_filter,← sum_filter]
    simp only [sum_const,smul_eq_mul,mul_one]
    have x := risk_bound23 G D bound hu mark
    have y := full_limit23 G D d (U := U)
    have z := risk_hit_cap G U u
    unfold riskRows at x ⊢
    norm_num [claim23,mark,source24,source61,support23,fee23,alpha61,d,b] at v ⊢
    omega
  have cmp (z : Fin n) (_hz : z ∈ Uᶜ) :
      (if u ∈ active G U z then price23 G U z u else 0) ≤
      (if u ∈ active G U z then alpha61 G U u else 0) := by
    unfold price23
    split_ifs <;> first | exact (light_bounds61 G U u).2 | omega
  have q := sum_le_sum (s := Uᶜ) cmp
  conv_rhs at q => rw [← sum_filter,sum_const,smul_eq_mul]
  have y := hit_bound23 G hu
  unfold claim23
  rw [if_neg mark]
  split_ifs at y ⊢ <;> omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.mass_vertex23
