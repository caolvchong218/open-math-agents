import High13Swap23Mass

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}



private noncomputable def tip23 (U : Finset (Fin n)) (u h : Fin n) :=
  if 11 ≤ (N G h).card then fee23 G U u else 0

private lemma tipexact23 (U : Finset (Fin n)) :
    (∑ u ∈ U, nearHigh G U u * fee23 G U u) = ∑ h ∈ U, shared23 G U h := by
  have select (u : Fin n) : U.filter (· ∈ links G U u) = links G U u := by
    ext v
    exact mem_filter.trans ⟨fun p => p.2,fun p => ⟨links_core G U u p,p⟩⟩
  calc
    _ = ∑ u ∈ U, ∑ h ∈ U, if h ∈ links G U u then tip23 G U u h else 0 := by
      simp only [← sum_filter,select,tip23,nearHigh,sum_const,smul_eq_mul]
    _ = ∑ h ∈ U, ∑ u ∈ U, if u ∈ links G U h then tip23 G U u h else 0 := by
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
      by_cases hi : 11 ≤ (N G h).card <;> simp [shared23,tip23,hi]


private lemma select23 (U : Finset (Fin n)) (z : Fin n) :
    U.filter (fun u => u ∈ active G U z) = active G U z := by
  ext u
  exact mem_filter.trans ⟨fun p => p.2,fun h => ⟨(mem_sdiff.mp (mem_filter.mp h).1).1,h⟩⟩

lemma rough_reverse (U : Finset (Fin n)) :
    (∑ u ∈ U, ∑ z ∈ riskRows G U u, rough G U z) =
      2 * ∑ u ∈ U, (riskHits G U u).card * bareCore G U u := by
  have eq (z : Fin n) :
      (∑ u ∈ U, if Risk G U z ∧ u ∈ active G U z then rough G U z else 0) =
      2 * ∑ h ∈ N G z ∩ U, if Risk G U z then bareCore G U h else 0 := by
    by_cases r : Risk G U z
    · simp only [r,true_and,if_true,← sum_filter,select23,sum_const,smul_eq_mul,
        r.2.2.1,rough]
    simp [r]
  unfold riskRows
  simp only [sum_filter]
  rw [sum_comm,sum_congr rfl (fun z _ => eq z),← mul_sum,
    reverse_edges G Uᶜ U (fun z h => if Risk G U z then bareCore G U h else 0)]
  simp only [riskHits,← sum_filter,sum_const,smul_eq_mul]

theorem active_mass23 (D : Data G U) (bound : RiskRowsBound G U) :
    4 * (∑ z ∈ Uᶜ, ∑ u ∈ active G U z, price23 G U z u) +
    4 * (∑ u ∈ U, support23 G U u) ≤
      (∑ u ∈ U, claim23 G U u) + 4 * ∑ u ∈ U, shared23 G U u := by
  have h := sum_le_sum (s := U) (fun _ hu => mass_vertex23 G D bound hu)
  simp only [sum_add_distrib,← mul_sum] at h
  rw [sum_comm,tipexact23,rough_reverse] at h
  simp only [← sum_filter,select23] at h
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.active_mass23
