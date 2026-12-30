import High13SwapBalance

namespace E151Next.NearFlow
open SimpleGraph Finset E151Bounded HighSwap
open E151Next.Sparse13 E151Next.AllFlow
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

/-- Reverse the order of a weighted sum over the core links. -/
theorem links_sum (U : Finset (Fin n)) (f : Fin n → ℕ) :
    (∑ u ∈ U, ∑ v ∈ links G U u, f v) =
      ∑ v ∈ U, (links G U v).card * f v := by
  have select (u : Fin n) : U.filter (· ∈ links G U u) = links G U u := by
    ext v
    exact mem_filter.trans ⟨fun p => p.2,fun p => ⟨links_core G U u p,p⟩⟩
  calc
    _ = ∑ u ∈ U, ∑ v ∈ U, if v ∈ links G U u then f v else 0 := by
      simp only [← sum_filter,select]
    _ = ∑ v ∈ U, ∑ u ∈ U, if u ∈ links G U v then f v else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro v hv
      apply sum_congr rfl
      intro u hu
      have iff : v ∈ links G U u ↔ u ∈ links G U v :=
        ⟨AllFlow.symmetric G hu,AllFlow.symmetric G hv⟩
      simp only [iff]
    _ = _ := by simp only [← sum_filter,select,sum_const,smul_eq_mul]

noncomputable def adjusted (u : Fin n) :=
  12 - (N G u).card - (if (N G u).card < 10 then 1 else 0)

lemma local_adjusted (U : Finset (Fin n)) (u : Fin n) :
    (∑ x ∈ links G U u, adjusted G x) = insideDef G U u - lowLinks G U u := by
  have eq (x : Fin n) :
      adjusted G x + (if (N G x).card < 10 then 1 else 0) = 12 - (N G x).card := by
    unfold adjusted
    split <;> omega
  have h := sum_congr (s₁ := links G U u) rfl (fun x _ => eq x)
  rw [sum_add_distrib,← card_filter] at h
  unfold lowLinks insideDef
  omega

/-- Move the charge for missing degrees from the neighbours of the
deficient vertex to the vertex itself. The sum is unchanged. -/
noncomputable def cost (U : Finset (Fin n)) (u : Fin n) :=
  2 * ((links G U u).card * adjusted G u) +
    (penalty G U u - 2 * (insideDef G U u - lowLinks G U u))

lemma cost_eq (U : Finset (Fin n)) (u : Fin n) :
    cost G U u + 2 * (insideDef G U u - lowLinks G U u) =
      2 * ((links G U u).card * adjusted G u) + penalty G U u := by
  unfold cost
  rw [add_assoc,Nat.sub_add_cancel]
  simpa only [penalty] using
    (show 2 * (insideDef G U u - lowLinks G U u) ≤ penalty G U u by
      unfold penalty
      exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

theorem cost_sum (U : Finset (Fin n)) :
    (∑ u ∈ U, cost G U u) = ∑ u ∈ U, penalty G U u := by
  have h := sum_congr (s₁ := U) rfl (fun u _ => cost_eq G U u)
  simp only [sum_add_distrib,← mul_sum] at h
  have eq := links_sum G U (adjusted G)
  simp only [local_adjusted] at eq
  rw [eq] at h
  omega

theorem cost_bound (D : Data G U) (lower : 24 * U.card ≤ ∑ u ∈ U, linkSum G u) :
    (∑ u ∈ U, cost G U u) ≤ 8 * (63 - n) * U.card := by
  rw [cost_sum]
  exact total_bound G D lower

theorem cost_base (D : Data G U) {u : Fin n} (hu : u ∈ U) :
    16 * adjusted G u + 8 * ((links G U u).card - 8) ≤ cost G U u := by
  have h := Nat.mul_le_mul_right (adjusted G u) (D.core.eight u hu)
  have eq := cost_eq G U u
  simp only [penalty] at eq
  omega

theorem cost_high (D : Data G U) {u : Fin n} (hu : u ∈ U) (h : 11 ≤ (N G u).card) :
    16 * (12 - (N G u).card) + 8 * ((links G U u).card - 8) +
    2 * (insideDef G U u + triangleLoss G U u +
      (2 * outerDef G U u + lowLinks G U u - inflow G U u)) +
    (if (N G u).card = 12 then totalLoss G u +
        2 * (12 - (links G U u).card + outflow G U u - (singles G u).card)
      else 2) ≤ cost G U u := by
  have h8 := Nat.mul_le_mul_right (adjusted G u) (D.core.eight u hu)
  have eq := cost_eq G U u
  have e : ¬ (N G u).card < 10 := by omega
  simp only [penalty,adjusted,h,if_true,e,if_false,Nat.sub_zero] at h8 eq
  by_cases d : (N G u).card = 12 <;> simp only [d,if_true,if_false] at eq ⊢ <;> omega

theorem cost_deficient (D : Data G U) {u : Fin n} (hu : u ∈ U)
    (h : (N G u).card < 12) : 18 ≤ cost G U u := by
  by_cases hi : 11 ≤ (N G u).card
  · have t := cost_high G D hu hi
    rw [if_neg (ne_of_lt h)] at t
    omega
  have t := cost_base G D hu
  unfold adjusted at t
  split at t <;> omega

theorem few_deficient (D : Data G U) (lower : 24 * U.card ≤ ∑ u ∈ U, linkSum G u) :
    18 * (U.filter (fun u => (N G u).card < 12)).card ≤ 8 * (63 - n) * U.card := by
  let L := U.filter fun u => (N G u).card < 12
  calc
    _ = ∑ _u ∈ L, 18 := by simp [L,Nat.mul_comm]
    _ ≤ ∑ u ∈ L, cost G U u :=
      sum_le_sum fun _ h => cost_deficient G D (mem_filter.mp h).1 (mem_filter.mp h).2
    _ ≤ ∑ u ∈ U, cost G U u := sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ _ := cost_bound G D lower

end E151Next.NearFlow
#print axioms E151Next.NearFlow.few_deficient
