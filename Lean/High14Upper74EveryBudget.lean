import High14Upper74EveryBase
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Joint
namespace Every
open Trim
lemma exterior_fees (U : Finset (Fin n)) :
    (∑ z ∈ Uᶜ, ∑ u ∈ received G U z, fee G U u) ≤
      ∑ u ∈ U, (sends G U u).card * fee G U u := by
  have eq (z : Fin n) :
      (∑ u ∈ received G U z, fee G U u) =
      ∑ u ∈ U, if u ∈ received G U z then fee G U u else 0 := by
    have le : U.filter (fun u => u ∈ received G U z) = received G U z := by
      ext u
      exact mem_filter.trans ⟨fun p => p.2,fun h =>
        ⟨active_sub G (received_sub G U z h),h⟩⟩
    rw [← sum_filter,le]
  calc
    _ ≤ ∑ z, ∑ u ∈ received G U z, fee G U u := sum_le_sum_of_subset (subset_univ _)
    _ = _ := by
      rw [sum_congr rfl (fun z _ => eq z),sum_comm]
      simp only [← sum_filter,sum_const,smul_eq_mul,sends]


theorem levy_flip (U : Finset (Fin n)) :
    (∑ z ∈ Uᶜ, levy G U z) = ∑ u ∈ U, taxes G U u := by
  unfold levy taxes
  rw [reverse_edges G Uᶜ U (fun z u => if 2 ≤ bareCore G U u then toll G U z else 0)]

set_option maxHeartbeats 1600000 in
theorem budget {δ : Fin n → ℕ}
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (pays : ∀ u ∈ U,
    12 * gross G U u + 12 * (received G U u).card + 64 * short14 G U u +
      ((sends G U u).card * fee G U u + taxes G U u) +
      36 * cross G Uᶜ u + 6 * bonus G U u + 15 * ((N G u ∩ U).card * unit G U u) +
      δ u ≤
      408 + 12 * ((links G U u).card - 8) + 24 * ((N G u ∩ U).card * (13 - (N G u).card)) +
      12 * (sends G U u).card + 6 * revenue G U u + 15 * helpers G U u) :
    (∑ z ∈ Uᶜ, weight G U z) + 64 * (∑ u ∈ U, short14 G U u) + (∑ u ∈ U, δ u) ≤
      120 * U.card + 12 * (∑ z ∈ Uᶜ, (received G U z).card) := by
  have hi := sum_le_sum pays
  unfold gross at hi
  unfold weight
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at hi ⊢
  have help_eq := help_flip G U
  have sf := sf_flip14 G U
  have rev := bonus_sum G U
  have cross := cross_flip14 G U
  have ext := NearFlow.cross_diff G U
  have spill := spill_eq G U
  have inc := income_balance75 G U
  have ef := exterior_fees G U
  have tax := levy_flip G U
  omega

lemma regular_payment (D : Frontier14.Data G U) (hn : n = 74)
    (reg : ∀ u ∈ U, Regular G U u) {u : Fin n} (hu : u ∈ U) :
    12 * gross G U u + 12 * (received G U u).card + 64 * short14 G U u +
      ((sends G U u).card * fee G U u + taxes G U u) +
      36 * cross G Uᶜ u + 6 * bonus G U u + 15 * ((N G u ∩ U).card * unit G U u) +
      12 * cross G Uᶜ u ≤
      408 + 12 * ((links G U u).card - 8) + 24 * ((N G u ∩ U).card * (13 - (N G u).card)) +
      12 * (sends G U u).card + 6 * revenue G U u + 15 * helpers G U u := by
  obtain ⟨hd,hl,hb,hk,_⟩ := reg u hu
  have rev : 8 * cross G Uᶜ u ≤ revenue G U u := by
    refine (Nat.mul_le_mul_right _ (show 8 ≤ (N G u ∩ U).card by omega)).trans ?_
    have e := sum_le_sum (s := N G u ∩ U) (f := fun _ => cross G Uᶜ u)
      (g := fun x => if 12 ≤ (N G x).card then triangleDegree G u - 8 else 0) (by
        intro x hx
        rw [if_pos (show 12 ≤ (N G x).card by rw [(reg x (mem_inter.mp hx).2).1]; omega)]
        exact cross_bound75 G D hu)
    rw [sum_const,smul_eq_mul] at e
    exact e
  have high := high_budget75 G D hu (by omega)
  have cap := send_cap74 G D u
  rw [hd,hl] at cap
  have gc := gap_card G U u
  have sp := split_degree G U u
  have sub := card_le_card (received_sub G U u)
  have he := active_empty G D hd
  have tax : taxes G U u = 0 := by
    unfold taxes
    simp [show ¬2 ≤ bareCore G U u by omega]
  rw [tax,hd,hl]
  unfold unit short14 fee
  split_ifs <;> omega

end Every
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.Every.budget
#print axioms E151Next.Frontier14.Slope.Every.regular_payment
