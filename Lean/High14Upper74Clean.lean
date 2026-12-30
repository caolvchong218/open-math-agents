import High14Upper74Pay26
import High14LowerFull
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Joint

private lemma clean_payment (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card ≤ 26)
    (J : Joined G U) (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) {u : Fin n} (hu : u ∈ U) :
    2 * gross G U u + 2 * (received G U u).card + 3 * cross G Uᶜ u + bonus G U u ≤
      68 + 4 * ((N G u ∩ U).card * (13 - (N G u).card)) + 2 * (sends G U u).card + revenue G U u := by
  have rin := received_le G D u
  rw [joined_zero G J hu,zero_mul] at rin
  rw [Nat.eq_zero_of_le_zero rin]
  have rev := Slope26.four_revenue G D hn hm hu
  by_cases hi : 12 ≤ (N G u).card
  · have h := high_budget75 G D hu hi
    omega
  have b : bonus G U u = 0 := by unfold bonus; rw [if_neg hi]
  have h := low_budget G D point hu
  have k := inner_eight G D.core hu
  have sub := card_le_card (show N G u ∩ U ⊆ N G u from inter_subset_left)
  have dlow : 8 ≤ (N G u).card := k.trans sub
  have dup : (N G u).card ≤ 11 := by omega
  interval_cases (N G u).card <;> norm_num at * <;> omega

theorem clean_budget (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 20) (J : Joined G U)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) :
    2 * (∑ z ∈ Uᶜ, (2*((13 - (N G z).card)*(N G z ∩ U).card) +
      spill G U z + contacts G U z)) + 5 * (∑ z ∈ Uᶜ, cross G U z) ≤
      400 + 2 * (∑ z ∈ Uᶜ, (received G U z).card) := by
  have hi := sum_le_sum (s := U) fun _ hu => clean_payment G D hn (by omega) J point hu
  unfold gross at hi
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at hi ⊢
  have sf := sf_flip14 G U
  have rev := bonus_sum G U
  have cross := cross_flip14 G U
  have spill := spill_eq G U
  have inc := income_balance75 G U
  have eq : (∑ z ∈ Uᶜ, (13 - (N G z).card)*(N G z ∩ U).card) =
      ∑ z ∈ Uᶜ, (N G z ∩ U).card*(13 - (N G z).card) :=
    sum_congr rfl (fun z _ => Nat.mul_comm _ _)
  omega

end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.clean_budget
