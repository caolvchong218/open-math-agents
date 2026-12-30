import High14Upper75Pay
import High14Upper76
import High14LowerThree

namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

open E151Next.Outside.Joint

lemma income_balance75 (U : Finset (Fin n)) :
    (∑ u ∈ U, (received G U u).card) + (∑ z ∈ Uᶜ, (received G U z).card) =
      ∑ u ∈ U, (sends G U u).card := by rw [sum_add_sum_compl,sends_eq]

lemma fee_balance75 (U : Finset (Fin n)) :
    (∑ u ∈ U, fees G U u) + (∑ z ∈ Uᶜ, fees G U z) = ∑ u ∈ U, own G U u := by
  rw [sum_add_sum_compl,fees_eq]


lemma surcharge_flip75 (U : Finset (Fin n)) :
    (∑ z ∈ Uᶜ, ∑ h ∈ N G z ∩ U, (4 * bareCore G U h - 5)) =
      ∑ u ∈ U, (N G u ∩ Uᶜ).card * (4 * bareCore G U u - 5) := by
  rw [reverse_edges G Uᶜ U (fun _ h => (4 * bareCore G U h - 5))]
  simp only [sum_const,smul_eq_mul]

noncomputable def oneLabel (U : Finset (Fin n)) (z : Fin n) :=
  ((N G z ∩ U).filter fun h => bareCore G U h = 1).card

lemma labels_flip75 (U : Finset (Fin n)) :
    (∑ z ∈ Uᶜ, oneLabel G U z) =
      ∑ u ∈ U, (N G u ∩ Uᶜ).card * (if bareCore G U u = 1 then 1 else 0) := by
  unfold oneLabel
  simp only [card_filter]
  rw [reverse_edges G Uᶜ U (fun _ h => if bareCore G U h = 1 then 1 else 0)]
  simp only [sum_const,smul_eq_mul]

set_option maxHeartbeats 1800000 in
theorem budget75plus (D : Frontier14.Data G U) (hn : n = 75)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) :
    (∑ z ∈ Uᶜ, cost G U z) + 120 * (∑ u ∈ U, short14 G U u) + 8 * (∑ z ∈ Uᶜ, oneLabel G U z) ≤
      288 * U.card + 48 * (∑ z ∈ Uᶜ, (received G U z).card) := by
  have hi := sum_le_sum (s := U) fun _ hu => payment75 G D hn point hu
  unfold gross at hi
  unfold cost
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at hi ⊢
  have sf := sf_flip14 G U
  have rev := bonus_sum G U
  have cross := cross_flip14 G U
  have ext := NearFlow.cross_diff G U
  have spill := spill_eq G U
  have inc := income_balance75 G U
  have fee := fee_balance75 G U
  have tax := surcharge_flip75 G U
  have lev := labels_flip75 G U
  omega

theorem budget75 (D : Frontier14.Data G U) (hn : n = 75)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) :
    (∑ z ∈ Uᶜ, cost G U z) + 120 * (∑ u ∈ U, short14 G U u) ≤
      288 * U.card + 48 * (∑ z ∈ Uᶜ, (received G U z).card) := by
  have h := budget75plus G D hn lower point
  omega

theorem column75 (D : Frontier14.Data G U) {z : Fin n} (hz : z ∉ U)
    (one : (N G z).card = 12 →
      48*(received G U z).card +24*(N G z ∩ U).card ≤
        120 + 48*spill G U z + 120*cross G U z + 48*(contacts G U z - cross G U z) +
        fees G U z + 12*(∑ h ∈ N G z ∩ U, (4*bareCore G U h-5)) + 8 * oneLabel G U z) :
    48*(received G U z).card + 120*(N G z ∩ U).card ≤ 120 + cost G U z + 8 * oneLabel G U z := by
  have m := D.degree z
  by_cases full : (N G z).card = 13
  · exact (full_cost G D hz full).trans (Nat.le_add_right _ _)
  by_cases near : (N G z).card = 12
  · have h := one near
    unfold cost
    rw [near]
    omega
  by_cases two : (N G z).card = 11
  · exact (two_cost G D two).trans (Nat.le_add_right _ _)
  by_cases th : (N G z).card = 10
  · have h := three G D hz th
    have s := card_le_card (received_sub G U z)
    unfold cost
    rw [th]
    omega
  exact (low_cost G D (by omega)).trans (Nat.le_add_right _ _)

theorem upper_weak75 (D : Frontier14.Data G U) (hn : n = 75)
    (cash : (∑ z ∈ Uᶜ, cost G U z) + 120 * (∑ u ∈ U, short14 G U u) ≤
      288 * U.card + 48 * (∑ z ∈ Uᶜ, (received G U z).card))
    : U.card ≤ 25 := by
  have col (z : Fin n) (hz : z ∈ Uᶜ) :
      48*(received G U z).card + 96*(N G z ∩ U).card ≤ 96 + cost G U z := by
    have have1 : (N G z ∩ U).card = 0 → (received G U z).card = 0 := by
      intro e
      have b : bareCore G U z ≤ (N G z ∩ U).card := card_le_card (filter_subset _ _)
      have h := received_le G D z
      rw [show bareCore G U z = 0 by omega,zero_mul] at h
      omega
    by_cases zero : (N G z ∩ U).card = 0
    · omega
    have zo := mem_compl.mp hz
    have m := D.degree z
    by_cases full : (N G z).card = 13
    · have h := full_cost G D zo full
      omega
    by_cases near : (N G z).card = 12
    · have h := (card_le_card (received_sub G U z)).trans (active_one G D near)
      unfold cost
      rw [near]
      omega
    by_cases two : (N G z).card = 11
    · have h := two_cost G D two
      omega
    by_cases th : (N G z).card = 10
    · have h := three G D zo th
      have le := card_le_card (received_sub G U z)
      unfold cost
      rw [th]
      omega
    have h := low_cost G D (z := z) (by omega)
    omega
  have out := sum_le_sum (s := Uᶜ) col
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at out
  have cut := cut_short14 G D
  have rest : (Uᶜ).card + U.card = n := by simp
  omega

theorem upper_twenty (D : Frontier14.Data G U) (hn : n = 75)
    (cash : (∑ z ∈ Uᶜ, cost G U z) + 120 * (∑ u ∈ U, short14 G U u) + 8 * (∑ z ∈ Uᶜ, oneLabel G U z) ≤
      288 * U.card + 48 * (∑ z ∈ Uᶜ, (received G U z).card))
    (one : ∀ z ∉ U, (N G z).card = 12 →
      48*(received G U z).card +24*(N G z ∩ U).card ≤
        120 + 48*spill G U z + 120*cross G U z + 48*(contacts G U z - cross G U z) +
        fees G U z + 12*(∑ h ∈ N G z ∩ U, (4*bareCore G U h-5)) + 8 * oneLabel G U z) :
    U.card ≤ 20 := by
  have out := sum_le_sum (s := Uᶜ) fun z hz =>
    column75 G D (mem_compl.mp hz) (one z (mem_compl.mp hz))
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at out
  have cut := cut_short14 G D
  have rest : (Uᶜ).card + U.card = n := by simp
  omega

end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.budget75
#print axioms E151Next.Frontier14.Slope.upper_twenty
