import High14Upper74AidPay
import High14Upper74Column26
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Joint
namespace Slope26

def Relief (U : Finset (Fin n)) (z : Fin n) : Prop :=
  (extra74 G U z ≤ 6 →
    2 ≤ (U.filter fun x => relay G U z x ∧ 12 ≤ (N G x ∩ U).card).card) ∧
  (extra74 G U z ≤ 9 →
    ∃ x ∈ U, relay G U z x ∧ (12 ≤ (N G x ∩ U).card ∨ liable G U x))

private lemma rebate (D : Frontier14.Data G U) (W : NearFlow.Witness22 G U)
    {z : Fin n} (hz : z ∉ U) (hm : U.card = 26)
    (aux : (N G z).card = 12 → (N G z ∩ U).card = 3 →
      (received G U z).card = 0 → Relief G U z) :
    51 * (received G U z).card + 192 * (N G z ∩ U).card ≤
      246 + 4 * weight74 G U z + 24 * cross G U z + reliefIn G U z := by
  by_cases zero : (N G z).card = 12 → (N G z ∩ U).card = 3 →
      (received G U z).card = 0 → 11 ≤ extra74 G U z
  · exact (column G D W hz hm.le zero).trans (Nat.le_add_right _ _)
  push Not at zero
  obtain ⟨hd,ht,hs,cheap⟩ := zero
  have base := empty74 G D hz hd ht hs
  have mult : 3 ∣ extra74 G U z := by
    have ts : 3 ∣ ∑ h ∈ N G z ∩ U, tax74 (bareCore G U h) := by
      apply dvd_sum
      intro h _
      unfold tax74
      split <;> omega
    unfold extra74
    rw [card_eq_zero.mp hs,sum_empty]
    omega
  have info := aux hd ht hs
  unfold weight74
  rw [hd]
  by_cases six : extra74 G U z ≤ 6
  · let A := U.filter fun x => relay G U z x ∧ 12 ≤ (N G x ∩ U).card
    have size : 2 ≤ A.card := info.1 six
    have amount : (∑ _x ∈ A, (9 : ℕ)) ≤ reliefIn G U z := by
      unfold reliefIn
      refine (sum_le_sum ?_).trans (sum_le_sum_of_subset (show A ⊆ U from filter_subset _ _))
      intro x hx
      obtain ⟨_,r,hi⟩ := mem_filter.mp hx
      simp [r,reliefFee,hi]
    rw [sum_const,smul_eq_mul] at amount
    omega
  obtain ⟨x,hx,r,hi⟩ := info.2 (by omega)
  have amount : 6 ≤ reliefIn G U z := by
    unfold reliefIn
    refine le_trans ?_ (single_le_sum (f := fun x => if relay G U z x then reliefFee G U x else 0)
      (fun _ _ => Nat.zero_le _) hx)
    rw [if_pos r]
    unfold reliefFee
    split_ifs <;> first | decide | tauto
  omega

set_option maxHeartbeats 1800000 in
theorem cash (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 26)
    (hubs : Hubs74 G U)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) :
    4 * (∑ z ∈ Uᶜ, weight74 G U z) + 24 * (∑ z ∈ Uᶜ, cross G U z) +
      (∑ z ∈ Uᶜ, reliefIn G U z) + 192 * (∑ u ∈ U, short14 G U u) ≤
      504 * U.card + 51 * (∑ z ∈ Uᶜ, (received G U z).card) := by
  have hi := sum_le_sum (s := U) fun _ hu => payment_rich G D hn hm hubs point hu
  unfold gross at hi
  unfold weight74 extra74
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at hi ⊢
  have aid := relief_sum G U
  have sf := sf_flip14 G U
  have rev := bonus_sum G U
  have cross := cross_flip14 G U
  have ext := NearFlow.cross_diff G U
  have spill := spill_eq G U
  have inc := income_balance75 G U
  have fee := fees_split74 G U
  have tax := tax_flip74 G U
  omega


theorem reject (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 26)
    (W : NearFlow.Witness22 G U)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u)
    (aux : ∀ z ∉ U, (N G z).card = 12 → (N G z ∩ U).card = 3 →
      (received G U z).card = 0 → Relief G U z) : False := by
  obtain ⟨E,sub,no,minimal,inside⟩ := W.minimal
  have bound := cash G D hn hm (hubs74 G D E sub no minimal inside) lower point
  have rows := sum_le_sum (s := Uᶜ) fun z hz =>
    rebate G D W (mem_compl.mp hz) hm (aux z (mem_compl.mp hz))
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at rows
  have cut := cut_short14 G D
  have q : (Uᶜ).card + U.card = n := by simp
  omega

end Slope26
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.Slope26.reject
