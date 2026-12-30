import High14Upper74Pay
import High14Upper74Columns
import High14BranchSlack

namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

open E151Next.Outside.Joint

lemma tax_flip74 (U : Finset (Fin n)) :
    (∑ z ∈ Uᶜ, ∑ h ∈ N G z ∩ U, tax74 (bareCore G U h)) =
      ∑ u ∈ U, (N G u ∩ Uᶜ).card * tax74 (bareCore G U u) := by
  rw [reverse_edges G Uᶜ U (fun _ h => tax74 (bareCore G U h))]
  simp only [sum_const,smul_eq_mul]

lemma fees_split74 (U : Finset (Fin n)) :
    (∑ u ∈ U, ∑ v ∈ received G U u, fee74 G U u v) +
    (∑ z ∈ Uᶜ, ∑ u ∈ received G U z, fee74 G U z u) = ∑ u ∈ U, perSource G U u := by
  rw [sum_add_sum_compl,fee_flip]

def Budget74 (U : Finset (Fin n)) : Prop :=
  (∑ z ∈ Uᶜ, weight74 G U z) + 42 * (∑ u ∈ U, short14 G U u) ≤
    126 * U.card + 12 * (∑ z ∈ Uᶜ, (received G U z).card)

set_option maxHeartbeats 1600000 in
theorem budget74 (D : Frontier14.Data G U) (hn : n = 74) (hubs : Hubs74 G U)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) :
    Budget74 G U := by
  have hi := sum_le_sum (s := U) fun _ hu => payment74 G D hn hubs point hu
  unfold gross at hi
  unfold Budget74 weight74 extra74
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at hi ⊢
  have sf := sf_flip14 G U
  have rev := bonus_sum G U
  have cross := cross_flip14 G U
  have ext := NearFlow.cross_diff G U
  have spill := spill_eq G U
  have inc := income_balance75 G U
  have fee := fees_split74 G U
  have tax := tax_flip74 G U
  omega

theorem upper44 (D : Frontier14.Data G U) (hn : n = 74) (cash : Budget74 G U) :
    U.card ≤ 44 := by
  have rows := sum_le_sum (s := Uᶜ) fun z hz =>
    weak74 G D (mem_compl.mp hz) (fun hd => (near74_pre G D (mem_compl.mp hz) hd).1)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at rows
  have cut := cut_short14 G D
  have q : (Uᶜ).card + U.card = n := by simp
  unfold Budget74 at cash
  omega

theorem upper26 (D : Frontier14.Data G U) (hn : n = 74) (cash : Budget74 G U)
    (two : ∀ z ∉ U, (N G z).card = 12 → (N G z ∩ U).card = 2 →
      12 * (received G U z).card ≤ 12 + extra74 G U z)
    (three : ∀ z ∉ U, (N G z).card = 12 → (N G z ∩ U).card = 3 →
      12 * (received G U z).card + 6 ≤ extra74 G U z) :
    U.card ≤ 26 := by
  have hm := upper44 G D hn cash
  have near (z : Fin n) (hz : z ∉ U) (hd : (N G z).card = 12) :
      12 * (received G U z).card + 18 * (N G z ∩ U).card ≤ 48 + extra74 G U z := by
    have cap := (card_le_card (received_sub G U z)).trans (active_one G D hd)
    have h := near74_pre G D hz hd
    have n := two z hz hd
    have t := three z hz hd
    omega
  have rows := sum_le_sum (s := Uᶜ) fun z hz =>
    col74 G D (mem_compl.mp hz) hm (near z (mem_compl.mp hz))
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at rows
  have cut := cut_short14 G D
  have q : (Uᶜ).card + U.card = n := by simp
  unfold Budget74 at cash
  omega

end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.budget74
#print axioms E151Next.Frontier14.Slope.upper44
#print axioms E151Next.Frontier14.Slope.upper26
