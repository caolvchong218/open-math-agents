import High14UpperPay
import High14Upper

namespace E151Next.Frontier14
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

open E151Next.Outside.Joint

lemma cross_flip14 (U : Finset (Fin n)) :
    (∑ z ∈ Uᶜ, cross G U z) = ∑ v ∈ U, cross G Uᶜ v := by
  unfold cross
  simp only [card_filter]
  rw [reverse_edges G Uᶜ U (fun z v => if ¬ Bare G z v then 1 else 0)]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro z _
  have eq : Bare G z v ↔ Bare G v z := ⟨bare_reverse G,bare_reverse G⟩
  simp only [eq]

lemma cut14 (D : Frontier14.Data G U) :
    (∑ z ∈ Uᶜ, (N G z ∩ U).card) + (∑ u ∈ U, (5 - (N G u ∩ Uᶜ).card)) = 5*U.card := by
  have eq (u : Fin n) (hu : u ∈ U) : (N G u ∩ Uᶜ).card + (5 - (N G u ∩ Uᶜ).card) = 5 := by
    have h := split_degree G U u
    have h' := inner_eight G D.core hu
    have d := D.degree u
    omega
  have h := sum_congr (s₁ := U) rfl eq
  rw [sum_add_distrib,sum_const,smul_eq_mul] at h
  have flip := reverse_edges G U Uᶜ (fun _ _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at flip
  omega

lemma sf_flip14 (U : Finset (Fin n)) :
    (∑ u ∈ U, shortfall G u) =
      (∑ u ∈ U, (N G u ∩ U).card * (13 - (N G u).card)) +
      ∑ z ∈ Uᶜ, (N G z ∩ U).card * (13 - (N G z).card) := by
  have flip := reverse_edges G U univ (fun _ z => 13 - (N G z).card)
  simp only [inter_univ,sum_const,smul_eq_mul] at flip
  rw [sum_add_sum_compl]
  exact flip

lemma surcharge_flip14 (U : Finset (Fin n)) :
    (∑ z ∈ Uᶜ, ∑ h ∈ N G z ∩ U, surcharge G U h) =
      ∑ u ∈ U, (N G u ∩ Uᶜ).card * surcharge G U u := by
  rw [reverse_edges G Uᶜ U (fun _ h => surcharge G U h)]
  simp only [sum_const,smul_eq_mul]

lemma income_balance14 (U : Finset (Fin n)) :
    (∑ u ∈ U, (received G U u).card) + (∑ z ∈ Uᶜ, (received G U z).card) =
      ∑ u ∈ U, (sends G U u).card := by rw [sum_add_sum_compl,sends_eq]

lemma fee_balance14 (U : Finset (Fin n)) :
    (∑ u ∈ U, fees G U u) + (∑ z ∈ Uᶜ, fees G U z) = ∑ u ∈ U, own G U u := by
  rw [sum_add_sum_compl,fees_eq]

set_option maxHeartbeats 1500000 in
theorem small_core76 (D : Frontier14.Data G U) (hn : n = 76)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) : U.card ≤ 15 := by
  have hi := sum_le_sum (s := U) fun _ hu => payment G D point hu
  have out := sum_le_sum (s := Uᶜ) fun _ hz => outside_budget G D (mem_compl.mp hz)
  unfold gross at hi
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at hi out
  rw [show 330 - 4*n = 26 by omega] at hi
  have cut := cut14 G D
  have sf := sf_flip14 G U
  have cross := cross_flip14 G U
  have ext := NearFlow.cross_diff G U
  have spill := spill_eq G U
  have inc := income_balance14 G U
  have fee := fee_balance14 G U
  have tax := surcharge_flip14 G U
  have rest : (Uᶜ).card + U.card = n := by simp
  omega

end E151Next.Frontier14

namespace E151Next
open SimpleGraph

/-- At order 76 the exterior account permits at most fifteen vertices
in the support, while the two-star argument requires at least sixteen. -/
theorem order76 {n : ℕ} (hn : n = 76) (hs : Erdos151.H n ≤ 14)
    (G : SimpleGraph (Fin n)) : G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  by_contra counter
  obtain ⟨_,_,he⟩ := upper14 hs G counter
  obtain ⟨F,U,D,lower,point,E,sub,no,minimal,inside,out⟩ := necessary14_profile he G counter
  have lo := minimal_order F E U sub no minimal inside out
  have hi := Frontier14.small_core76 F D hn lower point
  omega

theorem upper14_75 {n : ℕ} (hs : Erdos151.H n ≤ 14) (G : SimpleGraph (Fin n))
    (counter : ¬ G.cliqueTransversalNumber ≤ n - Erdos151.H n) :
    67 ≤ n ∧ n ≤ 75 ∧ Erdos151.H n = 14 := by
  obtain ⟨lo,hi,he⟩ := upper14 hs G counter
  exact ⟨lo,by by_contra! big; exact counter (order76 (by omega) hs G),he⟩

end E151Next
#print axioms E151Next.order76
#print axioms E151Next.upper14_75
