import High14LowerShort
namespace E151Next.Frontier14.Slope.Patch.Narrow
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside E151Next.Outside.Joint
open E151Next.Outside.Counting E151Next.Outside.Labels
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


private lemma sum_even (A : Finset (Fin n)) :
    ∃ m : ℕ, (∑ x ∈ A, (N G x ∩ A).card) = 2*m := by
  let D : SimpleGraph (Fin n) := {
    Adj := fun x y => x ∈ A ∧ y ∈ A ∧ G.Adj x y
    symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
    loopless := ⟨fun _ h => h.2.2.ne rfl⟩ }
  have e (x : Fin n) (hx : x ∈ A) : (N G x ∩ A).card = D.degree x := by
    rw [← D.card_neighborFinset_eq_degree]
    congr 1
    ext y
    simp [D,hx,memN,and_comm]
  refine ⟨D.edgeFinset.card,?_⟩
  rw [sum_congr rfl e,← D.sum_degrees_eq_twice_card_edges]
  apply sum_subset (subset_univ _)
  intro x _ hx
  rw [← D.card_neighborFinset_eq_degree]
  apply card_eq_zero.mpr
  ext y
  simp [D,hx]

theorem exact_profile (D : Frontier14.Data G U) (hn : n = 74)
    (hm : U.card = 21)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u)
    (W : NearFlow.Witness22 G U) (four : (∑ u ∈ U, bareCore G U u) = 4) :
    (∀ u ∈ U, (N G u ∩ U).card = 8 + bareCore G U u ∧ (links G U u).card = 8) ∧
      (∑ u ∈ U, (13 - (N G u).card)) ≤ 1 := by
  have small := short_five G D hn hm lower point W four
  have eq (u : Fin n) (hu : u ∈ U) :
      (N G u ∩ U).card + (13 - (N G u).card) = 8 + short14 G U u := by
    have p := outside_five G (fun x => Nat.le_of_lt_succ (D.degree x)) D.core hu
    have := split_degree G U u
    have := D.degree u
    omega
  have low (u : Fin n) (hu : u ∈ U) : 8 + bareCore G U u ≤ (N G u ∩ U).card := by
    have k := inner_eight G D.core hu
    by_cases zero : bareCore G U u = 0
    · omega
    obtain ⟨v,vm⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
    obtain ⟨mv,br⟩ := mem_filter.mp vm
    have parity := partner_inner G D hn hm.le hu (mem_inter.mp mv).2 br
    have cap := match_cap G D hn hm.le hu
    omega
  obtain ⟨m,me⟩ := sum_even G U
  have total := sum_congr (s₁ := U) rfl eq
  have lo := sum_le_sum (s := U) low
  simp only [sum_add_distrib,sum_const,smul_eq_mul,hm,four] at total lo
  refine ⟨?_,by omega⟩
  intro u hu
  have k : (N G u ∩ U).card = 8 + bareCore G U u := by
    have guess := low u hu
    by_contra! miss
    have lt : (∑ x ∈ U, (8 + bareCore G U x)) < ∑ x ∈ U, (N G x ∩ U).card :=
      sum_lt_sum low ⟨u,hu,by omega⟩
    rw [sum_add_distrib,sum_const,smul_eq_mul,hm,four] at lt
    omega
  refine ⟨k,?_⟩
  by_cases zero : bareCore G U u = 0
  · have le := gap_card G U u
    have := D.core.eight u hu
    omega
  obtain ⟨v,vm⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
  obtain ⟨mv,br⟩ := mem_filter.mp vm
  exact (partner_inner G D hn hm.le hu (mem_inter.mp mv).2 br).2.1

end E151Next.Frontier14.Slope.Patch.Narrow
#print axioms E151Next.Frontier14.Slope.Patch.Narrow.exact_profile
