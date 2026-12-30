import High13SwapGlobalDefs

namespace E151Next.HighSwap
open SimpleGraph Finset E151Bounded OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n d : ℕ} (G : SimpleGraph (Fin n))

/-- One unit below full degree. The slack for adding a free vertex
is bounded by Sperner, and the other vertices pay their usual prices. -/
theorem near_overflow (bad : ¬ G.cliqueTransversalNumber ≤ n - (d + 2))
    (diam : ∀ v w, v ≠ w → ¬ G.Adj v w → ∃ x, G.Adj v x ∧ G.Adj w x)
    {u : Fin n} (hd : (N G u).card = d)
    (col : ∀ x ∈ N G u, (∑ y ∈ outer G u, price G u y x) ≤ 5) :
    8 * (outer G u).card +
      2 * (∑ y ∈ outer G u, (c G u y + ((N G u).filter (Bare G y)).card - 4)) ≤ 2 * (∑ y ∈ outer G u, c G u y) +
      2 * (∑ y ∈ outer G u, ((N G u).filter (Bare G y)).card) + 5*d +
      2 * (singles G u).card + 12 := by
  have row (y : Fin n) (hy : y ∈ outer G u) :
      8 + 2 * (c G u y + ((N G u).filter (Bare G y)).card - 4) ≤
        2 * c G u y + 2 * ((N G u).filter (Bare G y)).card +
      (∑ x ∈ N G u, price G u y x) + (if y ∈ singles G u then 2 else 0) +
      (if y ∈ freeSet G u then 2 * (4 - c G u y) else 0) := by
    by_cases free : y ∈ freeSet G u
    · rw [if_pos free]
      omega
    have live : ∃ q, G.IsBigMaximalClique q ∧ q ⊆ insert y (N G u) :=
      not_not.mp (fun h => free (mem_filter.mpr ⟨hy,h⟩))
    have := live_price_row G hy live
    omega
  have rows := sum_le_sum row
  have hf : (outer G u).filter (· ∈ singles G u) = singles G u := by
    ext y
    refine mem_filter.trans ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1,(mem_filter.mp h).2.2.1⟩
  have hg : (outer G u).filter (· ∈ freeSet G u) = freeSet G u := by
    ext y
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
  simp only [sum_add_distrib,← mul_sum,← sum_filter,hf,hg,sum_const,smul_eq_mul] at rows
  have cols : (∑ y ∈ outer G u, ∑ x ∈ N G u, price G u y x) ≤ d * 5 := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _x ∈ N G u, 5 := sum_le_sum col
      _ = d * 5 := by simp [hd]
  have loss := free_loss G bad diam hd
  omega


end E151Next.HighSwap

namespace E151Next.NearFlow
open SimpleGraph Finset E151Bounded OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

private lemma near_with_overflow (D : Data G U) {u : Fin n} (hd : (N G u).card = 11) :
    linkSum G u + 2 * shortfall G u + 7 * (links G U u).card + triangleLoss G U u +
      (∑ y ∈ outer G u, (c G u y + ((N G u).filter (Bare G y)).card - 4)) ≤
        71 + (singles G u).card + 4 * (63 - n) := by
  have h1 := near_overflow G (d := 11) D.fail D.diam hd
    (fun _ hx => weak_price_column G (d := 11) D.fail hd hx)
  have h2 := outside_walks G u
  have h3 := bare_identity G u
  have h4 := triangle_loss_eq G D.core u
  have sz : (outer G u).card + (N G u).card + 1 = n := by
    have := outside_size G u (mem_univ u)
    rw [card_univ,Fintype.card_fin] at this
    exact this
  have hi : (∑ x ∈ N G u, (N G x).card) + shortfall G u = 132 := by
    unfold shortfall
    rw [← sum_add_distrib]
    trans ∑ _x ∈ N G u, (12 : ℕ)
    · exact sum_congr rfl fun x _ => Nat.add_sub_of_le (Nat.lt_succ_iff.mp (D.degree x))
    simp [hd]
  omega

set_option maxHeartbeats 1500000 in
private lemma overflow_balance (D : Data G U) {u : Fin n} (hu : u ∈ U) :
    2 * (linkSum G u + inflow G U u) + penalty G U u +
      (if (N G u).card = 11 then
        2 * (∑ y ∈ outer G u, (c G u y + ((N G u).filter (Bare G y)).card - 4)) else 0) ≤
      48 + 8 * (63 - n) + 2 * outflow G U u := by
  by_cases hd : (N G u).card = 11
  · have splitDef : outerDef G U u + insideDef G U u = shortfall G u :=
      sum_sdiff (links_sub G U u)
    have aux := low_charge G (U := U) u
    obtain ⟨i1,i2⟩ := incoming G D u
    have h8 := D.core.eight u hu
    have hk := card_le_card (links_sub G U u)
    have ho := high_out G D hd (by decide)
    have ex := exceptional_general G (d := 11) D.fail u hd
    have need := near_with_overflow G D hd
    simp only [penalty,hd,le_refl,if_true,show ¬ (11:ℕ) = 12 by decide,if_false]
    omega
  rw [if_neg hd,add_zero]
  exact balance G D hu

/-- Preserve the surplus from every row at a degree-eleven source
before summing the costs over the core. -/
theorem overflow_cost (D : Data G U) (lower : 24 * U.card ≤ ∑ u ∈ U, linkSum G u) :
    (∑ u ∈ U, (cost G U u + if (N G u).card = 11 then
      2 * (∑ y ∈ outer G u, (c G u y + ((N G u).filter (Bare G y)).card - 4)) else 0)) ≤
        8 * (63 - n) * U.card := by
  have total : (∑ u ∈ U, inflow G U u) = ∑ u ∈ U, outflow G U u := by
    unfold inflow outflow
    rw [sum_comm]
  have h := sum_le_sum (s := U) (fun u hu => overflow_balance G D hu)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,total] at h
  rw [sum_add_distrib,cost_sum,Nat.mul_comm (8 * (63 - n))]
  rw [Nat.mul_left_comm U.card 8 (63 - n)]
  omega

end E151Next.NearFlow

#print axioms E151Next.NearFlow.overflow_cost
