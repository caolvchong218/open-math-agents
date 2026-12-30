import HighSwapPrice
import HighSwapCount

namespace E151Next.HighSwap

open SimpleGraph Finset E151Bounded
open scoped Classical

variable {n d : ℕ} (G : SimpleGraph (Fin n))

/-- Sum the outside-vertex prices, then bound them by pivot capacity
in the opposite order. -/
theorem four_units (bad : ¬ G.cliqueTransversalNumber ≤ n - (d + 1))
    {u : Fin n} (hd : (N G u).card = d) :
    4 * (outer G u).card ≤ (∑ y ∈ outer G u, c G u y) +
      (∑ y ∈ outer G u, ((N G u).filter (Bare G y)).card) + d + (singles G u).card := by
  have rows := sum_le_sum (s := outer G u) (fun _ hy => price_row G bad hd hy)
  have hf : (outer G u).filter (· ∈ singles G u) = singles G u := by
    ext y
    refine mem_filter.trans ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1,(mem_filter.mp h).2.2.1⟩
  simp only [sum_add_distrib,← mul_sum,← sum_filter,hf,sum_const,smul_eq_mul] at rows
  have cols : (∑ y ∈ outer G u, ∑ x ∈ N G u, price G u y x) ≤ d * 2 := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _x ∈ N G u, 2 := sum_le_sum fun _ hx => price_column G bad hd hx
      _ = d * 2 := by simp [hd]
  omega

/-- The strengthened local tradeoff between order, missing degrees,
triangle incidences and singly reached outside vertices. -/
theorem four_count (bad : ¬ G.cliqueTransversalNumber ≤ n - (d+1))
    {U : Finset (Fin n)} (K : CoreData G U) {u : Fin n} (hd : (N G u).card = d) :
    4 * (n - 1 - d) + linkSum G u + 7 * (links G U u).card + d ≤
      2 * (∑ x ∈ N G u, (N G x).card) + (singles G u).card := by
  have sz : (outer G u).card + (N G u).card + 1 = n := by
    have := outside_size G u (mem_univ u)
    rw [card_univ,Fintype.card_fin] at this
    exact this
  have h1 := four_units G bad hd
  have h2 := outside_walks G u
  have h3 := bare_capacity G K u
  omega

/-- A full-degree core vertex with few single paths bounds the order.
For d = 11 this gives n ≤ 52. -/
theorem four_order_bound (bad : ¬ G.cliqueTransversalNumber ≤ n - (d+1))
    (deg : ∀ v, (N G v).card ≤ d) {U : Finset (Fin n)} (K : CoreData G U)
    {u : Fin n} (hu : u ∈ U) (hd : (N G u).card = d) (hs : 20 ≤ linkSum G u)
    (low : (singles G u).card ≤ 2*(d-8) + (∑ x ∈ N G u, (d - (N G x).card))) :
    4 * (n - 1 - d) + 76 + d ≤ 2 * (d*d) + 2*(d-8) := by
  have h := four_count G bad K hd
  have eight := K.eight u hu
  have hi : (∑ x ∈ N G u, (N G x).card) + (∑ x ∈ N G u, (d - (N G x).card)) = d*d := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _x ∈ N G u, d := sum_congr rfl fun x _ => Nat.add_sub_of_le (deg x)
      _ = d*d := by simp [hd]
  omega

end E151Next.HighSwap

#print axioms E151Next.HighSwap.four_order_bound
