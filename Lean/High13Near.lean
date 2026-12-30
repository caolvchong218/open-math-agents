import High13Free
import High13SwapRow

namespace E151Next.HighSwap
open SimpleGraph Finset E151Bounded OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n d : ℕ} (G : SimpleGraph (Fin n))

/-- One unit below full degree. The slack for adding a free vertex
is bounded by Sperner, and the other vertices pay their usual prices. -/
theorem near_units (bad : ¬ G.cliqueTransversalNumber ≤ n - (d + 2))
    (diam : ∀ v w, v ≠ w → ¬ G.Adj v w → ∃ x, G.Adj v x ∧ G.Adj w x)
    {u : Fin n} (hd : (N G u).card = d)
    (col : ∀ x ∈ N G u, (∑ y ∈ outer G u, price G u y x) ≤ 5) :
    8 * (outer G u).card ≤ 2 * (∑ y ∈ outer G u, c G u y) +
      2 * (∑ y ∈ outer G u, ((N G u).filter (Bare G y)).card) + 5*d +
      2 * (singles G u).card + 12 := by
  have row (y : Fin n) (hy : y ∈ outer G u) :
      8 ≤ 2 * c G u y + 2 * ((N G u).filter (Bare G y)).card +
      (∑ x ∈ N G u, price G u y x) + (if y ∈ singles G u then 2 else 0) +
      (if y ∈ freeSet G u then 2 * (4 - c G u y) else 0) := by
    by_cases free : y ∈ freeSet G u
    · rw [if_pos free]
      omega
    have live : ∃ q, G.IsBigMaximalClique q ∧ q ⊆ insert y (N G u) :=
      not_not.mp (fun h => free (mem_filter.mpr ⟨hy,h⟩))
    exact le_trans (live_price_row G hy live) (Nat.le_add_right _ _)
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

theorem near_impossible (hn : 61 ≤ n)
    (bad : ¬ G.cliqueTransversalNumber ≤ n - 13)
    (diam : ∀ v w, v ≠ w → ¬ G.Adj v w → ∃ x, G.Adj v x ∧ G.Adj w x)
    (deg : ∀ v, (N G v).card ≤ 12) {U : Finset (Fin n)} (K : CoreData G U)
    {u : Fin n} (hu : u ∈ U) (hd : (N G u).card = 11) (hs : 20 ≤ linkSum G u)
    (low : (singles G u).card + 5 ≤ 2 * (∑ x ∈ N G u, (12 - (N G x).card)))
    (col : ∀ x ∈ N G u, (∑ y ∈ outer G u, price G u y x) ≤ 5) : False := by
  have h1 := near_units G (d := 11) bad diam hd col
  have h2 := outside_walks G u
  have h3 := bare_capacity G K u
  have h4 := K.eight u hu
  have sz : (outer G u).card + (N G u).card + 1 = n := by
    have := outside_size G u (mem_univ u)
    rw [card_univ,Fintype.card_fin] at this
    exact this
  have hi : (∑ x ∈ N G u, (N G x).card) + (∑ x ∈ N G u, (12 - (N G x).card)) = 132 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _x ∈ N G u, 12 := sum_congr rfl fun x _ => Nat.add_sub_of_le (deg x)
      _ = 132 := by simp [hd]
  omega

end E151Next.HighSwap
#print axioms E151Next.HighSwap.near_impossible
