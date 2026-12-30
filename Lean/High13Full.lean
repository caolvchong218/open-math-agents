import High13Low
import High13Near
import High13SwapWeak
import High13Reverse

namespace E151Next
open SimpleGraph Finset E151Bounded OMA.R_Erdos151_erdos_151_R3
open scoped Classical

theorem high13_full_61 {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}
    (hn : 61 ≤ n) (he : Erdos151.H n = 13)
    (fail : ¬ G.cliqueTransversalNumber ≤ n - Erdos151.H n)
    (diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w)
    (K : CoreData G U) (strong : ∀ u ∈ U, 20 ≤ linkSum G u) :
    ∃ u ∈ U, (N G u).card = 12 := by
  have deg (v : Fin n) : (N G v).card ≤ 12 := by
    have h : (N G v).card < Erdos151.H n :=
      lt_of_not_ge (fun h => fail (neighborhood_bound G v h))
    omega
  have bad : ¬ G.cliqueTransversalNumber ≤ n - 13 := by rwa [← he]
  by_contra no
  have small (v : Fin n) (hv : v ∈ U) : (N G v).card ≤ 11 := by
    have h : (N G v).card ≠ 12 := fun e => no ⟨v,hv,e⟩
    have := deg v
    omega
  obtain ⟨u,hu,hd,hs⟩ := high13_low_eleven G hn he fail diam K strong small
  exact HighSwap.near_impossible G hn bad diam deg K hu hd (strong u hu) hs
    (fun _ hx => HighSwap.weak_price_column G (d := 11) bad hd hx)

theorem high13_range_64 {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}
    (hn : 61 ≤ n) (he : Erdos151.H n = 13)
    (fail : ¬ G.cliqueTransversalNumber ≤ n - Erdos151.H n)
    (diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w)
    (K : CoreData G U) (strong : ∀ u ∈ U, 20 ≤ linkSum G u) : n ≤ 64 := by
  have deg (v : Fin n) : (N G v).card < 12 + 1 := by
    change _ < 13
    rw [← he]
    exact lt_of_not_ge (fun h => fail (neighborhood_bound G v h))
  have bad : ¬ G.cliqueTransversalNumber ≤ n - (12 + 1) := by simpa only [he] using fail
  have full := high13_full_61 G hn he fail diam K strong
  have choose := ReverseSingles.exists_low G 12 K
  have few : ∃ u ∈ U, (N G u).card = 12 ∧
      (singles G u).card ≤ 12 - 8 + 2 * (∑ x ∈ N G u, (12 - (N G x).card)) := by
    apply choose _ deg full
    intro u v C cover
    change _ < 13
    rw [← he]
    by_contra! large
    exact fail ((union_of_two_neighbors G u v C cover).trans (Nat.sub_le_sub_left large _))
  obtain ⟨u,hu,hd,hfew⟩ := few
  have h1 := HighSwap.four_count G (d := 12) bad K hd
  have h2 := strong u hu
  have h3 := K.eight u hu
  have hi : (∑ x ∈ N G u, (N G x).card) + (∑ x ∈ N G u, (12 - (N G x).card)) = 144 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _x ∈ N G u, 12 := sum_congr rfl fun x _ => Nat.add_sub_of_le (Nat.le_of_lt_succ (deg x))
      _ = 144 := by simp [hd]
  omega

end E151Next
#print axioms E151Next.high13_full_61
#print axioms E151Next.high13_range_64
