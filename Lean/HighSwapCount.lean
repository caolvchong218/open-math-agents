import HighSwap

namespace E151Next.HighSwap

open SimpleGraph Finset E151Bounded
open scoped Classical

variable {n d : ℕ} (G : SimpleGraph (Fin n))

lemma outside_size (u : Fin n) {S : Finset (Fin n)} (hu : u ∈ S) :
    (S.filter (fun y => y ≠ u ∧ ¬ G.Adj u y)).card +
      (S.filter (G.Adj u)).card + 1 = S.card := by
  have eq : S.filter (fun y => y ≠ u ∧ ¬ G.Adj u y) =
      (S.filter (fun y => ¬ G.Adj u y)).erase u := by
    ext y
    simp [and_left_comm]
  rw [eq]
  have h := card_erase_add_one (show u ∈ S.filter (fun y => ¬ G.Adj u y) from
    mem_filter.mpr ⟨hu,G.irrefl⟩)
  have part := card_filter_add_card_filter_not (s := S) (G.Adj u)
  omega

lemma outside_walks (u : Fin n) :
    (∑ y ∈ outer G u, c G u y) + linkSum G u + (N G u).card =
      ∑ x ∈ N G u, (N G x).card := by
  rw [csum G u (outer G u)]
  unfold linkSum
  have hs : (N G u).card = ∑ _x ∈ N G u, (1 : ℕ) := by simp
  rw [hs,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  have xu := (memN G).mpr ((memN G).mp hx).symm
  have a : (outer G u).filter (G.Adj x) =
      (N G x).filter (fun y => y ≠ u ∧ ¬ G.Adj u y) := by
    ext y
    simp [outer,N,and_comm]
  have b : (N G u).filter (G.Adj x) = (N G x).filter (G.Adj u) := by
    ext y
    simp [N,and_comm]
  unfold c
  rw [a,b]
  exact outside_size G u xu

/-- Count the bare final edges in the opposite order. Each neighbour
already loses the edge to u, and a triangle neighbour in the core loses
at least seven further edges because it has eight active neighbours. -/
lemma bare_capacity {U : Finset (Fin n)} (K : CoreData G U) (u : Fin n) :
    (∑ y ∈ outer G u, ((N G u).filter (Bare G y)).card) + (N G u).card +
      7 * (links G U u).card ≤ ∑ x ∈ N G u, (N G x).card := by
  let f (x : Fin n) := ((outer G u).filter (fun y => Bare G y x)).card
  have swap : (∑ y ∈ outer G u, ((N G u).filter (Bare G y)).card) =
      ∑ x ∈ N G u, f x := by
    simp only [f,card_filter]
    rw [sum_comm]
  have each (x : Fin n) (hx : x ∈ N G u) :
      f x + 1 + (if x ∈ links G U u then 7 else 0) ≤ (N G x).card := by
    by_cases inside : x ∈ links G U u
    · rw [if_pos inside]
      have sub : (outer G u).filter (fun y => Bare G y x) ⊆ N G x \ links G U x := by
        intro y hy
        obtain ⟨_,yx,bare⟩ := mem_filter.mp hy
        refine mem_sdiff.mpr ⟨(memN G).mpr yx.symm,?_⟩
        intro link
        obtain ⟨z,hz,yz⟩ := (mem_filter.mp link).2
        exact bare z yz (mem_filter.mp hz).2
      have h : f x ≤ (N G x \ links G U x).card := card_le_card sub
      have incl := links_sub G U x
      rw [card_sdiff_of_subset incl] at h
      have := card_le_card incl
      have eight := K.eight x (links_core G U u inside)
      omega
    · rw [if_neg inside]
      have sub : (outer G u).filter (fun y => Bare G y x) ⊆ (N G x).erase u := by
        intro y hy
        obtain ⟨yo,yx,_⟩ := mem_filter.mp hy
        exact mem_erase.mpr ⟨(mem_filter.mp yo).2.1,(memN G).mpr yx.symm⟩
      have h : f x ≤ ((N G x).erase u).card := card_le_card sub
      have xu := (memN G).mpr ((memN G).mp hx).symm
      have := card_erase_add_one xu
      omega
  have hs := sum_le_sum each
  have hf : (N G u).filter (· ∈ links G U u) = links G U u := by
    ext y
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨links_sub G U u h,h⟩⟩
  simp only [sum_add_distrib,← sum_filter,hf,sum_const,smul_eq_mul,mul_one] at hs
  rw [swap,Nat.mul_comm 7]
  exact hs

/-- A weighted upper bound at any vertex of full degree d. The deficit
in the sum of the neighbouring degrees is retained with coefficient three. -/
theorem full_count (bad : ¬ G.cliqueTransversalNumber ≤ n - (d+1))
    {U : Finset (Fin n)} (K : CoreData G U) {u : Fin n} (hd : (N G u).card = d) :
    6 * (n - 1 - d) + 2 * linkSum G u + 7 * (links G U u).card ≤
      3 * ∑ x ∈ N G u, (N G x).card := by
  have sz : (outer G u).card + (N G u).card + 1 = n := by
    have := outside_size G u (mem_univ u)
    rw [card_univ,Fintype.card_fin] at this
    exact this
  have h1 := six_units G bad u hd
  have h2 := outside_walks G u
  have h3 := bare_capacity G K u
  omega

theorem full_order_bound (bad : ¬ G.cliqueTransversalNumber ≤ n - (d+1))
    (deg : ∀ v, (N G v).card ≤ d) {U : Finset (Fin n)} (K : CoreData G U)
    {u : Fin n} (hu : u ∈ U) (hd : (N G u).card = d) (hs : 20 ≤ linkSum G u) :
    6 * (n - 1 - d) + 96 ≤ 3 * (d*d) := by
  have h := full_count G bad K hd
  have eight := K.eight u hu
  have hi : (∑ x ∈ N G u, (N G x).card) ≤ d*d := by
    calc
      _ ≤ ∑ _x ∈ N G u, d := sum_le_sum fun x _ => deg x
      _ = d*d := by simp [hd]
  omega

end E151Next.HighSwap
#print axioms E151Next.HighSwap.full_order_bound
