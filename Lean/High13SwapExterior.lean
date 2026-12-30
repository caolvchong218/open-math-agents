import High13Flow
import High13MinCore

namespace E151Next.Swap63

open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

structure Exact (U : Finset (Fin n)) : Prop where
  hn : n = 63
  bad : ¬ G.cliqueTransversalNumber ≤ n - 13
  deg : ∀ v, (N G v).card ≤ 12
  core : CoreData G U
  tot : (∑ u ∈ U, linkSum G u) = 24 * U.card
  full : ∀ u ∈ U, (N G u).card = 12
  eight : ∀ u ∈ U, (links G U u).card = 8
  tight : ∀ u ∈ U, linkSum G u + 2 * (∑ x ∈ N G u, (12 - (N G x).card)) =
    20 + (singles G u).card

lemma no_slack (D : Exact G U) {u : Fin n} (hu : u ∈ U) :
    (∑ y ∈ outer G u, ((N G u).filter (Bare G y)).card) + (N G u).card +
      7 * (links G U u).card = ∑ x ∈ N G u, (N G x).card ∧
    4 * (outer G u).card = (∑ y ∈ outer G u, c G u y) +
      (∑ y ∈ outer G u, ((N G u).filter (Bare G y)).card) + 12 + (singles G u).card := by
  have hd := D.full u hu
  have sz : (outer G u).card + (N G u).card + 1 = n := by
    have := outside_size G u (mem_univ u)
    rw [card_univ,Fintype.card_fin] at this
    exact this
  have h1 := four_units G (d := 12) D.bad hd
  have h2 := outside_walks G u
  have h3 := bare_capacity G D.core u
  have hi : (∑ x ∈ N G u, (N G x).card) +
      (∑ x ∈ N G u, (12 - (N G x).card)) = 144 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _x ∈ N G u, 12 := sum_congr rfl fun x _ => Nat.add_sub_of_le (D.deg x)
      _ = 144 := by simp [hd]
  have h4 := D.tight u hu
  have h5 := D.eight u hu
  have hn := D.hn
  omega

/-- Every neighbour outside the eight active core neighbours has an
independent neighbourhood in the ambient graph. -/
theorem peripheral (D : Exact G U) {u : Fin n} (hu : u ∈ U)
    {z : Fin n} (hz : z ∈ N G u) (out : z ∉ links G U u) :
    ∀ a b, G.Adj z a → G.Adj z b → ¬ G.Adj a b := by
  have K := D.core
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
  have hf : (N G u).filter (· ∈ links G U u) = links G U u := by
    ext y
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨links_sub G U u h,h⟩⟩
  have atz : (N G z).card ≤ f z + 1 := by
    by_contra! lt
    have smaller : f z + 1 + (if z ∈ links G U u then 7 else 0) < (N G z).card := by
      simpa [out] using lt
    have h := sum_lt_sum each ⟨z,hz,smaller⟩
    simp only [sum_add_distrib,← sum_filter,hf,sum_const,smul_eq_mul,mul_one] at h
    have eq := (no_slack G D hu).1
    rw [swap,Nat.mul_comm 7] at eq
    exact h.ne eq
  have eq : (outer G u).filter (fun y => Bare G y z) = (N G z).erase u := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      obtain ⟨yo,yz,_⟩ := mem_filter.mp hy
      exact mem_erase.mpr ⟨(mem_filter.mp yo).2.1,(memN G).mpr yz.symm⟩
    change ((N G z).erase u).card ≤ f z
    have := card_erase_add_one ((memN G).mpr ((memN G).mp hz).symm)
    omega
  have sole (a b : Fin n) (za : G.Adj z a) (zb : G.Adj z b) (ab : G.Adj a b) : a = u := by
    by_contra au
    have mem : a ∈ (N G z).erase u := mem_erase.mpr ⟨au,(memN G).mpr za⟩
    rw [← eq] at mem
    exact (mem_filter.mp mem).2.2 b ab zb
  intro a b za zb ab
  exact ab.ne ((sole a b za zb ab).trans (sole b a zb za ab.symm).symm)

theorem internal (D : Exact G U) {u : Fin n} (hu : u ∈ U) :
    (N G u) ∩ U = links G U u := by
  apply Subset.antisymm
  · intro z hz
    obtain ⟨zn,zu⟩ := mem_inter.mp hz
    by_contra out
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (links G U z).card by rw [D.eight z zu]; decide)
    obtain ⟨b,hb,ab⟩ := (mem_filter.mp ha).2
    exact peripheral G D hu zn out a b ((memN G).mp (links_sub G U z ha)) (mem_filter.mp hb).2 ab
  exact fun _ hz => mem_inter.mpr ⟨links_sub G U u hz,links_core G U u hz⟩

theorem exterior (D : Exact G U) {u : Fin n} (hu : u ∈ U)
    {z : Fin n} (zo : z ∉ U) (uz : G.Adj u z) :
    ∀ a b, G.Adj z a → G.Adj z b → ¬ G.Adj a b :=
  peripheral G D hu ((memN G).mpr uz) (fun h => zo (links_core G U u h))

theorem zero (D : Exact G U) (u : Fin n) (hu : u ∈ U)
    (z : Fin n) (zo : z ∉ U) (uz : G.Adj u z) : c G u z = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  exact exterior G D hu zo uz u a uz.symm (mem_filter.mp ha).2 ((memN G).mp (mem_filter.mp ha).1)

theorem two (D : Exact G U) (u : Fin n) (hu : u ∈ U)
    (z : Fin n) (zo : z ∉ U) : c G u z ≤ 2 := by
  by_cases uz : G.Adj u z
  · rw [zero G D u hu z zo uz]; decide
  have zy : z ∈ outer G u :=
    mem_filter.mpr ⟨mem_univ _,fun e => zo (e.symm ▸ hu),uz⟩
  have be : (N G u).filter (G.Adj z) ⊆ (N G u).filter (Bare G z) := by
    intro y hy
    obtain ⟨yn,zy'⟩ := mem_filter.mp hy
    have uy := (memN G).mp yn
    refine mem_filter.mpr ⟨yn,zy',?_⟩
    intro a za ya
    by_cases yu : y ∈ U
    · exact exterior G D yu zo zy'.symm y a zy' za ya
    exact exterior G D hu yu uy z a zy'.symm ya za
  have low : c G u z ≤ ((N G u).filter (Bare G z)).card := card_le_card be
  by_contra! big
  have strict : 8 < 2 * c G u z + 2 * ((N G u).filter (Bare G z)).card +
      (∑ x ∈ N G u, price G u z x) + (if z ∈ singles G u then 2 else 0) := by omega
  have hd := D.full u hu
  have rows := sum_lt_sum (s := outer G u)
    (fun _ hy => price_row G (d := 12) D.bad hd hy) ⟨z,zy,strict⟩
  have hf : (outer G u).filter (· ∈ singles G u) = singles G u := by
    ext y
    refine mem_filter.trans ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1,(mem_filter.mp h).2.2.1⟩
  simp only [sum_add_distrib,← mul_sum,← sum_filter,hf,sum_const,smul_eq_mul] at rows
  have cols : (∑ y ∈ outer G u, ∑ x ∈ N G u, price G u y x) ≤ 12 * 2 := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _x ∈ N G u, 2 := sum_le_sum fun _ hx => price_column G (d := 12) D.bad hd hx
      _ = 12 * 2 := by simp [hd]
  have eq := (no_slack G D hu).2
  omega

end E151Next.Swap63
#print axioms E151Next.Swap63.two
