import High14UpperBase
import High13Profile61
import Order61

namespace E151Next
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open Outside.Joint
open scoped Classical

/-- Extract a triangle-saturated obstruction and its minimal dense support.
This retains the boundary contributions used in the refined order estimate. -/
theorem necessary14_profile {n : ℕ} (he : Erdos151.H n = 14) (original : SimpleGraph (Fin n))
    (counter : ¬ original.cliqueTransversalNumber ≤ n - Erdos151.H n) :
    ∃ (G : SimpleGraph (Fin n)) (U : Finset (Fin n)), Frontier14.Data G U ∧
      24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
        (∑ z ∈ Uᶜ, contacts G U z) ≤ (∑ u ∈ U, linkSum G u) ∧
      (∀ u ∈ U, 20 + NearFlow.cross G Uᶜ u ≤ linkSum G u) ∧
      ∃ E : SimpleGraph (Fin n), E ≤ G ∧ ¬ HasHit E ∧ (∀ F, F < E → HasHit F) ∧
      (∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ links G U u) ∧ (∀ u ∉ U, N E u = ∅) := by
  have hn : 67 ≤ n := by
    by_contra! small
    exact counter (through66 (by omega) original)
  obtain ⟨G, _, _, keeps, diam⟩ := saturate_triangles original
  have fail : ¬ G.cliqueTransversalNumber ≤ n - Erdos151.H n :=
    fun hb => counter ((transversal_mono_cliques original G keeps).trans hb)
  have no : ¬ HasHit G := by
    rintro ⟨F,tf,hit⟩
    exact fail (bound_of_hitting G F tf hit)
  obtain ⟨E,sub,failE,minimal,dense⟩ := minimal_dense_graph G no
  have bad : ¬ G.cliqueTransversalNumber ≤ n - 14 := by rwa [← he]
  obtain ⟨U,K,strong,inside,outside⟩ := high13_min_core G E sub failE minimal
  have deg (v : Fin n) : (N G v).card ≤ 13 := by
    by_contra! large
    exact bad ((bound_by_degree G v).trans (Nat.sub_le_sub_left large _))
  have inc (u : Fin n) : N E u ⊆ N G u :=
    fun _ hx => (memN G).mpr (sub ((memN E).mp hx))
  have sum1 : (∑ x ∈ U, (N E x).card) = ∑ x, (N E x).card := by
    apply sum_subset (subset_univ _)
    intro x _ hx
    simp [outside x hx]
  have sum2 : (∑ x ∈ U, linkSum E x) = ∑ x, linkSum E x := by
    apply sum_subset (subset_univ _)
    intro x _ hx
    simp [linkSum,outside x hx]

  have step (u : Fin n) (hu : u ∈ U) :
      linkSum E u + ((links G U u).card - 8) + (∑ z ∈ N G u ∩ Uᶜ, c G u z) + 8 ≤
        linkSum G u + (N E u).card := by
    have eu := (inside u hu).2
    have mono : linkSum E u ≤ ∑ v ∈ N E u, c G u v := by
      apply sum_le_sum
      intro v _
      apply card_le_card
      exact fun _ hy => mem_filter.mpr ⟨inc u (mem_filter.mp hy).1,sub (mem_filter.mp hy).2⟩
    have pay (v : Fin n) (hv : v ∈ links G U u \ N E u) : 1 ≤ c G u v := by
      obtain ⟨y,hy,vy⟩ := (mem_filter.mp (mem_sdiff.mp hv).1).2
      exact card_pos.mpr ⟨y,mem_filter.mpr ⟨(memN G).mpr (mem_filter.mp hy).2,vy⟩⟩
    have saved := sum_le_sum (s := links G U u \ N E u) pay
    rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset eu] at saved
    have both := sum_sdiff (f := c G u) eu
    have dis : Disjoint (links G U u) (N G u ∩ Uᶜ) := Finset.disjoint_left.mpr
      fun _ vl vc => mem_compl.mp (mem_inter.mp vc).2 (links_core G U u vl)
    have sub' := union_subset (links_sub G U u) (show N G u ∩ Uᶜ ⊆ N G u from inter_subset_left)
    have upper : (∑ v ∈ links G U u ∪ (N G u ∩ Uᶜ), c G u v) ≤ linkSum G u :=
      sum_le_sum_of_subset sub'
    rw [sum_union dis] at upper
    have ge := (inside u hu).1
    have ge' := card_le_card eu
    omega
  have point := sum_le_sum (s := U) step
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at point
  rw [NearFlow.reverse_edges G U Uᶜ (c G)] at point
  have dense' : 3 * (∑ u ∈ U, (N E u).card) ≤ ∑ u ∈ U, linkSum E u := by rwa [sum1,sum2]
  have minD := sum_le_sum (s := U) fun x hx => (inside x hx).1
  rw [sum_const,smul_eq_mul] at minD
  have lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
        (∑ z ∈ Uᶜ, contacts G U z) ≤ (∑ u ∈ U, linkSum G u) := by
    unfold contacts
    omega
  have A : Frontier14.Data G U := by
    refine ⟨by omega,diam,?_,fun x => Nat.lt_succ_of_le (deg x),K,strong,bad⟩
    intro u v C cover
    by_contra! large
    exact bad ((union_of_two_neighbors G u v C cover).trans (Nat.sub_le_sub_left large _))

  obtain ⟨U',_,strength,_,exterior⟩ := high13_min_core E E le_rfl failE minimal
  refine ⟨G,U,A,lower,?_,E,sub,failE,minimal,inside,outside⟩
  intro u hu
  have hu' : u ∈ U' := by
    by_contra miss
    have le := (inside u hu).1
    rw [exterior u miss,card_empty] at le
    omega
  have bound : NearFlow.cross G Uᶜ u ≤ ∑ z ∈ N G u ∩ Uᶜ, c G u z := by
    unfold NearFlow.cross
    rw [card_filter]
    apply sum_le_sum
    intro z hz
    split
    next nb =>
      apply card_pos.mpr
      by_contra empty
      apply nb
      exact ⟨(memN G).mp (mem_inter.mp hz).1,fun w uw zw =>
        empty ⟨w,mem_filter.mpr ⟨(memN G).mpr uw,zw⟩⟩⟩
    exact Nat.zero_le _
  have ge := strength u hu'
  have a := step u hu
  have le := card_le_card (inside u hu).2
  omega


/-- Any counterexample with H at most fourteen is confined to ten orders. -/
theorem upper14 {n : ℕ} (hs : Erdos151.H n ≤ 14) (G : SimpleGraph (Fin n))
    (counter : ¬ G.cliqueTransversalNumber ≤ n - Erdos151.H n) :
    67 ≤ n ∧ n ≤ 76 ∧ Erdos151.H n = 14 := by
  have he : Erdos151.H n = 14 := by
    by_contra! ne
    exact counter (threshold13 (by omega) G)
  obtain ⟨F,U,D,lower,_,_⟩ := necessary14_profile he G counter
  exact ⟨D.order,Frontier14.order_bound F D (by omega),he⟩

theorem threshold14_large {n : ℕ} (hs : Erdos151.H n ≤ 14) (hn : 77 ≤ n)
    (G : SimpleGraph (Fin n)) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  by_contra counter
  have := (upper14 hs G counter).2.1
  omega

end E151Next
#print axioms E151Next.necessary14_profile
#print axioms E151Next.upper14
#print axioms E151Next.threshold14_large
