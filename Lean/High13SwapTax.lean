import High13SwapBalance

namespace E151Next.NearFlow
open SimpleGraph Finset E151Bounded HighSwap
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

theorem two_triangle {u x : Fin n} (hx : x ∈ N G u) (nb : ¬ Bare G u x) :
    2 ≤ triangleDegree G x := by
  have ux := (memN G).mp hx
  have ex : ∃ y, G.Adj u y ∧ G.Adj x y := by
    by_contra none
    exact nb ⟨ux,fun y uy xy => none ⟨y,uy,xy⟩⟩
  obtain ⟨y,uy,xy⟩ := ex
  apply one_lt_card_iff.mpr
  exact ⟨u,y,mem_filter.mpr ⟨(memN G).mpr ux.symm,fun b => nb (bare_reverse G b)⟩,
    mem_filter.mpr ⟨(memN G).mpr xy,fun b => b.2 u ux.symm uy.symm⟩,uy.ne⟩

/-- Contributions to the triangle loss from core neighbours and
exterior neighbours. A core neighbour absent from the link costs at
least seven. Each exterior triangle contact costs at least one. -/
theorem triangle_lower (K : CoreData G U) (u : Fin n) :
    14 * ((N G u ∩ U) \ links G U u).card +
    2 * (∑ x ∈ N G u ∩ U, (triangleDegree G x - 8)) +
    (∑ x ∈ N G u ∩ Uᶜ, triangleDegree G x) ≤ 2 * triangleLoss G U u := by
  let H := (N G u ∩ U) \ links G U u
  have row (x : Fin n) (hx : x ∈ N G u) :
      (if x ∈ H then 14 else 0) + (if x ∈ U then 2 * (triangleDegree G x - 8) else 0) +
      (if x ∈ Uᶜ then triangleDegree G x else 0) + (if ¬ Bare G u x then 2 else 0) +
      (if x ∈ links G U u then 14 else 0) ≤ 2 * triangleDegree G x := by
    by_cases core : x ∈ U
    · have t := (K.eight x core).trans (triangle_degree_core G U x)
      by_cases link : x ∈ links G U u <;>
        simp [H,core,hx,link] <;> split <;> omega
    have link : x ∉ links G U u := fun l => core (links_core G U u l)
    simp [H,core,link]
    by_cases bare : Bare G u x
    · simp [bare]; omega
    have := two_triangle G hx bare
    simp [bare]
    omega
  have hf : (N G u).filter (· ∈ H) = H := by
    ext x
    exact mem_filter.trans ⟨fun p => p.2,fun p => ⟨(mem_inter.mp (mem_sdiff.mp p).1).1,p⟩⟩
  have lf : (N G u).filter (· ∈ links G U u) = links G U u := by
    ext x
    exact mem_filter.trans ⟨fun p => p.2,fun p => ⟨links_sub G U u p,p⟩⟩
  have h := sum_le_sum (s := N G u) row
  simp only [sum_add_distrib,← sum_filter,hf,lf,sum_const,smul_eq_mul,
    filter_mem_eq_inter,← mul_sum] at h
  have ht := triangle_loss_eq G K u
  unfold H at h
  unfold triangleDegree at h ht ⊢
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.triangle_lower
