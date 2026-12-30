import High13SwapGlobalDefs

namespace E151Next.NearFlow

open SimpleGraph Finset E151Bounded HighSwap Outside.Labels OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

private lemma reverse_slot {z u h : Fin n} (zo : z ∈ Uᶜ) (un : u ∉ N G z)
    (eq : (N G z).filter (G.Adj u) = {h}) : z ∈ slot G Uᶜ u h := by
  have zn : z ∉ N G u := fun hz => un ((memN G).mpr ((memN G).mp hz).symm)
  have rev : (N G u).filter (G.Adj z) = (N G z).filter (G.Adj u) := by
    ext y
    simp only [mem_filter,memN,and_comm]
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨zo,zn⟩,rev.trans eq⟩

private lemma starting_bound (D : Data G U) (u : Fin n) :
    ((Uᶜ).filter (fun z => u ∈ active G U z)).card ≤
      (links G U u).card * (13 - (N G u).card) := by
  have sub : (Uᶜ).filter (fun z => u ∈ active G U z) ⊆
      (links G U u).biUnion (slot G Uᶜ u) := by
    intro z hz
    obtain ⟨zo,um⟩ := mem_filter.mp hz
    obtain ⟨xm,_,h,hl,eq⟩ := mem_filter.mp um
    exact mem_biUnion.mpr ⟨h,hl,reverse_slot G zo (mem_sdiff.mp xm).2 eq⟩
  refine ((card_le_card sub).trans card_biUnion_le).trans ?_
  calc
    _ ≤ ∑ _h ∈ links G U u, (13 - (N G u).card) :=
      sum_le_sum fun _ h => slot_cap G D.fail (links_sub G U u h)
    _ = _ := by rw [sum_const,smul_eq_mul]

/-- Reverse each active path and charge it to its original core
vertex. Each triangle link can occur at most 13 minus its degree times. -/
theorem active_mass (D : Data G U) :
    (∑ z ∈ Uᶜ, ∑ u ∈ active G U z, mass G U u) ≤
      ∑ u ∈ U, ((links G U u).card * (13 - (N G u).card)) * mass G U u := by
  have eq (z : Fin n) :
      (∑ u ∈ active G U z, mass G U u) =
      ∑ u ∈ U, if u ∈ active G U z then mass G U u else 0 := by
    have le : U.filter (fun u => u ∈ active G U z) = active G U z := by
      ext u
      exact mem_filter.trans ⟨fun p => p.2,fun h => ⟨(mem_sdiff.mp (mem_filter.mp h).1).1,h⟩⟩
    rw [← sum_filter,le]
  rw [sum_congr rfl (fun z _ => eq z),sum_comm]
  apply sum_le_sum
  intro u _
  rw [← sum_filter,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (starting_bound G D u)

end E151Next.NearFlow
#print axioms E151Next.NearFlow.active_mass
