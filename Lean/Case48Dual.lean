import Degree11

namespace E151Next

open SimpleGraph Finset E151Bounded
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- Distance-two vertices joined to their two common neighbours by
edges that occur in no triangles of the ambient graph. -/
noncomputable def dualOuter (u : Fin n) :=
  (outer G u).filter (fun y => c G u y = 2 ∧
    ∀ w ∈ N G u, G.Adj y w → ∀ z, G.Adj y z → ¬ G.Adj w z)

/-- A degree-ten core point has at most seventeen such vertices.
Count their two incident edges from the neighbourhood side. Each
core triangle neighbour allows at most two and every other neighbour
allows at most nine. -/
theorem dual_bound {U : Finset (Fin n)} (H : DegreeData G) (K : CoreData G U)
    {u : Fin n} (hu : u ∈ U) (hd : (N G u).card = 10) :
    (dualOuter G u).card ≤ 17 := by
  let L := links G U u
  let D := N G u \ L
  let f := fun x => ((dualOuter G u).filter (G.Adj x)).card
  have sub : L ⊆ N G u := links_sub G U u
  have two (x : Fin n) (hx : x ∈ L) : f x ≤ 2 := by
    have hxu := sub hx
    have hxU := links_core G U u hx
    have inc : (dualOuter G u).filter (G.Adj x) ⊆ N G x \ links G U x := by
      intro y hy
      obtain ⟨hy,hxy⟩ := mem_filter.mp hy
      refine mem_sdiff.mpr ⟨(memN G).mpr hxy, ?_⟩
      intro link
      obtain ⟨z,hz,hyz⟩ := (mem_filter.mp link).2
      exact (mem_filter.mp hy).2.2 x hxu hxy.symm z hyz (mem_filter.mp hz).2
    refine (card_le_card inc).trans ?_
    rw [card_sdiff_of_subset (links_sub G U x)]
    have := K.eight x hxU
    have h := H.deg x
    omega
  have nine (x : Fin n) (hx : x ∈ D) : f x ≤ 9 := by
    have hux : u ∈ N G x := (memN G).mpr ((memN G).mp (mem_sdiff.mp hx).1).symm
    have inc : (dualOuter G u).filter (G.Adj x) ⊆ (N G x).erase u := by
      intro y hy
      obtain ⟨hy,hxy⟩ := mem_filter.mp hy
      have hout : y ∈ outer G u := (mem_filter.mp hy).1
      exact mem_erase.mpr ⟨(mem_filter.mp hout).2.1,(memN G).mpr hxy⟩
    refine (card_le_card inc).trans ?_
    have h := H.deg x
    have := card_erase_add_one hux
    omega
  have upperL : (∑ x ∈ L, f x) ≤ L.card * 2 := by
    simpa using (sum_le_sum (s := L) (f := f) (g := fun _ => 2) two)
  have upperD : (∑ x ∈ D, f x) ≤ D.card * 9 := by
    simpa using (sum_le_sum (s := D) (f := f) (g := fun _ => 9) nine)
  have count : (∑ x ∈ D, f x) + (∑ x ∈ L, f x) = (dualOuter G u).card * 2 := by
    rw [show (∑ x ∈ D, f x) + (∑ x ∈ L, f x) = ∑ x ∈ N G u, f x from sum_sdiff sub]
    unfold f
    rw [← csum]
    simpa using (sum_congr (s₁ := dualOuter G u) (s₂ := dualOuter G u)
      (f := c G u) (g := fun _ => 2) rfl (fun _ hy => (mem_filter.mp hy).2.1))
  have hL : 8 ≤ L.card := K.eight u hu
  have hN : L.card ≤ (N G u).card := card_le_card sub
  have hD : D.card = (N G u).card - L.card := card_sdiff_of_subset sub
  omega

end E151Next

#print axioms E151Next.dual_bound
