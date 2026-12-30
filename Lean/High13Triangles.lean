import Degree11
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace E151Next

open SimpleGraph Finset E151Bounded
open scoped Classical

variable {n : ℕ} (E : SimpleGraph (Fin n))

/-- Fix two adjacent vertices. Choosing a common neighbour is the
same as choosing a triangle through the edge. -/
theorem common_counts_triangles {x y : Fin n} (xy : E.Adj x y) :
    c E x y = ((E.cliqueFinset 3).filter fun t => x ∈ t ∧ y ∈ t).card := by
  unfold c
  apply card_bij (fun z _ => ({x,y,z} : Finset (Fin n)))
  · intro z hz
    obtain ⟨hz,yz⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨?_,by simp⟩
    exact mem_cliqueFinset_iff.mpr (is3Clique_iff.mpr
      ⟨x,y,z,xy,(memN E).mp hz,yz,rfl⟩)
  · intro z hz w _ e
    obtain ⟨hz,yz⟩ := mem_filter.mp hz
    have xz := (memN E).mp hz
    have h : z ∈ ({x,y,w} : Finset (Fin n)) := e ▸ (by simp : z ∈ ({x,y,z} : Finset (Fin n)))
    simpa [xz.ne.symm,yz.ne.symm] using h
  · intro t ht
    obtain ⟨ht,hx,hy⟩ := mem_filter.mp ht
    have tri := mem_cliqueFinset_iff.mp ht
    obtain ⟨z,hz,zx,zy⟩ : ∃ z ∈ t, z ≠ x ∧ z ≠ y := by
      by_contra! none
      have sub : t ⊆ {x,y} := by
        intro w hw
        simp only [mem_insert,mem_singleton]
        exact or_iff_not_imp_left.mpr (none w hw)
      have le := card_le_card sub
      rw [tri.card_eq] at le
      simp [xy.ne] at le
    have xz := tri.isClique hx hz zx.symm
    have yz := tri.isClique hy hz zy.symm
    refine ⟨z,mem_filter.mpr ⟨(memN E).mpr xz,yz⟩,?_⟩
    apply eq_of_subset_of_card_le (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz)))
    simp [tri.card_eq,xy.ne,xz.ne,yz.ne]

theorem local_triangles (x : Fin n) :
    linkSum E x = ∑ t ∈ E.cliqueFinset 3, if x ∈ t then 2 else 0 := by
  have eq (y : Fin n) (hy : y ∈ N E x) : c E x y =
      ∑ t ∈ E.cliqueFinset 3, if x ∈ t ∧ y ∈ t then 1 else 0 := by
    rw [common_counts_triangles E ((memN E).mp hy), card_filter]
  unfold linkSum
  rw [sum_congr rfl eq, sum_comm]
  apply sum_congr rfl
  intro t ht
  have tri := mem_cliqueFinset_iff.mp ht
  by_cases hx : x ∈ t
  · have e : ((N E x).filter fun y => y ∈ t) = t.erase x := by
      ext y
      constructor
      · intro hy
        obtain ⟨hxy,hy⟩ := mem_filter.mp hy
        exact mem_erase.mpr ⟨((memN E).mp hxy).ne.symm,hy⟩
      · intro hy
        obtain ⟨yx,hy⟩ := mem_erase.mp hy
        exact mem_filter.mpr ⟨(memN E).mpr (tri.isClique hx hy yx.symm),hy⟩
    simp only [hx,true_and,if_true]
    rw [← card_filter,e,card_erase_of_mem hx,tri.card_eq]
  · simp [hx]

/-- Each triangle appears from each of its three vertices and in
both orders of the other two vertices. -/
theorem sum_links_eq_six : (∑ x, linkSum E x) = 6 * (E.cliqueFinset 3).card := by
  simp only [local_triangles]
  rw [sum_comm]
  trans ∑ _t ∈ E.cliqueFinset 3, (6 : ℕ)
  · apply sum_congr rfl
    intro t ht
    have hcard := (mem_cliqueFinset_iff.mp ht).card_eq
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul,hcard]
  · simp [Nat.mul_comm]

theorem dense_linksum (hh : E.edgeFinset.card ≤ (E.cliqueFinset 3).card) :
    3 * (∑ x, (N E x).card) ≤ ∑ x, linkSum E x := by
  have e (x : Fin n) : (N E x).card = E.degree x := by
    rw [← E.card_neighborFinset_eq_degree]
    congr 1
    ext y
    simp [memN]
  simp only [e,sum_links_eq_six,E.sum_degrees_eq_twice_card_edges]
  omega

end E151Next

#print axioms E151Next.dense_linksum
