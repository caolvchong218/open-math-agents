import High14LowerProfileFull
namespace E151Next.Frontier14.Slope.Patch.Narrow
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside E151Next.Outside.Joint
open E151Next.Outside.Counting E151Next.Outside.Labels
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}




/-- Exact description of a possible support of order 21. The two
graphs have the original ambient vertex type; off the support the
minimal graph is empty. -/
theorem regular21 (E : SimpleGraph (Fin n))
    (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 21)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u)
    (sub : E ≤ G) (no : ¬ HasHit E) (mini : ∀ F, F < E → HasHit F)
    (inside : ∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ links G U u)
    (out : ∀ u ∉ U, N E u = ∅) :
    (∑ u ∈ U, short14 G U u) = 4 ∧
    (∑ u ∈ U, bareCore G U u) = 4 ∧
    (∀ u ∈ U, (N G u).card = 13 ∧ (N G u ∩ U).card = 8 + bareCore G U u ∧
      (links G U u).card = 8 ∧ N E u = links G U u ∧ bareCore G U u ≤ 1) ∧
    (∀ u ∈ U, ∀ v ∈ U, G.Adj u v ↔ E.Adj u v ∨ Bare G u v) ∧
    ((U.filter (fun u => (N G u ∩ U).card = 9)).card = 4) ∧
    E.edgeFinset.card = 84 ∧
    (∑ u ∈ U, (N G u ∩ Uᶜ).card) = 101 ∧
    (∑ u ∈ U, (N G u ∩ U).card) = 2 * 86 ∧
    (G.induce (U : Set (Fin n))).edgeFinset.card = 86 := by
  have W : NearFlow.Witness22 G U := ⟨E,sub,no,mini,inside⟩
  have four := Single.four G D hn hm lower point W
  obtain ⟨ps,profile⟩ := profile_full G D hn hm lower point W
  have eq (u : Fin n) (hu : u ∈ U) : N E u = links G U u :=
    eq_of_subset_of_card_le (inside u hu).2 ((profile u hu).2.2.le.trans (inside u hu).1)
  have cap (u : Fin n) (hu : u ∈ U) := match_cap G D hn hm.le hu
  have local_data (u : Fin n) (hu : u ∈ U) :
      (N G u).card = 13 ∧ (N G u ∩ U).card = 8 + bareCore G U u ∧
        (links G U u).card = 8 ∧ N E u = links G U u ∧ bareCore G U u ≤ 1 :=
    ⟨(profile u hu).1,(profile u hu).2.1,(profile u hu).2.2,eq u hu,cap u hu⟩
  have adj (u : Fin n) (hu : u ∈ U) (v : Fin n) (hv : v ∈ U) :
      G.Adj u v ↔ E.Adj u v ∨ Bare G u v := by
    have rest : (N G u ∩ U).filter (Bare G u) = (N G u ∩ U) \ links G U u := by
      apply eq_of_subset_of_card_le
      · intro x xm
        obtain ⟨xu,br⟩ := mem_filter.mp xm
        refine mem_sdiff.mpr ⟨xu,?_⟩
        intro xl
        obtain ⟨y,ym,xy⟩ := (mem_filter.mp xl).2
        exact br.2 y (mem_filter.mp ym).2 xy
      change gap G U u ≤ bareCore G U u
      have g := gap_card G U u
      obtain ⟨_,ke,le⟩ := profile u hu
      omega
    refine ⟨fun uv => ?_,fun h => h.elim (fun a => sub a) And.left⟩
    by_cases ve : E.Adj u v
    · exact .inl ve
    have vm : v ∈ (N G u ∩ U) \ links G U u := mem_sdiff.mpr
      ⟨mem_inter.mpr ⟨(memN G).mpr uv,hv⟩,fun m => ve ((memN E).mp ((eq u hu).symm ▸ m))⟩
    rw [← rest] at vm
    exact .inr (mem_filter.mp vm).2
  have nine : (U.filter (fun u => (N G u ∩ U).card = 9)).card = 4 := by
    rw [card_filter,← four]
    apply sum_congr rfl
    intro u hu
    have := cap u hu
    have := (profile u hu).2.1
    split <;> omega
  have countE : E.edgeFinset.card = 84 := by
    have walk := E.sum_degrees_eq_twice_card_edges
    have row (u : Fin n) (_ : u ∈ (univ : Finset (Fin n))) :
        E.degree u = if u ∈ U then 8 else 0 := by
      have inc : E.neighborFinset u = N E u := by ext x; simp [memN]
      rw [← E.card_neighborFinset_eq_degree,inc]
      split
      next hu => rw [eq u hu,(profile u hu).2.2]
      next hu => rw [out u hu,card_empty]
    rw [sum_congr rfl row,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
      smul_eq_mul,hm] at walk
    omega
  have across := cut_short14 G D
  rw [edge_sum G Uᶜ U] at across
  have inner : (∑ u ∈ U, (N G u ∩ U).card) = 2 * 86 := by
    rw [sum_congr (s₁ := U) rfl (fun u hu => (profile u hu).2.1),
      sum_add_distrib,sum_const,smul_eq_mul,hm,four]
  refine ⟨ps,four,local_data,adj,nine,countE,by omega,inner,?_⟩
  let H := G.induce (U : Set (Fin n))
  have row (u : {x // x ∈ (U : Set (Fin n))}) :
      H.degree u = (N G u.val ∩ U).card := by
    rw [← H.card_neighborFinset_eq_degree]
    refine card_bij (fun v _ => v.val) ?_ ?_ ?_
    · intro v vm
      exact mem_inter.mpr ⟨(memN G).mpr (show G.Adj u.val v.val from
        (H.mem_neighborFinset u v).mp vm),v.property⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    intro y ym
    refine ⟨⟨y,(mem_inter.mp ym).2⟩,?_,rfl⟩
    exact (H.mem_neighborFinset u _).mpr ((memN G).mp (mem_inter.mp ym).1)
  have total := H.sum_degrees_eq_twice_card_edges
  have flip : (∑ u, H.degree u) = ∑ u ∈ U, (N G u ∩ U).card := by
    simp only [row]
    exact sum_bij (fun u _ => u.val) (fun u _ => u.property)
      (fun _ _ _ _ h => Subtype.ext h) (fun y ym => ⟨⟨y,ym⟩,mem_univ _,rfl⟩)
      (fun _ _ => rfl)
  change H.edgeFinset.card = 86
  omega

end E151Next.Frontier14.Slope.Patch.Narrow
#print axioms E151Next.Frontier14.Slope.Patch.Narrow.regular21
