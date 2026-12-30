import High13Weights

namespace E151Next
open SimpleGraph Finset E151Bounded OMA.R_Erdos151_erdos_151_R3
open scoped Classical

namespace Dense

variable {n : ℕ} (E : SimpleGraph (Fin n))

/-- A clique of size two cannot be maximal in an edge-minimal bad graph. -/
lemma third (no : ¬ HasHit E) (minimal : ∀ D : SimpleGraph (Fin n), D < E → HasHit D)
    {q : Finset (Fin n)} (hq : E.IsBigMaximalClique q)
    {a b : Fin n} (ha : a ∈ q) (hb : b ∈ q) (ab : a ≠ b) :
    ∃ v ∈ q, a ≠ v ∧ b ≠ v := by
  obtain ⟨z,az,bz⟩ := MinCore.triangular E no minimal (hq.1.1 ha hb ab)
  obtain ⟨v,hv,nv⟩ := escapes_neighbor E z q hq
  refine ⟨v,hv,?_,?_⟩
  · rintro rfl
    exact nv az.symm
  · rintro rfl
    exact nv bz.symm

/-- A nonzero vector in the kernel would give a triangle-free hitting graph.
Use a hitting graph for the zero edges on those edges only. Take all the
negative edges and none of the positive edges. -/
lemma kernel_zero (no : ¬ HasHit E) (minimal : ∀ D : SimpleGraph (Fin n), D < E → HasHit D)
    (w : ↥E.edgeFinset → ℚ) (zero : triMap E w = 0) : w = 0 := by
  let D : SimpleGraph (Fin n) := {
    Adj := fun a b => E.Adj a b ∧ val E w a b = 0
    symm := ⟨fun a b h => ⟨h.1.symm, (rev E w b a).trans h.2⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have le : D ≤ E := fun _ _ h => h.1
  by_contra nw
  have lt : D < E := by
    apply lt_of_le_not_ge le
    intro all
    apply nw
    funext e
    obtain ⟨e,he⟩ := e
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hab : E.Adj a b := (E.mem_edgeSet).mp (mem_edgeFinset.mp he)
      have h := (all hab).2
      rw [val, dif_pos hab] at h
      exact h
  obtain ⟨F,tf,hit⟩ := minimal D lt
  let R : SimpleGraph (Fin n) := {
    Adj := fun a b => E.Adj a b ∧ (val E w a b < 0 ∨ (val E w a b = 0 ∧ F.Adj a b))
    symm := ⟨fun a b h => by
      refine ⟨h.1.symm,?_⟩
      rw [rev E w b a]
      exact h.2.imp id (fun t => ⟨t.1,t.2.symm⟩)⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have nonpos {a b : Fin n} (h : R.Adj a b) : val E w a b ≤ 0 :=
    h.2.elim le_of_lt (fun t => t.1.le)
  have old {a b c : Fin n} (ab : R.Adj a b) (ac : R.Adj a c) (bc : R.Adj b c) : F.Adj a b := by
    have sum := triangle_sum E w zero ab.1 ac.1 bc.1
    apply And.right (ab.2.resolve_left ?_)
    intro neg
    linarith only [sum,neg,nonpos ac,nonpos bc]
  apply no
  refine ⟨R,?_,?_⟩
  · intro t ht
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp ht
    exact tf _ (is3Clique_triple_iff.mpr
      ⟨old ab ac bc,old ac ab bc.symm,old bc ab.symm ac.symm⟩)
  · intro q hq
    by_contra none
    have nonneg {a b : Fin n} (ha : a ∈ q) (hb : b ∈ q) (ab : a ≠ b) : 0 ≤ val E w a b :=
      le_of_not_gt (fun h => none ⟨a,ha,b,hb,hq.1.1 ha hb ab,Or.inl h⟩)
    have cl : D.IsClique (q : Set (Fin n)) := by
      intro a ha b hb ab
      obtain ⟨c,hc,ac,bc⟩ := third E no minimal hq ha hb ab
      refine ⟨hq.1.1 ha hb ab,?_⟩
      have sum := triangle_sum E w zero (hq.1.1 ha hb ab) (hq.1.1 ha hc ac) (hq.1.1 hb hc bc)
      linarith only [sum,nonneg ha hb ab,nonneg ha hc ac,nonneg hb hc bc]
    have hd : D.IsBigMaximalClique q := by
      refine ⟨⟨cl,?_⟩,hq.2⟩
      intro t ht inc
      exact hq.1.2 (fun _ ha _ hb ab => le (ht ha hb ab)) inc
    obtain ⟨a,ha,b,hb,h⟩ := hit q hd
    exact none ⟨a,ha,b,hb,hq.1.1 ha hb h.ne,Or.inr ⟨(cl ha hb h.ne).2,h⟩⟩

theorem triangles (no : ¬ HasHit E) (minimal : ∀ D : SimpleGraph (Fin n), D < E → HasHit D) :
    E.edgeFinset.card ≤ (E.cliqueFinset 3).card := by
  have inj : Function.Injective (triMap E) := by
    intro w v eq
    exact sub_eq_zero.mp (kernel_zero E no minimal (w-v) (by rw [map_sub,eq,sub_self]))
  simpa only [Module.finrank_pi, Fintype.card_coe] using
    (LinearMap.finrank_le_finrank_of_injective inj)

end Dense

theorem minimal_dense_graph {n : ℕ} (G : SimpleGraph (Fin n)) (no : ¬ HasHit G) :
    ∃ E : SimpleGraph (Fin n), E ≤ G ∧ ¬ HasHit E ∧
      (∀ D : SimpleGraph (Fin n), D < E → HasHit D) ∧
      3 * (∑ x, (N E x).card) ≤ ∑ x, linkSum E x := by
  let S := univ.filter fun E : SimpleGraph (Fin n) => E ≤ G ∧ ¬ HasHit E
  have ne : S.Nonempty := ⟨G,mem_filter.mpr ⟨mem_univ _,le_rfl,no⟩⟩
  obtain ⟨E,hE,minE⟩ := Finset.exists_minimal ne
  obtain ⟨_,sub,fail⟩ := mem_filter.mp hE
  have minimal (D : SimpleGraph (Fin n)) (ht : D < E) : HasHit D := by
    by_contra h
    exact ht.not_ge (minE (mem_filter.mpr ⟨mem_univ _,ht.le.trans sub,h⟩) ht.le)
  exact ⟨E,sub,fail,minimal,dense_linksum E (Dense.triangles E fail minimal)⟩

end E151Next
#print axioms E151Next.Dense.triangles
#print axioms E151Next.minimal_dense_graph
