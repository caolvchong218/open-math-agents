import Link11

namespace E151Next

open SimpleGraph Finset E151Bounded.Link11
open scoped Classical

namespace EightCycle

/-- The eight-cycle with two opposite chords, 04 and 15. -/
private abbrev adjacent (a b : Fin 8) : Prop :=
  b = a + 1 ∨ a = b + 1 ∨ (a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 0) ∨
    (a = 1 ∧ b = 5) ∨ (a = 5 ∧ b = 1)

/-- One of the alternating perfect matchings, 01, 23, 45, 67. -/
private abbrev red (a b : Fin 8) : Prop := a ≠ b ∧ a.val / 2 = b.val / 2

def graph : SimpleGraph (Fin 8) where
  Adj := adjacent
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

def matching : SimpleGraph (Fin 8) where
  Adj := red
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

local instance : DecidableRel graph.Adj := fun a b => inferInstanceAs (Decidable (adjacent a b))
local instance : DecidableRel matching.Adj := fun a b => inferInstanceAs (Decidable (red a b))

theorem sub : matching ≤ graph := by
  have h : ∀ a b, matching.Adj a b → graph.Adj a b := by decide +kernel
  exact fun _ _ e => h _ _ e

private theorem no_triangle : ∀ a b c, graph.Adj a b → graph.Adj a c → ¬ graph.Adj b c := by
  decide +kernel

theorem triangle_free : graph.CliqueFree 3 := by
  intro t ht
  obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp ht
  exact no_triangle a b c ab ac bc

theorem matching_free : matching.CliqueFree 3 := by
  intro t ht
  obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp ht
  exact no_triangle a b c (sub ab) (sub ac) (sub bc)

private theorem maximal_edge (a b : Fin 8) (ab : graph.Adj a b) :
    Maximal (fun t : Finset (Fin 8) => t ⊆ univ ∧ graph.IsClique (t : Set (Fin 8))) {a,b} := by
  refine ⟨⟨subset_univ _, ?_⟩,?_⟩
  · rw [coe_insert,coe_singleton]
    exact isClique_pair.mpr (fun _ => ab)
  · intro t ht hsub z hz
    by_cases ha : a = z
    · exact mem_insert.mpr (Or.inl ha.symm)
    by_cases hb : b = z
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr hb.symm))
    have hat : a ∈ t := hsub (mem_insert_self _ _)
    have hbt : b ∈ t := hsub (mem_insert_of_mem (mem_singleton_self _))
    exact (no_triangle a b z ab (ht.2 hat hz ha) (ht.2 hbt hz hb)).elim

/-- Along the cycle, a valid selection would have to alternate.
The two chords exclude the two possible choices of parity. -/
theorem blocked : Blocked graph matching univ := by
  rintro ⟨A,_,indep,hit⟩
  have choose (a b : Fin 8) (ab : graph.Adj a b) (blue : ¬ matching.Adj a b) :
      a ∈ A ∨ b ∈ A := by
    rcases hit {a,b} (insert_nonempty _ _) (maximal_edge a b ab) with ⟨x,hx,ha⟩|⟨x,hx,y,hy,r⟩
    · simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact .inl ha
      · exact .inr ha
    · simp only [mem_insert,mem_singleton] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
      · exact (r.ne rfl).elim
      · exact (blue r).elim
      · exact (blue r.symm).elim
      · exact (r.ne rfl).elim
  have avoid (a b : Fin 8) (ab : matching.Adj a b) (ha : a ∈ A) (hb : b ∈ A) : False :=
    indep ha hb ab.ne ab
  have a0 : (0 : Fin 8) ∈ A := by
    rcases choose 0 4 (by decide) (by decide) with h0|h4
    · exact h0
    have n5 := avoid 4 5 (by decide) h4
    have h6 := (choose 5 6 (by decide) (by decide)).resolve_left n5
    have n7 := avoid 6 7 (by decide) h6
    exact (choose 7 0 (by decide) (by decide)).resolve_left n7
  have n1 := avoid 0 1 (by decide) a0
  have h2 := (choose 1 2 (by decide) (by decide)).resolve_left n1
  have n3 := avoid 2 3 (by decide) h2
  have h4 := (choose 3 4 (by decide) (by decide)).resolve_left n3
  have h5 := (choose 1 5 (by decide) (by decide)).resolve_left n1
  exact avoid 4 5 (by decide) h4 h5

theorem degree_sum : (∑ x : Fin 8, (univ.filter (graph.Adj x)).card) = 20 := by
  decide +kernel

end EightCycle

open EightCycle

/-- The local obstruction condition admits a triangle-free example on
eight vertices with ten edges. In particular no degree-sum lower bound
strictly greater than twenty can follow from this condition alone. -/
theorem sharp20 : ∃ G R : SimpleGraph (Fin 8), R ≤ G ∧ R.CliqueFree 3 ∧
    Blocked G R univ ∧ (∑ x : Fin 8, (univ.filter (G.Adj x)).card) = 20 := by
  refine ⟨graph,matching,sub,matching_free,blocked,?_⟩
  refine Eq.trans ?_ degree_sum
  apply sum_congr rfl
  intro x _
  apply congrArg Finset.card
  ext z
  simp only [mem_filter]

end E151Next

#print axioms E151Next.sharp20
#print axioms E151Next.EightCycle.triangle_free
