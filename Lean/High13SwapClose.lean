import High13SwapTight
import High13Full
import High13MinCore

namespace E151Next

open SimpleGraph Finset E151Bounded
open scoped Classical

variable {n : ℕ}

/-- A graph minimal for failure of triangle-free hitting cannot split
into two edge-bearing parts with no edge crossing the partition. -/
theorem hit_connected (E : SimpleGraph (Fin n)) (no : ¬ HasHit E)
    (minimal : ∀ D : SimpleGraph (Fin n), D < E → HasHit D)
    (P : Fin n → Prop) (closed : ∀ a b, E.Adj a b → P a → P b)
    {u : Fin n} (hu : P u) (ue : (N E u).Nonempty)
    {v : Fin n} (ve : (N E v).Nonempty) : P v := by
  by_contra nv
  obtain ⟨s,hs⟩ := ue
  obtain ⟨t,ht⟩ := ve
  let part (B : Fin n → Prop) : SimpleGraph (Fin n) := {
    Adj := fun a b => E.Adj a b ∧ B a ∧ B b
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have le (B : Fin n → Prop) : part B ≤ E := fun _ _ h => h.1
  let Q := fun x => ¬ P x
  have ltP : part P < E := lt_of_le_not_ge (le P)
    (fun e => nv (e ((memN E).mp ht)).2.1)
  have ltQ : part Q < E := lt_of_le_not_ge (le Q)
    (fun e => (e ((memN E).mp hs)).2.1 hu)
  obtain ⟨A,ta,ha⟩ := minimal _ ltP
  obtain ⟨B,tb,hb⟩ := minimal _ ltQ
  let R : SimpleGraph (Fin n) := {
    Adj := fun a b => (A.Adj a b ∧ P a ∧ P b) ∨ (B.Adj a b ∧ ¬ P a ∧ ¬ P b)
    symm := ⟨fun _ _ h => h.imp (fun e => ⟨e.1.symm,e.2.2,e.2.1⟩)
      (fun e => ⟨e.1.symm,e.2.2,e.2.1⟩)⟩
    loopless := ⟨fun _ h => h.elim (fun e => e.1.ne rfl) (fun e => e.1.ne rfl)⟩ }
  apply no
  refine ⟨R,?_,?_⟩
  · intro q hq
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp hq
    rcases ab with h|h
    · have ac' := ac.resolve_right (fun e => e.2.1 h.2.1)
      have bc' := bc.resolve_right (fun e => e.2.1 h.2.2)
      exact ta _ (is3Clique_triple_iff.mpr ⟨h.1,ac'.1,bc'.1⟩)
    · have ac' := ac.resolve_left (fun e => h.2.1 e.2.1)
      have bc' := bc.resolve_left (fun e => h.2.2 e.2.1)
      exact tb _ (is3Clique_triple_iff.mpr ⟨h.1,ac'.1,bc'.1⟩)
  intro q hq
  have keep (C : Fin n → Prop) (all : ∀ a ∈ q, C a) : (part C).IsBigMaximalClique q := by
    refine ⟨⟨?_,?_⟩,hq.2⟩
    · exact fun a ha b hb ab => ⟨hq.1.1 ha hb ab,all a ha,all b hb⟩
    intro z hz qz
    exact hq.1.2 (fun _ hx _ hy xy => le C (hz hx hy xy)) qz
  obtain ⟨a,_,aq,_,_⟩ := one_lt_card_iff.mp hq.2
  by_cases pa : P a
  · have all (x : Fin n) (hx : x ∈ q) : P x := by
      by_cases ax : a = x
      · exact ax ▸ pa
      exact closed a x (hq.1.1 aq hx ax) pa
    obtain ⟨x,hx,y,hy,xy⟩ := ha q (keep P all)
    exact ⟨x,hx,y,hy,Or.inl ⟨xy,all x hx,all y hy⟩⟩
  · have all (x : Fin n) (hx : x ∈ q) : ¬ P x := by
      by_cases ax : x = a
      · exact ax.symm ▸ pa
      exact fun px => pa (closed x a (hq.1.1 hx aq ax) px)
    obtain ⟨x,hx,y,hy,xy⟩ := hb q (keep Q all)
    exact ⟨x,hx,y,hy,Or.inr ⟨xy,all x hx,all y hy⟩⟩

/-- The sharp local budget at order 64 would be inherited by every
endpoint of a minimal bad edge graph. Summing leaves strictly fewer
triangles than edges, contrary to the density inequality. -/
theorem high13_dense_impossible (G E : SimpleGraph (Fin n))
    (hn : 64 ≤ n) (he : Erdos151.H n = 13)
    (fail : ¬ G.cliqueTransversalNumber ≤ n - Erdos151.H n)
    (diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w)
    (sub : E ≤ G) (no : ¬ HasHit E)
    (minimal : ∀ D : SimpleGraph (Fin n), D < E → HasHit D)
    (dense : 3 * (∑ x, (N E x).card) ≤ ∑ x, linkSum E x) : False := by
  obtain ⟨U,K,strong,inside,outside⟩ := high13_min_core G E sub no minimal
  obtain ⟨u,hu,hd⟩ := high13_full_61 G (by omega) he fail diam K strong
  have bad : ¬ G.cliqueTransversalNumber ≤ n - 13 := by rwa [← he]
  have tight {v : Fin n} (hv : v ∈ U) (dv : (N G v).card = 12) :=
    SwapFrontier64.all_tight G K strong hn bad hv dv
  have alive (x : Fin n) (hx : x ∈ U) : (N E x).Nonempty :=
    card_pos.mp (lt_of_lt_of_le (by decide : 0 < 8) (inside x hx).1)
  have closed (x y : Fin n) (xy : E.Adj x y) (dx : (N G x).card = 12) :
      (N G y).card = 12 := by
    have xu : x ∈ U := by
      by_contra h
      have hy := (memN E).mpr xy
      rw [outside x h] at hy
      exact notMem_empty _ hy
    exact (tight xu dx).2.2 y ((inside x xu).2 ((memN E).mpr xy))
  have full (v : Fin n) (hv : v ∈ U) : (N G v).card = 12 :=
    hit_connected E no minimal (fun x => (N G x).card = 12) closed hd (alive u hu) (alive v hv)
  have strict (v : Fin n) (hv : v ∈ U) : linkSum E v < 3 * (N E v).card := by
    have le : N E v ⊆ N G v := fun _ hx => (memN G).mpr (sub ((memN E).mp hx))
    have mono : linkSum E v ≤ linkSum G v := by
      unfold linkSum
      refine (sum_le_sum (g := c G v) ?_).trans (sum_le_sum_of_subset le)
      intro x _
      apply card_le_card
      intro y hy
      exact mem_filter.mpr ⟨le (mem_filter.mp hy).1,sub (mem_filter.mp hy).2⟩
    have ht := (tight hv (full v hv)).2.1
    have h8 := (inside v hv).1
    omega
  have less : (∑ v, linkSum E v) < ∑ v, 3 * (N E v).card := by
    refine sum_lt_sum (fun v _ => ?_) ⟨u,mem_univ _,strict u hu⟩
    by_cases h : v ∈ U
    · exact (strict v h).le
    simp [linkSum,outside v h]
  rw [← mul_sum] at less
  exact (not_lt_of_ge dense) less

end E151Next
#print axioms E151Next.high13_dense_impossible
