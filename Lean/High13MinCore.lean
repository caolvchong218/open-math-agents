import Results52

namespace E151Next

open SimpleGraph Finset E151Bounded E151Bounded.Link11 OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ}

/-- A triangle-free graph meeting every maximal clique of size at least two. -/
def HasHit (E : SimpleGraph (Fin n)) : Prop :=
  ∃ F : SimpleGraph (Fin n), F.CliqueFree 3 ∧
    ∀ q, E.IsBigMaximalClique q → ∃ x ∈ q, ∃ y ∈ q, F.Adj x y

namespace MinCore

variable (E : SimpleGraph (Fin n))

private lemma persists {D : SimpleGraph (Fin n)} (le : D ≤ E) {q : Finset (Fin n)}
    (hq : E.IsBigMaximalClique q) (cl : D.IsClique (q : Set (Fin n))) :
    D.IsBigMaximalClique q := by
  refine ⟨⟨cl,?_⟩,hq.2⟩
  intro t ht inc
  exact hq.1.2 (fun _ ha _ hb ab => le (ht ha hb ab)) inc

/-- Every edge of a minimal bad graph lies in a triangle. Otherwise
delete that edge, take a hitting graph for the smaller graph, and
restore that edge without creating a red triangle. -/
theorem triangular (no : ¬ HasHit E)
    (minimal : ∀ D : SimpleGraph (Fin n), D < E → HasHit D)
    {u v : Fin n} (uv : E.Adj u v) : ∃ z, E.Adj u z ∧ E.Adj v z := by
  by_contra empty
  let D : SimpleGraph (Fin n) := {
    Adj := fun a b => E.Adj a b ∧ ¬(a = u ∧ b = v) ∧ ¬(a = v ∧ b = u)
    symm := ⟨fun _ _ h => ⟨h.1.symm,fun e => h.2.2 e.symm,fun e => h.2.1 e.symm⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have le : D ≤ E := fun _ _ h => h.1
  have lt : D < E := lt_of_le_not_ge le (fun h => (h uv).2.1 ⟨rfl,rfl⟩)
  obtain ⟨F,tf,hit⟩ := minimal D lt
  let R : SimpleGraph (Fin n) := {
    Adj := fun a b => E.Adj a b ∧ (F.Adj a b ∨ ¬ D.Adj a b)
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.imp (fun e => e.symm) (fun ne e => ne e.symm)⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have old {a b c : Fin n} (ab : R.Adj a b) (ac : R.Adj a c) (bc : R.Adj b c) : F.Adj a b := by
    apply ab.2.resolve_right
    intro miss
    apply miss
    refine ⟨ab.1,?_,?_⟩
    · rintro ⟨rfl,rfl⟩
      exact empty ⟨c,ac.1,bc.1⟩
    · rintro ⟨rfl,rfl⟩
      exact empty ⟨c,bc.1,ac.1⟩
  apply no
  refine ⟨R,?_,?_⟩
  · intro t ht
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp ht
    exact tf _ (is3Clique_triple_iff.mpr
      ⟨old ab ac bc,old ac ab bc.symm,old bc ab.symm ac.symm⟩)
  · intro q hq
    by_contra none
    have cl : D.IsClique (q : Set (Fin n)) := by
      intro a ha b hb ab
      by_contra e
      exact none ⟨a,ha,b,hb,hq.1.1 ha hb ab,Or.inr e⟩
    obtain ⟨a,ha,b,hb,fab⟩ := hit q (persists E le hq cl)
    exact none ⟨a,ha,b,hb,hq.1.1 ha hb fab.ne,Or.inl fab⟩

/-- Deleting the star of any nonisolated vertex is a strict decrease.
Restoring the star would solve the original hitting problem unless
the whole neighbourhood is a blocked link. -/
theorem blocked (no : ¬ HasHit E)
    (minimal : ∀ D : SimpleGraph (Fin n), D < E → HasHit D)
    {u : Fin n} (hu : (N E u).Nonempty) :
    ∃ R : SimpleGraph (Fin n), R ≤ E ∧ R.CliqueFree 3 ∧ Blocked E R (N E u) := by
  obtain ⟨v,hv⟩ := hu
  let D : SimpleGraph (Fin n) := {
    Adj := fun a b => E.Adj a b ∧ a ≠ u ∧ b ≠ u
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have le : D ≤ E := fun _ _ h => h.1
  have lt : D < E := lt_of_le_not_ge le (fun h => (h ((memN E).mp hv)).2.1 rfl)
  obtain ⟨F,tf,hit⟩ := minimal D lt
  let R := D ⊓ F
  have rd : R ≤ D := inf_le_left
  have rf : R ≤ F := inf_le_right
  have re := rd.trans le
  have rt : R.CliqueFree 3 := by
    intro t ht
    exact tf t ⟨fun _ ha _ hb ab => rf (ht.isClique ha hb ab),ht.card_eq⟩
  have supp : ∀ ⦃a b⦄, R.Adj a b → a ∈ univ.erase u ∧ b ∈ univ.erase u := by
    intro a b ab
    exact ⟨mem_erase.mpr ⟨(rd ab).2.1,mem_univ _⟩,mem_erase.mpr ⟨(rd ab).2.2,mem_univ _⟩⟩
  have red : ∀ q, E.IsBigMaximalClique q → q ⊆ univ.erase u →
      ∃ a ∈ q, ∃ b ∈ q, R.Adj a b := by
    intro q hq inc
    have cl : D.IsClique (q : Set (Fin n)) := fun _ ha _ hb ab =>
      ⟨hq.1.1 ha hb ab,(mem_erase.mp (inc ha)).1,(mem_erase.mp (inc hb)).1⟩
    obtain ⟨a,ha,b,hb,fab⟩ := hit q (persists E le hq cl)
    exact ⟨a,ha,b,hb,cl ha hb fab.ne,fab⟩
  refine ⟨R,re,rt,?_⟩
  rintro ⟨A,ha,indep,link⟩
  obtain ⟨R',_,tf',_,hit'⟩ :=
    extend_star E R univ u (mem_univ _) A ha indep re rt supp red link
  exact no ⟨R',tf',fun q hq => hit' q hq (subset_univ _)⟩

end MinCore

/-- The support of the minimal bad edge graph is itself a usable core
in the ambient graph. Each of its edges is an ambient triangle edge,
so equality information propagates along every support edge. -/
theorem high13_min_core (G E : SimpleGraph (Fin n)) (sub : E ≤ G)
    (no : ¬ HasHit E) (minimal : ∀ D : SimpleGraph (Fin n), D < E → HasHit D) :
    ∃ U, CoreData G U ∧ (∀ v ∈ U, 20 ≤ linkSum G v) ∧
      (∀ v ∈ U, 8 ≤ (N E v).card ∧ N E v ⊆ links G U v) ∧
      (∀ v ∉ U, N E v = ∅) := by
  let U := univ.filter fun v => (N E v).Nonempty
  have supports {a b : Fin n} (ab : E.Adj a b) : a ∈ U :=
    mem_filter.mpr ⟨mem_univ _,b,(memN E).mpr ab⟩
  have ne : U.Nonempty := by
    by_contra empty
    apply no
    refine ⟨⊥,cliqueFree_bot (by decide),?_⟩
    intro q hq
    obtain ⟨a,b,ha,hb,ab⟩ := one_lt_card_iff.mp hq.2
    exact (empty ⟨a,supports (hq.1.1 ha hb ab)⟩).elim
  have inside (u : Fin n) : N E u ⊆ links G U u := by
    intro x hx
    have ux := (memN E).mp hx
    obtain ⟨z,uz,xz⟩ := MinCore.triangular E no minimal ux
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨supports ux.symm,sub ux⟩,z,
      mem_filter.mpr ⟨supports uz.symm,sub uz⟩,sub xz⟩
  have profile (u : Fin n) (hu : u ∈ U) : 8 ≤ (N E u).card ∧ 20 ≤ linkSum G u := by
    obtain ⟨R,re,tf,blk⟩ := MinCore.blocked E no minimal (mem_filter.mp hu).2
    have h8 : 8 ≤ (N E u).card := by
      by_contra! small
      exact blk (sevenExtension n E R _ re tf ((card_le_card (filter_subset _ _)).trans (by omega)))
    refine ⟨h8,?_⟩
    have le : N E u ⊆ N G u := fun _ hx => (memN G).mpr (sub ((memN E).mp hx))
    have st := blocked_twenty E R re tf _ (N G u) le blk
    refine st.trans (sum_le_sum ?_)
    intro v _
    exact card_le_card (fun x hx => mem_filter.mpr
      ⟨(mem_filter.mp hx).1,sub (mem_filter.mp hx).2⟩)
  refine ⟨U,⟨ne,?_,?_⟩,fun v hv => (profile v hv).2,fun v hv => ⟨(profile v hv).1,inside v⟩,?_⟩
  · exact fun v hv => (profile v hv).1.trans (card_le_card (inside v))
  · exact fun v hv => (show 18 ≤ 20 by decide).trans (profile v hv).2
  · intro v hv
    exact eq_empty_iff_forall_notMem.mpr (fun x hx => hv (supports ((memN E).mp hx)))

end E151Next

#print axioms E151Next.high13_min_core
