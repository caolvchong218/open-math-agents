import High13SmallCore
import High13Dense

namespace E151Next

open SimpleGraph Finset E151Bounded OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (E : SimpleGraph (Fin n)) {U : Finset (Fin n)}

/-- Put all edges inside Z into the hitting graph, add stars with
disjoint sets of leaves, and use a cut on the remaining vertices.
Omit the cut edges joining leaves of a single star. Any missed clique
that crosses the cut must be wholly in one star and can be enlarged. -/
theorem cut_with_stars (A B Z : Finset (Fin n)) (take : Fin n → Fin n → Prop)
    (adj : ∀ z x, take z x → E.Adj z x)
    (uniq : ∀ a b x, take a x → take b x → a = b)
    (tf : ∀ a ∈ Z, ∀ b ∈ Z, ∀ c ∈ Z, E.Adj a b → E.Adj a c → ¬ E.Adj b c)
    (active : ∀ q, E.IsBigMaximalClique q → ∀ x ∈ q, x ∈ Z →
      ∃ y ∈ q, E.Adj x y ∧ (y ∈ Z ∨ take x y))
    (out : ∀ v ∉ U, N E v = ∅)
    (cover : ∀ x ∈ U, x ∉ Z → x ∈ A ∪ B)
    (freeA : ∀ q, E.IsBigMaximalClique q → ¬ q ⊆ A)
    (freeB : ∀ q, E.IsBigMaximalClique q → ¬ q ⊆ B) : HasHit E := by
  let F : SimpleGraph (Fin n) := {
    Adj := fun a b => E.Adj a b ∧ (a ∈ Z → b ∉ Z → take a b) ∧
      (b ∈ Z → a ∉ Z → take b a) ∧ (a ∉ Z → b ∉ Z →
        (¬ (a ∈ A ↔ b ∈ A)) ∧ ¬ ∃ z, take z a ∧ take z b)
    symm := ⟨by
      rintro a b ⟨e,h,g,o⟩
      refine ⟨e.symm,g,h,?_⟩
      intro hb ha
      obtain ⟨d,f⟩ := o ha hb
      refine ⟨fun i => d i.symm,?_⟩
      rintro ⟨z,u,v⟩
      exact f ⟨z,v,u⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have center {a b c : Fin n} (ha : a ∈ Z)
      (ab : F.Adj a b) (ac : F.Adj a c) (bc : F.Adj b c) : False := by
    by_cases hb : b ∈ Z
    · by_cases hc : c ∈ Z
      · exact tf a ha b hb c hc ab.1 ac.1 bc.1
      exact ab.ne (uniq a b c (ac.2.1 ha hc) (bc.2.1 hb hc))
    by_cases hc : c ∈ Z
    · exact ac.ne (uniq a c b (ab.2.1 ha hb) (bc.2.2.1 hc hb))
    exact (bc.2.2.2 hb hc).2 ⟨a,ab.2.1 ha hb,ac.2.1 ha hc⟩
  refine ⟨F,?_,?_⟩
  · intro t ht
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp ht
    by_cases ha : a ∈ Z
    · exact center ha ab ac bc
    by_cases hb : b ∈ Z
    · exact center hb ab.symm bc ac
    by_cases hc : c ∈ Z
    · exact center hc ac.symm bc.symm ab
    have i := (ab.2.2.2 ha hb).1
    have j := (ac.2.2.2 ha hc).1
    have k := (bc.2.2.2 hb hc).1
    clear ab ac bc
    tauto
  · intro q hq
    by_contra miss
    have away (x : Fin n) (xq : x ∈ q) : x ∉ Z := by
      intro hx
      obtain ⟨y,yq,xy,hy⟩ := active q hq x xq hx
      exact miss ⟨x,xq,y,yq,xy,fun _ ny => hy.resolve_left ny,
        fun _ nx => (nx hx).elim,fun nx _ => (nx hx).elim⟩
    have sub : q ⊆ A ∪ B := by
      intro x xq
      apply cover x _ (away x xq)
      by_contra hx
      have pos : (q.erase x).Nonempty := by
        apply card_pos.mp
        rw [card_erase_of_mem xq]
        have := hq.2
        omega
      obtain ⟨y,hy⟩ := pos
      obtain ⟨yx,yq⟩ := mem_erase.mp hy
      have mem := (memN E).mpr (hq.1.1 xq yq (Ne.symm yx))
      rw [out x hx] at mem
      exact notMem_empty _ mem
    have cross {x y : Fin n} (hx : x ∈ q) (hy : y ∈ q)
        (d : ¬ (x ∈ A ↔ y ∈ A)) : ∃ z, take z x ∧ take z y := by
      by_contra diff
      have ne : x ≠ y := by rintro rfl; exact d Iff.rfl
      exact miss ⟨x,hx,y,hy,hq.1.1 hx hy ne,fun h _ => (away x hx h).elim,
        fun h _ => (away y hy h).elim,fun _ _ => ⟨d,diff⟩⟩
    have exA : ∃ x ∈ q, x ∉ A := by
      by_contra! all
      exact freeA q hq (fun x hx => all x hx)
    have exB : ∃ y ∈ q, y ∉ B := by
      by_contra! all
      exact freeB q hq (fun y hy => all y hy)
    obtain ⟨x,xq,xa⟩ := exA
    obtain ⟨y,yq,yb⟩ := exB
    have ya := (mem_union.mp (sub yq)).resolve_right yb
    obtain ⟨z,zx,zy⟩ := cross xq yq (fun e => xa (e.mpr ya))
    obtain ⟨w,wq,nzw⟩ := escapes_neighbor E z q hq
    by_cases wa : w ∈ A
    · obtain ⟨t,tx,tw⟩ := cross xq wq (fun e => xa (e.mpr wa))
      exact nzw (adj z w ((uniq t z x tx zx) ▸ tw))
    obtain ⟨t,ty,tw⟩ := cross yq wq (fun e => wa (e.mp ya))
    exact nzw (adj z w ((uniq t z y ty zy) ▸ tw))

end E151Next

#print axioms E151Next.cut_with_stars
