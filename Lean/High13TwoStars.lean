import High13StarCut

namespace E151Next

open SimpleGraph Finset E151Bounded OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (E : SimpleGraph (Fin n)) {U : Finset (Fin n)}

def SplitCommon (a b : Fin n) : Prop :=
  ∃ p : Fin n → Prop, E.Adj a b ∨
    ∀ x y, E.Adj a x → E.Adj b x → E.Adj a y → E.Adj b y →
      E.Adj x y → ¬ (p x ↔ p y)

private lemma star_is_active (no : ¬ HasHit E) (minimal : ∀ D, D < E → HasHit D)
    {a b : Fin n} (p : Fin n → Prop)
    (split : E.Adj a b ∨
      ∀ x y, E.Adj a x → E.Adj b x → E.Adj a y → E.Adj b y →
        E.Adj x y → ¬ (p x ↔ p y))
    (q : Finset (Fin n)) (hq : E.IsBigMaximalClique q) (aq : a ∈ q) :
    ∃ x ∈ q, E.Adj a x ∧ (¬ E.Adj b x ∨ p x) := by
  by_contra miss
  have avoid {x : Fin n} (xq : x ∈ q) (ax : a ≠ x) : E.Adj b x ∧ ¬ p x := by
    have ad := hq.1.1 aq xq ax
    exact ⟨by by_contra h; exact miss ⟨x,xq,ad,Or.inl h⟩,
      fun h => miss ⟨x,xq,ad,Or.inr h⟩⟩
  rcases split with ab|bi
  · obtain ⟨x,hx,bx⟩ := escapes_neighbor E b q hq
    by_cases e : a = x
    · subst x
      exact bx ab.symm
    exact bx (avoid hx e).1
  have pos : (q.erase a).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem aq]
    have := hq.2
    omega
  obtain ⟨x,hx⟩ := pos
  obtain ⟨xa,xq⟩ := mem_erase.mp hx
  obtain ⟨y,yq,ay,xy⟩ := Dense.third E no minimal hq aq xq xa.symm
  obtain ⟨bx,px⟩ := avoid xq xa.symm
  obtain ⟨by',py⟩ := avoid yq ay
  exact bi x y (hq.1.1 aq xq xa.symm) bx (hq.1.1 aq yq ay) by'
    (hq.1.1 xq yq xy) ⟨fun h => (px h).elim,fun h => (py h).elim⟩

/-- For two uncovered vertices it is enough that they are adjacent,
or that their common neighbours induce a bipartite graph. -/
theorem no_two_stars (no : ¬ HasHit E) (minimal : ∀ D, D < E → HasHit D)
    (A B : Finset (Fin n)) (s t : Fin n)
    (out : ∀ v ∉ U, N E v = ∅)
    (cover : ∀ x ∈ U, x ∉ ({s,t} : Finset (Fin n)) → x ∈ A ∪ B)
    (freeA : ∀ q, E.IsBigMaximalClique q → ¬ q ⊆ A)
    (freeB : ∀ q, E.IsBigMaximalClique q → ¬ q ⊆ B) :
    ¬ SplitCommon E s t := by
  rintro ⟨p,sp⟩
  let take : Fin n → Fin n → Prop := fun a x => E.Adj a x ∧
    ((a = s ∧ (¬ E.Adj t x ∨ p x)) ∨ (a = t ∧ (¬ E.Adj s x ∨ ¬ p x)))
  apply no
  refine cut_with_stars E A B {s,t} take (fun _ _ h => h.1) ?_ ?_ ?_ out cover freeA freeB
  · intro a b x ha hb
    obtain ⟨ax,⟨aa,hu⟩|⟨aa,hu⟩⟩ := ha <;>
      obtain ⟨bx,⟨he,hv⟩|⟨he,hv⟩⟩ := hb <;> subst a <;> subst b
    · rfl
    · exact ((hv.resolve_left (not_not.mpr ax)) (hu.resolve_left (not_not.mpr bx))).elim
    · exact ((hu.resolve_left (not_not.mpr bx)) (hv.resolve_left (not_not.mpr ax))).elim
    rfl
  · intro a ha b hb c hc ab ac bc
    simp only [mem_insert,mem_singleton] at ha hb hc
    have := ab.ne
    have := ac.ne
    have := bc.ne
    grind
  · intro q hq x hx h
    simp only [mem_insert,mem_singleton] at h
    rcases h with h|h <;> subst x
    · obtain ⟨y,hy,xy,e⟩ := star_is_active E no minimal p sp q hq hx
      exact ⟨y,hy,xy,Or.inr ⟨xy,Or.inl ⟨rfl,e⟩⟩⟩
    have rev : E.Adj t s ∨
        ∀ a b, E.Adj t a → E.Adj s a → E.Adj t b → E.Adj s b →
          E.Adj a b → ¬ ((¬ p a) ↔ (¬ p b)) := by
      rcases sp with st|bi
      · exact Or.inl st.symm
      exact Or.inr (fun a b xa sa xb sb ab h => bi a b sa xa sb xb ab (not_iff_not.mp h))
    obtain ⟨y,hy,xy,e⟩ := star_is_active E no minimal (fun a => ¬ p a) rev q hq hx
    exact ⟨y,hy,xy,Or.inr ⟨xy,Or.inr ⟨rfl,e⟩⟩⟩

end E151Next

#print axioms E151Next.no_two_stars
