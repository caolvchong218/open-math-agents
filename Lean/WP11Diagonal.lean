import WP11Base

/-!
Separation in the countable membership structure from Left To Solve
wp-consistency. The diagonal is an internal set even when the surrounding
model is externally ill-founded. No external well-order is used.
-/
namespace WP11
open FirstOrder FirstOrder.Language OMA.S_wp_consistency

abbrev T (n : ℕ) := setLanguage.Term (Fin 2 ⊕ Fin n)
abbrev F (n : ℕ) := setLanguage.BoundedFormula (Fin 2) n

def mem {n : ℕ} (x y : T n) : F n :=
  .rel (show setLanguage.Relations 2 from MembershipSymbol.mem) ![x,y]
def b {n : ℕ} (i : Fin n) : T n := .var (.inr i)
def v {n : ℕ} (i : Fin 2) : T n := .var (.inl i)

/-- Slots 0 through 4 name a, B, p, l and r, respectively.
Slot 5 is bound locally to test equality with a two-element set. -/
def pairTest (i j k : Fin 6) : F 5 :=
  .all (.iff (mem (b 5) (b i)) ((BoundedFormula.equal (b 5) (b j)) ⊔
    (BoundedFormula.equal (b 5) (b k))))

def diagonal : setLanguage.Formula (Fin 2) :=
  .all (.all (.all (.all (.all (
    BoundedFormula.imp (mem (b 0) (v 0)) (
      .imp (mem (b 2) (v 1)) (
      .imp (pairTest 3 0 0) (
      .imp (pairTest 4 0 1) (
      .imp (pairTest 2 3 4) (mem (v 0) (b 1)))))))))))

theorem decode (E : Membership) (x f : ℕ) :
    Satisfies E diagonal (Fin.cons x (fun _ : Fin 1 => f)) ↔
    ∀ a B, E a x → GraphValue E f a B → E x B := by
  have h : Satisfies E diagonal (Fin.cons x (fun _ : Fin 1 => f)) ↔
      ∀ a B p l r, E a x → E p f → IsPair E l a a → IsPair E r a B →
        IsPair E p l r → E x B := by
    letI := setStructure E
    unfold Satisfies diagonal Formula.Realize
    simp only [pairTest,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      BoundedFormula.realize_iff,BoundedFormula.realize_sup]
    rfl
  rw [h]
  constructor
  · rintro ok a B ax ⟨p,pf,l,r,la,ra,pl⟩
    exact ok a B p l r ax pf la ra pl
  · intro ok a B p l r ax pf la ra pl
    exact ok a B ax ⟨p,pf,l,r,la,ra,pl⟩

theorem internal {E : Membership} (Z : ModelsZFC E) (S f : ℕ) :
    ∃ d, ∀ x, E x d ↔ E x S ∧ ∀ a B, E a x → GraphValue E f a B → E x B := by
  obtain ⟨d,h⟩ := Z.2.2.2.2.2.2.2.1 1 diagonal (fun _ => f) S
  exact ⟨d,fun x => (h x).trans (and_congr_right fun _ => decode E x f)⟩

end WP11
#print axioms WP11.internal
