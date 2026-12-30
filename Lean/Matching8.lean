import Erdos151Through46

namespace E151Next

/-- A perfect matching on eight vertices can be indexed by four pairs.
The Boolean coordinate selects one of the two endpoints of an edge. -/
theorem label_matching {V : Type} [Fintype V] (M : SimpleGraph V)
    (h8 : Fintype.card V = 8) (one : ∀ x, ∃! y, M.Adj x y) :
    ∃ e : (Fin 4 × Bool) ≃ V, ∀ i b j c, M.Adj (e (i,b)) (e (j,c)) ↔ i = j ∧ b ≠ c := by
  classical
  choose m hm using fun x => (one x).exists
  have inv : Function.Involutive m := fun x =>
    (one (m x)).unique (hm (m x)) (hm x).symm
  -- Choose the first endpoint of each edge in an arbitrary enumeration.
  let r := Fintype.equivFin V
  let Rep := {x : V // r x < r (m x)}
  have disjoint (x y : Rep) : x.val ≠ m y.val := by
    intro he
    have hx : r x.val < r (m x.val) := x.property
    rw [he,inv y.val] at hx
    exact lt_asymm hx y.property
  let f (p : Rep × Bool) : V := if p.2 then m p.1.val else p.1.val
  have fi : Function.Injective f := by
    rintro ⟨x,b⟩ ⟨y,c⟩ he
    cases b <;> cases c
    · exact Prod.ext (Subtype.ext (show x.val = y.val from he)) rfl
    · exact (disjoint x y he).elim
    · exact (disjoint y x he.symm).elim
    · exact Prod.ext (Subtype.ext (inv.injective he)) rfl
  have fs : Function.Surjective f := by
    intro v
    have ne : r v ≠ r (m v) := fun h => (hm v).ne (r.injective h)
    rcases ne.lt_or_gt with h | h
    · exact ⟨(⟨v,h⟩,false),rfl⟩
    · have h' : r (m v) < r (m (m v)) := by rw [inv v]; exact h
      exact ⟨(⟨m v,h'⟩,true),inv v⟩
  let e₀ : (Rep × Bool) ≃ V := Equiv.ofBijective f ⟨fi,fs⟩
  have hcard : Fintype.card Rep = 4 := by
    have h := Fintype.card_congr e₀
    rw [Fintype.card_prod,Fintype.card_bool] at h
    omega
  let s : Fin 4 ≃ Rep := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hcard])
  let e : (Fin 4 × Bool) ≃ V := (Equiv.prodCongr s (Equiv.refl Bool)).trans e₀
  have pair (i : Fin 4) (b : Bool) : M.Adj (e (i,b)) (e (i,!b)) := by
    cases b
    · exact hm (s i).val
    · exact (hm (s i).val).symm
  refine ⟨e,?_⟩
  intro i b j c
  constructor
  · intro h
    have eq := e.injective ((one _).unique (pair i b) h)
    obtain ⟨hij,hbc⟩ := Prod.mk.inj eq
    refine ⟨hij,?_⟩
    intro same
    subst c
    cases b <;> contradiction
  · rintro ⟨rfl,hbc⟩
    have hc : c = !b := by cases b <;> cases c <;> first | rfl | exact (hbc rfl).elim
    rw [hc]
    exact pair i b

end E151Next
