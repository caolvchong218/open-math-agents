import Link11
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace E151Next
open SimpleGraph Finset E151Bounded E151Bounded.Link11
open scoped Classical

variable {V : Type} [Fintype V]

noncomputable def vol (G : SimpleGraph V) : ℕ := ∑ x, (univ.filter (G.Adj x)).card

lemma vol_even (G : SimpleGraph V) : ∃ k, vol G = 2 * k := by
  classical
  have e (x : V) : (univ.filter (G.Adj x)).card = G.degree x := by
    rw [← G.card_neighborFinset_eq_degree]
    congr 1
    ext y
    simp
  exact ⟨G.edgeFinset.card, by simp only [vol,e]; exact G.sum_degrees_eq_twice_card_edges⟩

lemma vol_lb (G : SimpleGraph V) (h : ∀ x, ∃ y, G.Adj x y) :
    Fintype.card V ≤ vol G := by
  calc
    Fintype.card V = ∑ _x : V, (1 : ℕ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      obtain ⟨y,hy⟩ := h x
      exact card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩

lemma matching_of_vol (G : SimpleGraph V) (h : ∀ x, ∃ y, G.Adj x y)
    (bound : vol G ≤ Fintype.card V) : ∀ x, ∃! y, G.Adj x y := by
  intro x
  have le (v : V) (_hv : v ∈ (univ : Finset V)) :
      1 ≤ (univ.filter (G.Adj v)).card := by
    obtain ⟨y,hy⟩ := h v
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
  have eq : (univ.filter (G.Adj x)).card = 1 := by
    by_contra ne
    have strict := sum_lt_sum le ⟨x,mem_univ _,lt_of_le_of_ne (le x (mem_univ _)) (Ne.symm ne)⟩
    simp only [sum_const,card_univ,smul_eq_mul,mul_one] at strict
    exact (not_lt_of_ge bound) strict
  obtain ⟨y,hy⟩ := card_eq_one.mp eq
  have ey (z : V) : G.Adj x z ↔ z = y := by
    have t := Finset.ext_iff.mp hy z
    simpa using t
  exact ⟨y,(ey y).mpr rfl,fun z => (ey z).mp⟩

lemma vol_equiv {W : Type} [Fintype W] (G : SimpleGraph V) (e : W ≃ V) :
    vol (G.comap e) = vol G := by
  unfold vol
  apply Fintype.sum_equiv e
  intro x
  rw [Finset.card_filter,Finset.card_filter]
  apply Fintype.sum_equiv e
  intro y
  simp [SimpleGraph.comap_adj]

def Compatible (A B : SimpleGraph V) : Prop :=
  (∀ x y, A.Adj x y → ¬ B.Adj x y) ∧
  (∀ x y z, A.Adj x y → B.Adj z x → ¬ B.Adj z y)

def Good (A B : SimpleGraph V) (P : V → Prop) : Prop :=
  (∀ x y, A.Adj x y → P x → ¬ P y) ∧ (∀ x y, B.Adj x y → P x ∨ P y)

def Label8 : Prop := ∀ {W : Type} [Fintype W] (M : SimpleGraph W),
    Fintype.card W = 8 → (∀ x, ∃! y, M.Adj x y) →
    ∃ e : (Fin 4 × Bool) ≃ W, ∀ i b j c, M.Adj (e (i,b)) (e (j,c)) ↔ i = j ∧ b ≠ c

def FourChoice : Prop := ∀ Q : SimpleGraph (Fin 4 × Bool),
    (∀ i b c, ¬ Q.Adj (i,b) (i,c)) →
    (∀ i j a b c, Q.Adj (i,a) (j,b) → Q.Adj (i,a) (j,c) → b = c) →
    vol Q ≤ 10 → ∃ f : Fin 4 → Bool, ∀ i j, ¬ Q.Adj (i, f i) (j, f j)

lemma good_matching (lab : Label8) (solve : FourChoice)
    (M Q : SimpleGraph V) (h8 : Fintype.card V = 8)
    (one : ∀ x, ∃! y, M.Adj x y) (q : vol Q ≤ 10)
    (h : Compatible M Q) : ∃ P, Good M Q P := by
  obtain ⟨e,he⟩ := lab M h8 one
  obtain ⟨f,hf⟩ := solve (Q.comap e) (by
    intro i b c hbc
    by_cases eq : b = c
    · subst c
      exact (Q.comap e).loopless.irrefl _ hbc
    exact h.1 _ _ ((he i b i c).mpr ⟨rfl,eq⟩) hbc)
    (by
      intro i j a b c hb hc
      by_contra ne
      exact h.2 _ _ _ ((he j b j c).mpr ⟨rfl,ne⟩) hb hc) (by rwa [vol_equiv])
  refine ⟨fun x => (e.symm x).2 ≠ f (e.symm x).1, ?_, ?_⟩
  · intro x y
    obtain ⟨⟨i,b⟩,rfl⟩ := e.surjective x
    obtain ⟨⟨j,c⟩,rfl⟩ := e.surjective y
    simp only [Equiv.symm_apply_apply, he]
    rintro ⟨rfl,hbc⟩ hb hc
    cases b <;> cases c <;> cases hh : f i <;> simp_all
  · intro x y
    obtain ⟨⟨i,b⟩,rfl⟩ := e.surjective x
    obtain ⟨⟨j,c⟩,rfl⟩ := e.surjective y
    simp only [Equiv.symm_apply_apply]
    intro hxy
    by_contra! hbad
    rw [hbad.1,hbad.2] at hxy
    exact hf i j hxy

theorem good_eight (lab : Label8) (solve : FourChoice)
    (A B : SimpleGraph V) (h8 : Fintype.card V = 8)
    (a : ∀ x, ∃ y, A.Adj x y) (b : ∀ x, ∃ y, B.Adj x y)
    (hab : Compatible A B) (hba : Compatible B A)
    (h : vol A + vol B ≤ 18) : ∃ P, Good A B P := by
  have ha := vol_lb A a
  have hb := vol_lb B b
  obtain ⟨k,hk⟩ := vol_even A
  by_cases ht : vol A ≤ Fintype.card V
  · exact good_matching lab solve A B h8 (matching_of_vol A a ht) (by omega) hab
  obtain ⟨P,hP⟩ := good_matching lab solve B A h8
    (matching_of_vol B b (by omega)) (by omega) hba
  refine ⟨fun x => ¬ P x, ?_, ?_⟩
  · intro x y hxy hx hy
    exact (hP.2 x y hxy).elim hx hy
  · intro x y hxy
    exact or_iff_not_imp_left.mpr (fun hh => hP.1 x y hxy (not_not.mp hh))

end E151Next
