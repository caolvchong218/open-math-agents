import Gap12Barrier
namespace Gap12
open Finset
open scoped Classical

lemma two : Admissible {0,12} := by
  intro p hp
  by_cases eq : p = 13
  · subst p
    refine ⟨2,?_⟩
    intro h hh
    rw [mem_insert,mem_singleton] at hh
    rcases hh with rfl|rfl <;> decide
  refine ⟨1,?_⟩
  intro h hh
  rw [mem_insert,mem_singleton] at hh
  rcases hh with rfl|rfl
  · exact hp.not_dvd_one
  · intro bad
    exact eq ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)).mp bad)

/-- Replacing at least half by strictly more than half forces
the prescribed gap, already on the two-point tuple. -/
theorem strict_half (P : ℕ → Prop)
    (h : ∀ H : Finset ℕ, Admissible H → ∀ M : ℕ, ∃ t : ℕ,
      M < t ∧ H.card < 2 * (H.filter fun j => P (t+j)).card) :
    ∀ M : ℕ, ∃ t, M < t ∧ P t ∧ P (t+12) := by
  intro M
  obtain ⟨t,lt,hit⟩ := h _ two M
  refine ⟨t,lt,?_⟩
  have card : ({0,12} : Finset ℕ).card = 2 := by decide
  have eq : ({0,12} : Finset ℕ).filter (fun j => P (t+j)) = {0,12} :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have yes (x : ℕ) (hx : x ∈ ({0,12} : Finset ℕ)) : P (t+x) :=
    (mem_filter.mp (show x ∈ ({0,12} : Finset ℕ).filter (fun j => P (t+j)) by
      rw [eq]; exact hx)).2
  exact ⟨by simpa using yes 0 (by simp),yes 12 (by simp)⟩

end Gap12
#print axioms Gap12.strict_half
