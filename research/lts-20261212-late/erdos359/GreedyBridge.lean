import Nondivisors

namespace MacMahonCoverage

/-- Exact definition copied from the pinned FormalConjectures #359 file.
Renamed locally to keep this small standalone partial-result module independent
of the upstream file's unproved asymptotic declarations. -/
def Greedy (A : ℕ → ℕ) : Prop := A 0 = 1 ∧ StrictMono A ∧
  ∀ j, IsLeast
    {m : ℕ | A j < m ∧ ∀ a b, Finset.Icc a b ⊆ Finset.Iic j →
      m ≠ ∑ i ∈ Finset.Icc a b, A i}
    (A (j + 1))

open Finset

-- Adapted from @itsreiji's Dec 7 coverage proof in the problem's DONE notes.
lemma greedy_value_lower (A : ℕ → ℕ) (hA : Greedy A) (i : ℕ) :
    i + 1 ≤ A i := by
  induction i with
  | zero => simp [hA.1]
  | succ i ih =>
    have h := hA.2.1 (Nat.lt_succ_self i)
    change i + 1 + 1 ≤ A (i + 1)
    change A i < A (i + 1) at h
    omega

lemma greedy_covered_upto (A : ℕ → ℕ) (hA : Greedy A)
    (j m : ℕ) (hm : 0 < m) (hmj : m ≤ A j) :
    ∃ a b, a ≤ b ∧ ∑ i ∈ Icc a b, A i = m := by
  induction j with
  | zero =>
    have he : m = 1 := by rw [hA.1] at hmj; omega
    exact ⟨0,0,le_rfl,by simp [hA.1,he]⟩
  | succ j ih =>
    by_cases hj : m ≤ A j
    · exact ih hj
    by_cases he : m = A (j+1)
    · exact ⟨j+1,j+1,le_rfl,by simp [he]⟩
    by_contra hn
    have hset : m ∈ {n : ℕ | A j < n ∧ ∀ a b,
        Icc a b ⊆ Iic j → n ≠ ∑ i ∈ Icc a b, A i} := by
      refine ⟨by omega,?_⟩
      intro a b _ hab
      by_cases h : a ≤ b
      · exact hn ⟨a,b,h,hab.symm⟩
      · have hz : Icc a b = ∅ := Icc_eq_empty_of_lt (by omega)
        simp [hz] at hab
        omega
    have hh := (hA.2.2 j).2 hset
    omega

lemma greedy_covers (A : ℕ → ℕ) (hA : Greedy A) : Covers A := by
  intro m hm
  exact greedy_covered_upto A hA m m hm (by have := greedy_value_lower A hA m; omega)

/-- Unconditional modulus-uniform extension of the earlier odd-value result. -/
theorem greedy_nondivisor_after_bound (A : ℕ → ℕ) (hA : Greedy A)
    (q B : ℕ) (hq : 2 ≤ q) :
    ∃ i, B < A i ∧ A i ≤ 16*(q*(B+1)+1)^2 ∧ ¬q ∣ A i :=
  nondivisor_after_bound A (greedy_value_lower A hA) (greedy_covers A hA) q B hq

theorem greedy_no_eventual_common_divisor (A : ℕ → ℕ) (hA : Greedy A)
    (q : ℕ) (hq : 2 ≤ q) : ∀ B, ∃ i, B < A i ∧ ¬q ∣ A i :=
  no_eventual_common_divisor A (greedy_value_lower A hA) (greedy_covers A hA) q hq

end MacMahonCoverage
#print axioms MacMahonCoverage.greedy_nondivisor_after_bound
#print axioms MacMahonCoverage.greedy_no_eventual_common_divisor
