import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/- The coverage and short-block lemmas below adapt @itsreiji's checked
Dec 7 2026 DONE notes for Erdos359. The new result generalizes parity to
nondivisibility by each modulus q >= 2. No Andrews asymptotic is claimed. -/
open Finset
namespace MacMahonCoverage

def Covers (A : ℕ → ℕ) : Prop :=
  ∀ m, 0 < m → ∃ a b, a ≤ b ∧ ∑ i ∈ Icc a b, A i = m

lemma block_short (A : ℕ → ℕ) (hA : ∀ i, i + 1 ≤ A i)
    (B a b : ℕ) (hab : a ≤ b)
    (hs : ∑ i ∈ Icc a b, A i ≤ 16 * (B + 1)^2) :
    b - a < 8 * (B + 1) := by
  by_contra hn
  let T := B + 1
  have ht : 0 < T := by omega
  have hsub : Icc (a + 4*T) (a + 8*T - 1) ⊆ Icc a b := by
    intro i hi
    simp only [mem_Icc] at *
    omega
  have hc : (Icc (a + 4*T) (a + 8*T - 1)).card = 4*T := by
    rw [Nat.card_Icc]
    omega
  have hlarge : 4*T * (4*T + 1) ≤ ∑ i ∈ Icc a b, A i := by
    calc
      _ = ∑ _i ∈ Icc (a + 4*T) (a + 8*T - 1), (4*T + 1) := by simp [hc]
      _ ≤ ∑ i ∈ Icc (a + 4*T) (a + 8*T - 1), A i := by
        apply sum_le_sum
        intro i hi
        have hv := hA i
        have hi' := (mem_Icc.mp hi).1
        omega
      _ ≤ ∑ i ∈ Icc a b, A i := sum_le_sum_of_subset hsub
  change ∑ i ∈ Icc a b, A i ≤ 16*T^2 at hs
  nlinarith

lemma nondivisor_in_block (A : ℕ → ℕ) (q a b : ℕ)
    (h : ¬ q ∣ ∑ i ∈ Icc a b, A i) : ∃ i ∈ Icc a b, ¬ q ∣ A i := by
  by_contra hn
  push Not at hn
  exact h (dvd_sum hn)

theorem nondivisor_after_bound (A : ℕ → ℕ)
    (hA : ∀ i, i + 1 ≤ A i) (hcovers : Covers A)
    (q B : ℕ) (hq : 2 ≤ q) :
    ∃ i, B < A i ∧ A i ≤ 16 * (q*(B+1)+1)^2 ∧ ¬ q ∣ A i := by
  classical
  let C := q*(B+1)
  by_contra hn
  have hsmall : ∀ i, A i ≤ 16*(C+1)^2 → ¬q ∣ A i → A i ≤ B := by
    intro i hi hnd
    by_contra hb
    exact hn ⟨i, by omega, hi, hnd⟩
  let P := range B ×ˢ range (8*(C+1))
  let f : ℕ × ℕ → ℕ := fun p => ∑ i ∈ Icc p.1 (p.1+p.2), A i
  let J := (range (8*(C+1)*(B+1))).image (fun j => q*j+1)
  have hsub : J ⊆ P.image f := by
    intro m hm
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    have hj' : j < 8*(C+1)*(B+1) := mem_range.mp hj
    have hmN : q*j+1 ≤ 16*(C+1)^2 := by
      calc
        q*j+1 ≤ q*(8*(C+1)*(B+1)) := by nlinarith
        _ = 8*(C+1)*C := by dsimp [C]; ring
        _ ≤ 16*(C+1)^2 := by nlinarith
    have hnd : ¬q ∣ q*j+1 := by
      intro hh
      have h1 : q ∣ 1 := (Nat.dvd_add_iff_right (dvd_mul_right q j)).mpr hh
      have := Nat.le_of_dvd (by omega : 0 < 1) h1
      omega
    obtain ⟨a,b,hab,hs⟩ := hcovers (q*j+1) (by omega)
    have hsnd : ¬q ∣ ∑ i ∈ Icc a b, A i := by rwa [hs]
    obtain ⟨i,hi,hin⟩ := nondivisor_in_block A q a b hsnd
    have him : A i ≤ q*j+1 := by
      rw [← hs]
      exact single_le_sum (fun _ _ => Nat.zero_le _) hi
    have hib := hsmall i (him.trans hmN) hin
    have hia := (mem_Icc.mp hi).1
    have hv := hA i
    have ha : a < B := by omega
    have hl : b-a < 8*(C+1) := block_short A hA C a b hab (by omega)
    apply mem_image.mpr
    refine ⟨(a,b-a),mem_product.mpr ⟨mem_range.mpr ha,mem_range.mpr hl⟩,?_⟩
    simpa [f,Nat.add_sub_of_le hab] using hs
  have hcJ : J.card = 8*(C+1)*(B+1) := by
    rw [show J = (range (8*(C+1)*(B+1))).image (fun j => q*j+1) from rfl,
      card_image_of_injective _ (by
        intro a b hh
        have hmul : q*a=q*b := by simpa using hh
        exact Nat.eq_of_mul_eq_mul_left (by omega) hmul),card_range]
  have hcP : P.card = B*(8*(C+1)) := by simp [P]
  have hh := (card_le_card hsub).trans (card_image_le (s:=P) (f:=f))
  rw [hcJ,hcP] at hh
  nlinarith

/-- Hence no fixed q >= 2 divides all sufficiently large selected values. -/
theorem no_eventual_common_divisor (A : ℕ → ℕ)
    (hA : ∀ i, i+1 ≤ A i) (hcovers : Covers A) (q : ℕ) (hq : 2 ≤ q) :
    ∀ B, ∃ i, B < A i ∧ ¬q ∣ A i := by
  intro B
  obtain ⟨i,hi,_,hn⟩ := nondivisor_after_bound A hA hcovers q B hq
  exact ⟨i,hi,hn⟩

end MacMahonCoverage
#print axioms MacMahonCoverage.nondivisor_after_bound
#print axioms MacMahonCoverage.no_eventual_common_divisor

