import GreedyBridge

open Finset
namespace MacMahonCoverage

def pick (q j : ℕ) : ℕ := if q ∣ 2*j+1 then 2*j+2 else 2*j+1

lemma pick_bounds (q j : ℕ) : 2*j+1 ≤ pick q j ∧ pick q j ≤ 2*j+2 := by
  unfold pick
  split_ifs <;> omega

lemma pick_nondivisor (q j : ℕ) (hq : 2 ≤ q) : ¬q ∣ pick q j := by
  unfold pick
  split_ifs with h
  · intro hh
    have h1 : q ∣ 1 := (Nat.dvd_add_iff_right h).mpr
      (show q ∣ (2*j+1)+1 by simpa [Nat.add_assoc] using hh)
    have := Nat.le_of_dvd (by omega : 0 < 1) h1
    omega
  · exact h

lemma pick_injective (q : ℕ) : Function.Injective (pick q) := by
  intro a b hh
  have ha := pick_bounds q a
  have hb := pick_bounds q b
  omega

/-- The cutoff is independent of the modulus. -/
theorem uniform_nondivisor_after_bound (A : ℕ → ℕ)
    (hA : ∀ i, i+1 ≤ A i) (hcovers : Covers A)
    (q B : ℕ) (hq : 2 ≤ q) :
    ∃ i, B < A i ∧ A i ≤ 16*(B+1)^2 ∧ ¬q ∣ A i := by
  classical
  by_contra hn
  have hsmall : ∀ i, A i ≤ 16*(B+1)^2 → ¬q ∣ A i → A i ≤ B := by
    intro i hi hnd
    by_contra hb
    exact hn ⟨i,by omega,hi,hnd⟩
  let P := range B ×ˢ range (8*(B+1))
  let f : ℕ × ℕ → ℕ := fun p => ∑ i ∈ Icc p.1 (p.1+p.2), A i
  let J := (range (8*(B+1)^2)).image (pick q)
  have hsub : J ⊆ P.image f := by
    intro m hm
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    have hj' := mem_range.mp hj
    have hpb := pick_bounds q j
    have hmN : pick q j ≤ 16*(B+1)^2 := by omega
    obtain ⟨a,b,hab,hs⟩ := hcovers (pick q j) (by omega)
    have hsnd : ¬q ∣ ∑ i ∈ Icc a b, A i := by
      rw [hs]
      exact pick_nondivisor q j hq
    obtain ⟨i,hi,hin⟩ := nondivisor_in_block A q a b hsnd
    have him : A i ≤ pick q j := by
      rw [← hs]
      exact single_le_sum (fun _ _ => Nat.zero_le _) hi
    have hib := hsmall i (him.trans hmN) hin
    have hia := (mem_Icc.mp hi).1
    have hv := hA i
    have ha : a < B := by omega
    have hl : b-a < 8*(B+1) := block_short A hA B a b hab (by omega)
    apply mem_image.mpr
    refine ⟨(a,b-a),mem_product.mpr ⟨mem_range.mpr ha,mem_range.mpr hl⟩,?_⟩
    simpa [f,Nat.add_sub_of_le hab] using hs
  have hcJ : J.card = 8*(B+1)^2 := by
    rw [show J = (range (8*(B+1)^2)).image (pick q) from rfl,
      card_image_of_injective _ (pick_injective q),card_range]
  have hcP : P.card = B*(8*(B+1)) := by simp [P]
  have hh := (card_le_card hsub).trans (card_image_le (s:=P) (f:=f))
  rw [hcJ,hcP] at hh
  nlinarith

theorem greedy_uniform_nondivisor (A : ℕ → ℕ) (hA : Greedy A)
    (q B : ℕ) (hq : 2 ≤ q) :
    ∃ i, B < A i ∧ A i ≤ 16*(B+1)^2 ∧ ¬q ∣ A i :=
  uniform_nondivisor_after_bound A (greedy_value_lower A hA) (greedy_covers A hA) q B hq

end MacMahonCoverage
#print axioms MacMahonCoverage.uniform_nondivisor_after_bound
#print axioms MacMahonCoverage.greedy_uniform_nondivisor
