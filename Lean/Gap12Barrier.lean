import Gap12Band

namespace Gap12
open Finset
open scoped Classical

/-- For the finite list of primes in a band, make all the tests simultaneously. -/
theorem shift {H : Finset ℕ} (ad : Admissible H) (i : ℕ) :
    ∃ r, r < D i ∧ ∀ x : ℕ, x % D i = r → ∀ h ∈ H, clean i (x+h) := by
  let P := (range (i+25)).filter Nat.Prime
  have ready (p : ℕ) : ∃ a : ℕ, Nat.Prime p → ∀ h ∈ H, ¬ p ∣ a+h := by
    by_cases hp : Nat.Prime p
    · obtain ⟨a,ha⟩ := ad p hp
      exact ⟨a,fun _ => ha⟩
    exact ⟨0,fun h => (hp h).elim⟩
  let a := fun p => Classical.choose (ready p)
  have cop : (↑P : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) := by
    intro p hp q hq ne
    exact (Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr ne
  obtain ⟨t,ht⟩ := Nat.chineseRemainderOfFinset a id P
    (fun p hp => (mem_filter.mp hp).2.ne_zero) cop
  refine ⟨t % D i,Nat.mod_lt _ (by have := large i; omega),?_⟩
  intro x eq h hh p hp lim
  have pd : p ∣ D i := Nat.dvd_factorial hp.pos lim
  have pt : p ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩
  have rel : x ≡ a p [MOD p] :=
    (Nat.ModEq.of_dvd pd (show x ≡ t [MOD D i] from eq)).trans (ht p pt)
  intro bad
  exact Classical.choose_spec (ready p) hp h hh
    (((rel.add_right h).dvd_iff (dvd_refl p)).mp bad)

/-- The same two translations work for the entire tuple, with at least one hit
for each shift across the two translates. -/
theorem complementary {H : Finset ℕ} (ad : Admissible H) (M : ℕ) :
    ∃ m n, M < m ∧ m < n ∧ ∀ h ∈ H,
      (A (m+h) ∨ A (n+h)) := by
  let i := M + H.sup id + 1
  have lim := large i
  obtain ⟨r,hr,good⟩ := shift ad i
  let m := D i ^ 2 + D i + r
  let n := D i ^ 2 + 4*D i + r
  have e1 : m % D i = r := by
    rw [show m = r + (D i + 1)*D i by unfold m; ring,
      Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr]
  have e2 : n % D i = r := by
    rw [show n = r + (D i + 4)*D i by unfold n; ring,
      Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr]
  have largeM : M < i := by unfold i; omega
  have pos : M < m := by unfold m; omega
  have mn : m < n := by unfold m n; omega
  refine ⟨m,n,pos,mn,?_⟩
  intro h hh
  have hb : h ≤ H.sup id := Finset.le_sup (f := id) hh
  have small : h < i := by unfold i; omega
  have right : n+h < D i ^ 2 + 6*D i := by unfold n; omega
  have rel : m+h ≡ n+h [MOD 24] :=
    (Nat.ModEq.of_dvd (show 24 ∣ D i from Nat.dvd_factorial (by decide) (by omega))
      (show m ≡ n [MOD D i] from e1.trans e2.symm)).add_right h
  by_cases low : (m+h) % 24 < 12
  · exact .inl ⟨i,good m e1 h hh,.inl ⟨by unfold m; omega,by unfold m; omega,low⟩⟩
  have same : (m+h)%24=(n+h)%24 := rel
  exact .inr ⟨i,good n e2 h hh,.inr ⟨by unfold n; omega,right,by omega⟩⟩

theorem many_hits {H : Finset ℕ} (ad : Admissible H) (M : ℕ) :
    ∃ t : ℕ, M < t ∧ H.card ≤ 2 * (H.filter fun h => A (t+h)).card := by
  obtain ⟨m,n,lo,mn,hit⟩ := complementary ad M
  let B := H.filter fun h => A (m+h)
  let C := H.filter fun h => A (n+h)
  have inc : H ⊆ B ∪ C := by
    intro h hh
    rcases hit h hh with hm|hn
    · exact mem_union_left _ (mem_filter.mpr ⟨hh,hm⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hh,hn⟩)
  have le := (card_le_card inc).trans (card_union_le _ _)
  by_cases h : H.card ≤ 2 * B.card
  · exact ⟨m,lo,h⟩
  exact ⟨n,lo.trans mn,show H.card ≤ 2*C.card by omega⟩

theorem barrier : ∃ P : ℕ → Prop, (∀ x, P x → ¬ P (x+12)) ∧
    (∀ p, Nat.Prime p → ∃ B, ∀ x : ℕ, B ≤ x → P x → ¬ p ∣ x) ∧
    (∀ r : ℕ, ((range (r^2)).filter P).card ≤ 6*r) ∧
    ∀ H : Finset ℕ, Admissible H → ∀ M : ℕ,
      ∃ t : ℕ, M < t ∧ H.card ≤ 2 * (H.filter fun h => P (t+h)).card := by
  exact ⟨A,avoid,eventually_avoids,sparse,fun _ ad M => many_hits ad M⟩

end Gap12
#print axioms Gap12.barrier
