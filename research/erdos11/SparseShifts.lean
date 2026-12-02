import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card

/-! A finite CRT estimate for the subset-product argument in Erdős 11. -/
open Finset
namespace SparseShifts
theorem extract (S : Finset ℕ) (K : ℕ) (hK : 0 < K)
    (hmax : ∀ p ∈ S, p ≤ K^2) (hbig : K ≤ ∏ p ∈ S, p) :
    ∃ T ⊆ S, K ≤ ∏ p ∈ T, p ∧ (∏ p ∈ T, p) ≤ K^2 := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨∅, Subset.rfl, hbig, ?_⟩
    simp only [prod_empty, pow_two]
    exact Nat.mul_le_mul hK hK
  | @insert p S hp ih =>
    by_cases h : K ≤ p
    · exact ⟨{p}, by simp, by simpa, by simpa using hmax p (mem_insert_self ..)⟩
    by_cases hs : K ≤ ∏ i ∈ S, i
    · obtain ⟨T, ht, h1, h2⟩ := ih (fun i hi => hmax i (mem_insert_of_mem hi)) hs
      exact ⟨T, ht.trans (subset_insert _ _), h1, h2⟩
    refine ⟨insert p S, Subset.rfl, hbig, ?_⟩
    rw [prod_insert hp, pow_two]
    exact Nat.mul_le_mul (le_of_not_ge h) (le_of_not_ge hs)

theorem mod_product (S : Finset ℕ) (x y : ℕ)
    (hc : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Nat.Coprime (p^2) (q^2))
    (h : ∀ p ∈ S, Nat.ModEq (p^2) x y) :
    Nat.ModEq ((∏ p ∈ S, p)^2) x y := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | @insert p S hp ih =>
    have hn : Nat.Coprime (p^2) ((∏ q ∈ S, q)^2) := by
      rw [← Finset.prod_pow]
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact hc p (mem_insert_self ..) q (mem_insert_of_mem hq) (fun e => hp (e ▸ hq))
    rw [prod_insert hp, mul_pow, ← Nat.modEq_and_modEq_iff_modEq_mul hn]
    exact ⟨h p (mem_insert_self ..), ih
      (fun a ha b hb => hc a (mem_insert_of_mem ha) b (mem_insert_of_mem hb))
      (fun a ha => h a (mem_insert_of_mem ha))⟩

theorem local_count (S H F : Finset ℕ) (X : ℕ)
    (hc : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Nat.Coprime (p^2) (q^2))
    (hf : ∀ x ∈ F, x ≤ X ∧ ∀ p ∈ S, ∃ a ∈ H, Nat.ModEq (p^2) x a) :
    F.card ≤ (X / (∏ p ∈ S, p)^2 + 1) * H.card^S.card := by
  classical
  let M := (∏ p ∈ S, p)^2
  let code (x : ℕ) : ℕ × (↥S → ℕ) := (x / M, fun p => x % p.val^2)
  let targets := Fintype.piFinset (fun p : ↥S => H.image (fun a => a % p.val^2))
  have hi : Function.Injective code := by
    intro x y e
    have hdiv : x/M = y/M := congrArg Prod.fst e
    have hmod : x%M = y%M := mod_product S x y hc (by
      intro p hp
      exact congrFun (congrArg Prod.snd e) ⟨p,hp⟩)
    calc
      x = x % M + M * (x / M) := (Nat.mod_add_div x M).symm
      _ = y % M + M * (y / M) := by rw [hdiv, hmod]
      _ = y := Nat.mod_add_div y M
  have hsub : F.image code ⊆ (range (X/M+1)) ×ˢ targets := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hx1,hx2⟩ := hf x hx
    apply mem_product.mpr
    refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hx1)), ?_⟩
    apply Fintype.mem_piFinset.mpr
    intro p
    obtain ⟨a,ha,he⟩ := hx2 p.val p.property
    exact mem_image.mpr ⟨a,ha,he.symm⟩
  have ht : targets.card ≤ H.card^S.card := by
    unfold targets
    rw [Fintype.card_piFinset]
    calc
      _ ≤ ∏ _p : ↥S, H.card := Finset.prod_le_prod' (fun _ _ => card_image_le)
      _ = _ := by simp
  have hb := card_le_card hsub
  rw [card_image_of_injective _ hi, card_product, card_range] at hb
  exact hb.trans (Nat.mul_le_mul_left _ ht)

theorem sparse_count (P H F : Finset ℕ) (X K : ℕ) (hK : 0 < K)
    (hc : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Nat.Coprime (p^2) (q^2))
    (hmax : ∀ p ∈ P, p ≤ K^2)
    (hf : ∀ x ∈ F, x ≤ X ∧ ∃ S ⊆ P, K ≤ ∏ p ∈ S, p ∧
      ∀ p ∈ S, ∃ a ∈ H, Nat.ModEq (p^2) x a) :
    F.card ≤ ∑ T ∈ P.powerset.filter
      (fun T => K ≤ ∏ p ∈ T, p ∧ (∏ p ∈ T, p) ≤ K^2),
      (X / (∏ p ∈ T, p)^2 + 1) * H.card^T.card := by
  classical
  let B := P.powerset.filter (fun T => K ≤ ∏ p ∈ T, p ∧ (∏ p ∈ T, p) ≤ K^2)
  let Y (T : Finset ℕ) := F.filter (fun x => ∀ p ∈ T, ∃ a ∈ H, Nat.ModEq (p^2) x a)
  have hs : F ⊆ B.biUnion Y := by
    intro x hx
    obtain ⟨_,S,hs,hlarge,hh⟩ := hf x hx
    obtain ⟨T,ht,h1,h2⟩ := extract S K hK (fun p hp => hmax p (hs hp)) hlarge
    refine mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨mem_powerset.mpr (ht.trans hs),h1,h2⟩,?_⟩
    exact mem_filter.mpr ⟨hx,fun p hp => hh p (ht hp)⟩
  refine ((card_le_card hs).trans card_biUnion_le).trans ?_
  apply sum_le_sum
  intro T hT
  have ht : T ⊆ P := mem_powerset.mp (mem_filter.mp hT).1
  refine local_count T H (Y T) X (fun p hp q hq => hc p (ht hp) q (ht hq)) ?_
  intro x hx
  obtain ⟨hx,hh⟩ := mem_filter.mp hx
  exact ⟨(hf x hx).1,hh⟩

#print axioms sparse_count

/-- A coefficient congruent to the same target up to a power of two
has the same d-th power modulo q when 2^d is one modulo q. -/
theorem power_residue {q d c n i : ℕ}
    (hd : Nat.ModEq q (2^d) 1) (h : Nat.ModEq q n (c * 2^i)) :
    Nat.ModEq q (n^d) (c^d) := by
  refine (h.pow d).trans ?_
  rw [mul_pow, ← pow_mul, Nat.mul_comm i d, pow_mul]
  simpa using (hd.pow i).mul_left (c^d)

/-- One active coefficient per group if pairwise gcds are small.
The integer m can be a cyclotomic value, supplied separately. -/
theorem coset_count (C : Finset ℕ) (q d m k n : ℕ) (group : ℕ → ℕ)
    (hm : 0 < m) (hq : q ∣ m) (hd : Nat.ModEq q (2^d) 1)
    (hg : ∀ c ∈ C, group c < k)
    (hs : ∀ a ∈ C, ∀ b ∈ C, a < b → group a = group b →
      Nat.gcd m (b^d-a^d) < q)
    (ha : ∀ c ∈ C, ∃ i : ℕ, Nat.ModEq q n (c*2^i)) :
    C.card ≤ k := by
  have no_pair (a : ℕ) (h₁ : a ∈ C) (b : ℕ) (h₂ : b ∈ C)
      (hab : a < b) (he : group a = group b) : False := by
    obtain ⟨i,hi⟩ := ha a h₁
    obtain ⟨j,hj⟩ := ha b h₂
    have hpow := (power_residue hd hi).symm.trans (power_residue hd hj)
    have hdiv := Nat.dvd_gcd hq hpow.dvd'
    have hpos : 0 < Nat.gcd m (b^d-a^d) := Nat.gcd_pos_of_pos_left _ hm
    exact (not_le_of_gt (hs a h₁ b h₂ hab he)) (Nat.le_of_dvd hpos hdiv)
  have hinj : Set.InjOn group (↑C) := by
    intro a ha' b hb' he
    rcases lt_trichotomy a b with h | h | h
    · exact (no_pair a ha' b hb' h he).elim
    · exact h
    · exact (no_pair b hb' a ha' h he.symm).elim
  have hsub : C.image group ⊆ range k := by
    intro y hy
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (hg c hc)
  simpa [card_image_of_injOn hinj] using card_le_card hsub
#print axioms coset_count
end SparseShifts
