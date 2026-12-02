import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Real.Irrational

open Filter Topology Asymptotics
namespace Erdos713

def monomial (f : ℕ → ℝ) (p : ℕ × ℕ) (n : ℕ) : ℝ := (n:ℝ)^p.1 * f n ^ p.2

def weight (α : ℝ) (p : ℕ × ℕ) : ℝ := (p.1:ℝ) + α * p.2

variable {α c δ : ℝ} {f : ℕ → ℝ} {p q : ℕ × ℕ}

/-- Equality of two distinct weights would express the exponent as a ratio of integers. -/
theorem weight_injective (ha : Irrational α) : Function.Injective (weight α) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ he
  change (i:ℝ) + α*j = (k:ℝ) + α*l at he
  by_cases h : j = l
  · subst l
    have hik : i = k := Nat.cast_injective (add_right_cancel he)
    rw [hik]
  · have hd : (j:ℝ) - l ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne h)
    exfalso
    apply ha.ne_rational ((k:ℤ)-i) ((j:ℤ)-l)
    push_cast
    apply (eq_div_iff hd).mpr
    linarith

/-- Divide each monomial by its predicted power of n. -/
theorem monomial_limit (hf : IsEquivalent atTop f (fun n : ℕ => c*(n:ℝ)^α))
    (p : ℕ × ℕ) :
    Tendsto (fun n : ℕ => monomial f p n / (n:ℝ)^weight α p) atTop (𝓝 (c^p.2)) := by
  obtain ⟨φ,hφ,he⟩ := hf.exists_eq_mul
  have ht := (hφ.mul_const c).pow p.2
  rw [one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [he, eventually_gt_atTop 0] with n hn hn0
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn0
  apply (eq_div_iff (Real.rpow_pos_of_pos hp _).ne').mpr
  change f n = φ n * (c * (n:ℝ)^α) at hn
  rw [monomial, hn, weight, Real.rpow_add hp, Real.rpow_mul hp.le]
  simp only [Real.rpow_natCast, mul_pow]
  ring

/-- Any power smaller than the weight gap can be absorbed in the monomial ratio. -/
theorem power_saving (hc : 0 < c) (hf : IsEquivalent atTop f (fun n : ℕ => c*(n:ℝ)^α))
    (hδ : δ + weight α p < weight α q) :
    Tendsto (fun n : ℕ => (n:ℝ)^δ * (monomial f p n / monomial f q n)) atTop (𝓝 0) := by
  have ht := (monomial_limit hf p).div (monomial_limit hf q) (pow_ne_zero _ hc.ne')
  have hs := (tendsto_rpow_neg_atTop (sub_pos.mpr hδ)).comp tendsto_natCast_atTop_atTop
  have hm := hs.mul ht
  rw [zero_mul] at hm
  refine hm.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  simp only [Function.comp_apply, Pi.div_apply, neg_sub, Real.rpow_sub hp, Real.rpow_add hp]
  field_simp

theorem monomial_pos (hc : 0 < c) (hf : IsEquivalent atTop f (fun n : ℕ => c*(n:ℝ)^α)) :
    ∀ᶠ n : ℕ in atTop, ∀ p, 0 < monomial f p n := by
  obtain ⟨φ,hφ,he⟩ := hf.exists_eq_mul
  filter_upwards [he, hφ.eventually (lt_mem_nhds zero_lt_one), eventually_gt_atTop 0]
    with n hn hφn hn0 p
  change f n = φ n * (c * (n:ℝ)^α) at hn
  rw [monomial, hn]
  positivity

private theorem finite_gap (S : Finset (ℕ × ℕ)) (α : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ S, ∀ q ∈ S, weight α p < weight α q →
      δ + weight α p < weight α q := by
  have H : ∀ᶠ δ : ℝ in 𝓝 0, ∀ p ∈ S, ∀ q ∈ S,
      weight α p < weight α q → δ + weight α p < weight α q := by
    simp only [eventually_all_finset]
    intro p _ q _
    by_cases h : weight α p < weight α q
    · filter_upwards [gt_mem_nhds (sub_pos.mpr h)] with δ hd _
      linarith
    · exact Eventually.of_forall fun _ hh => (h hh).elim
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  exact (hp.and (H.filter_mono nhdsWithin_le_nhds)).exists

/-- Uniform dominance of a unique leading monomial from a finite set.
Both the leading index and the real coefficients may vary with n. -/
theorem uniform_dominance (hc : 0 < c) (hf : IsEquivalent atTop f (fun n : ℕ => c*(n:ℝ)^α))
    (S : Finset (ℕ × ℕ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ q ∈ S, ∀ A : (ℕ × ℕ) → ℝ,
      (∀ p ∈ S.erase q, A p ≠ 0 → weight α p < weight α q) →
      (∀ p ∈ S.erase q, |A p| ≤ |A q| * (n:ℝ)^δ) →
      (∑ p ∈ S.erase q, |A p * monomial f p n|) ≤ ε * |A q * monomial f q n| := by
  obtain ⟨δ,hδ,hgap⟩ := finite_gap S α
  refine ⟨δ,hδ,?_⟩
  intro ε he
  let e := ε / (S.card + 1 : ℝ)
  have he' : 0 < e := by unfold e; positivity
  have hr : ∀ᶠ n : ℕ in atTop, ∀ p ∈ S, ∀ q ∈ S, weight α p < weight α q →
      (n:ℝ)^δ * (monomial f p n / monomial f q n) ≤ e := by
    simp only [eventually_all_finset]
    intro p hp q hq
    by_cases h : weight α p < weight α q
    · have ht := power_saving hc hf (hgap p hp q hq h)
      exact (ht.eventually (gt_mem_nhds he')).mono fun _ h' _ => h'.le
    · exact Eventually.of_forall fun _ hh => (h hh).elim
  filter_upwards [hr, monomial_pos hc hf] with n hn hpos q hq A hw hA
  have hterm (p) (hp : p ∈ S.erase q) :
      |A p * monomial f p n| ≤ e * |A q * monomial f q n| := by
    by_cases hz : A p = 0
    · rw [hz, zero_mul, abs_zero]
      positivity
    have hh := hn p (Finset.mem_of_mem_erase hp) q hq (hw p hp hz)
    rw [← mul_div_assoc, div_le_iff₀ (hpos q)] at hh
    rw [abs_mul, abs_mul, abs_of_pos (hpos p), abs_of_pos (hpos q)]
    calc
      _ ≤ (|A q| * (n:ℝ)^δ) * monomial f p n :=
        mul_le_mul_of_nonneg_right (hA p hp) (hpos p).le
      _ ≤ _ := by rw [mul_assoc, mul_left_comm e]; exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)
  have hec : ((S.erase q).card:ℝ) * e ≤ ε := calc
    _ ≤ (S.card + 1 : ℝ) * e := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Finset.card_le_card (Finset.erase_subset q S)).trans (Nat.le_succ _)) he'.le
    _ = ε := mul_div_cancel₀ ε (by positivity)
  calc
    _ ≤ ∑ _p ∈ S.erase q, e * |A q * monomial f q n| := Finset.sum_le_sum hterm
    _ = ((S.erase q).card:ℝ) * e * |A q * monomial f q n| := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hec (abs_nonneg _)

#print axioms weight_injective
#print axioms power_saving
#print axioms uniform_dominance
end Erdos713




open Filter Topology Asymptotics Finset
namespace Erdos713

/-- All nonzero integer polynomials on these bidegrees, even with
changing coefficients of sufficiently small power height, avoid cancellation. -/
theorem rigidity {f : ℕ → ℝ} {α c : ℝ} (ha : Irrational α) (hc : 0 < c)
    (hf : IsEquivalent atTop f (fun n : ℕ => c*(n:ℝ)^α)) (S : Finset (ℕ × ℕ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ A : (ℕ × ℕ) → ℤ,
      (∃ p ∈ S, A p ≠ 0) → (∀ p ∈ S, |(A p:ℝ)| ≤ (n:ℝ)^δ) →
      (∑ p ∈ S, |(A p:ℝ)*monomial f p n|) <
        2 * |∑ p ∈ S, (A p:ℝ)*monomial f p n| := by
  classical
  obtain ⟨δ,hδ,hd⟩ := uniform_dominance hc hf S
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hd (1/4) (by norm_num), monomial_pos hc hf] with n hdom hpos A hA hb
  let T := S.filter (fun p => A p ≠ 0)
  have ht : T.Nonempty := by
    obtain ⟨p,hp,hne⟩ := hA
    exact ⟨p,mem_filter.2 ⟨hp,hne⟩⟩
  obtain ⟨q,hq,hmax⟩ := T.exists_max_image (weight α) ht
  obtain ⟨hqS,hq0⟩ := mem_filter.mp hq
  have hq1 : (1:ℝ) ≤ |(A q:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |A q| by have := abs_pos.mpr hq0; omega)
  let v (p : ℕ × ℕ) := (A p:ℝ)*monomial f p n
  have hsum : (∑ p ∈ S.erase q, |v p|) ≤ 1/4 * |v q| := by
    apply hdom q hqS (fun p => (A p:ℝ))
    · intro p hp hn
      obtain ⟨hne,hpS⟩ := mem_erase.1 hp
      have hh : A p ≠ 0 := by exact_mod_cast hn
      exact lt_of_le_of_ne (hmax p (mem_filter.2 ⟨hpS,hh⟩)) ((weight_injective ha).ne hne)
    · intro p hp
      exact (hb p (mem_of_mem_erase hp)).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) hq1)
  have hv : 0 < |v q| := by
    dsimp [v]
    rw [abs_mul,abs_of_pos (hpos q)]
    exact mul_pos (lt_of_lt_of_le zero_lt_one hq1) (hpos q)
  have he := sum_erase_add S v hqS
  have he' := sum_erase_add S (fun p => |v p|) hqS
  have htri : |v q| ≤ |∑ p ∈ S, v p| + |∑ p ∈ S.erase q, v p| := by
    rw [← he]
    simpa using abs_sub ((∑ p ∈ S.erase q, v p) + v q) (∑ p ∈ S.erase q, v p)
  have hbound := abs_sum_le_sum_abs v (S.erase q)
  change (∑ p ∈ S, |v p|) < 2 * |∑ p ∈ S, v p|
  linarith

end Erdos713
#print axioms Erdos713.rigidity
