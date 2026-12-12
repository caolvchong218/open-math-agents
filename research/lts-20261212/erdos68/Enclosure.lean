import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic
import Farey

namespace Erdos68Certificate

noncomputable def term (n : ℕ) : ℝ := 1 / ((n + 2).factorial - 1 : ℝ)

lemma term_pos (n : ℕ) : 0 < term n := by
  unfold term
  have h : (1 : ℝ) < (n + 2).factorial := by simp
  exact one_div_pos.mpr (sub_pos.mpr h)

lemma term_step (n : ℕ) : term (n + 1) < term n / 2 := by
  have h : (1 : ℝ) < (n + 2).factorial := by simp
  have hf : ((n + 1 + 2).factorial : ℝ) =
      ((n : ℝ) + 3) * ((n + 2).factorial : ℝ) := by
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, Nat.factorial_succ]
    push_cast
    ring
  unfold term
  rw [div_div]
  apply one_div_lt_one_div_of_lt (by nlinarith)
  rw [hf]
  have hn : (0 : ℝ) ≤ n := by positivity
  nlinarith

lemma tail_domination (N j : ℕ) :
    term (N + j) ≤ term N * (1 / 2 : ℝ) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      term (N + (j + 1)) ≤ term (N + j) / 2 := by
        simpa only [Nat.add_assoc] using (term_step (N + j)).le
      _ ≤ (term N * (1 / 2 : ℝ) ^ j) / 2 := div_le_div_of_nonneg_right ih (by norm_num)
      _ = term N * (1 / 2 : ℝ) ^ (j + 1) := by rw [pow_succ]; ring

lemma tail_summable (N : ℕ) : Summable (fun j : ℕ => term (N + j)) := by
  have hg := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (term N)
  exact Summable.of_nonneg_of_le (fun j => (term_pos (N + j)).le)
    (tail_domination N) hg

/-- The omitted tail starting at the actual factorial index N+2 is positive
and strictly smaller than twice its first summand. -/
theorem strict_tail_bound (N : ℕ) :
    0 < ∑' j : ℕ, term (N + j) ∧
    (∑' j : ℕ, term (N + j)) < 2 / ((N + 2).factorial - 1 : ℝ) := by
  have hs := tail_summable N
  have hg := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (term N)
  constructor
  · exact hs.tsum_pos (fun j => (term_pos (N + j)).le) 0 (term_pos (N + 0))
  · have hstrict : term (N + 1) < term N * (1 / 2 : ℝ) ^ 1 := by
      simpa only [pow_one, div_eq_mul_inv, one_mul] using term_step N
    have ht := Summable.tsum_lt_tsum (tail_domination N) hstrict hs hg
    have heq : (∑' j : ℕ, term N * (1 / 2 : ℝ) ^ j) = 2 * term N := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
      ring
    rw [heq] at ht
    simpa only [term, mul_one_div] using ht

noncomputable def total : ℝ := ∑' n : ℕ, term n

/-- A rigorous enclosure of the complete infinite series by a finite partial
sum and an explicit positive error. -/
theorem partial_sum_enclosure (N : ℕ) :
    (∑ j ∈ Finset.range N, term j) < total ∧
    total < (∑ j ∈ Finset.range N, term j) + 2 / ((N + 2).factorial - 1 : ℝ) := by
  have hs : Summable term := by simpa using tail_summable 0
  have heq := hs.sum_add_tsum_nat_add N
  have ht : 0 < ∑' j : ℕ, term (j + N) ∧
      (∑' j : ℕ, term (j + N)) < 2 / ((N + 2).factorial - 1 : ℝ) := by
    simpa only [Nat.add_comm N] using strict_tail_bound N
  change (∑ j ∈ Finset.range N, term j) < ∑' n, term n ∧ _
  unfold total
  constructor <;> linarith [ht.1, ht.2]

def lowerBound (D N : ℕ) : ℕ :=
  ∑ j ∈ Finset.range N, D / ((j + 2).factorial - 1)

def upperBound (D N : ℕ) : ℕ :=
  lowerBound D N + N + (2 * D) / ((N + 2).factorial - 1) + 1

lemma term_floor (D n : ℕ) :
    ⌊(D : ℝ) * term n⌋₊ = D / ((n + 2).factorial - 1) := by
  have hf : ((((n + 2).factorial - 1 : ℕ) : ℝ)) =
      ((n + 2).factorial : ℝ) - 1 := by
    rw [Nat.cast_sub (by have := Nat.factorial_pos (n + 2); omega), Nat.cast_one]
  unfold term
  rw [mul_one_div, ← hf]
  exact Nat.floor_div_eq_div D ((n + 2).factorial - 1)

lemma rounded_partial_bounds (D N : ℕ) :
    (lowerBound D N : ℝ) ≤ (D : ℝ) * (∑ j ∈ Finset.range N, term j) ∧
    (D : ℝ) * (∑ j ∈ Finset.range N, term j) ≤ (lowerBound D N : ℝ) + N := by
  have hfloor (j : ℕ) := term_floor D j
  have hlow (j : ℕ) : ((D / ((j + 2).factorial - 1) : ℕ) : ℝ) ≤ (D : ℝ) * term j := by
    rw [← hfloor j]
    exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg D) (term_pos j).le)
  have hupp (j : ℕ) : (D : ℝ) * term j ≤ ((D / ((j + 2).factorial - 1) : ℕ) : ℝ) + 1 := by
    rw [← hfloor j]
    exact (Nat.lt_floor_add_one ((D : ℝ) * term j)).le
  constructor
  · simpa [lowerBound, Nat.cast_sum, Finset.mul_sum] using
      Finset.sum_le_sum (fun j (_ : j ∈ Finset.range N) => hlow j)
  · simpa [lowerBound, Nat.cast_sum, Finset.mul_sum, Finset.sum_add_distrib] using
      Finset.sum_le_sum (fun j (_ : j ∈ Finset.range N) => hupp j)

/-- The exact fixed-point enclosure used by the Python certificate, with both
endpoints given by finite sums and natural-number divisions. -/
theorem fixed_point_enclosure (D N : ℕ) (hD : 0 < D) :
    (lowerBound D N : ℝ) < (D : ℝ) * total ∧
    (D : ℝ) * total < (upperBound D N : ℝ) := by
  have hDreal : (0 : ℝ) < D := by exact_mod_cast hD
  have hp := partial_sum_enclosure N
  have hr := rounded_partial_bounds D N
  have hlow := mul_lt_mul_of_pos_left hp.1 hDreal
  have hupp := mul_lt_mul_of_pos_left hp.2 hDreal
  have hround := Nat.lt_floor_add_one (((2 * D : ℕ) : ℝ) * term N)
  rw [term_floor] at hround
  have htail : (D : ℝ) * (2 / ((N + 2).factorial - 1 : ℝ)) <
      (((2 * D) / ((N + 2).factorial - 1) : ℕ) : ℝ) + 1 := by
    simpa [term, Nat.cast_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hround
  constructor
  · exact hr.1.trans_lt hlow
  · unfold upperBound
    push_cast
    nlinarith [hr.2]

/-- An end-to-end certificate theorem: only finite natural-number equalities
and inequalities remain to obtain a denominator bound for the original sum. -/
theorem denominator_from_certificate
    (D N a b c d p q : ℕ)
    (hD : 0 < D) (hb : 0 < b) (hd : 0 < d) (hq : 0 < q)
    (hdet : b * c = a * d + 1)
    (hleft : a * D ≤ lowerBound D N * b)
    (hright : upperBound D N * d ≤ c * D)
    (hS : total = (p : ℝ) / q) :
    b + d ≤ q := by
  have ht := fixed_point_enclosure D N hD
  rw [hS] at ht
  have hdiv : (D : ℝ) * ((p : ℝ) / q) = ((p : ℝ) * D) / q := by ring
  rw [hdiv] at ht
  have hqreal : (0 : ℝ) < q := by exact_mod_cast hq
  have hp : lowerBound D N * q < p * D := by
    exact_mod_cast (lt_div_iff₀ hqreal).mp ht.1
  have hu : p * D < upperBound D N * q := by
    exact_mod_cast (div_lt_iff₀ hqreal).mp ht.2
  exact denominator_ge_sum_of_enclosure a b c d p q
    (lowerBound D N) (upperBound D N) D hD hb hd hdet hleft hright hp hu

theorem total_gt_one : 1 < total := by
  have h := (partial_sum_enclosure 1).1
  norm_num [term] at h
  exact h

/-- The same certificate also applies to an arbitrary integer numerator. -/
theorem integer_denominator_from_certificate
    (D N a b c d q : ℕ) (p : ℤ)
    (hD : 0 < D) (hb : 0 < b) (hd : 0 < d) (hq : 0 < q)
    (hdet : b * c = a * d + 1)
    (hleft : a * D ≤ lowerBound D N * b)
    (hright : upperBound D N * d ≤ c * D)
    (hS : total = (p : ℝ) / q) :
    b + d ≤ q := by
  have hqreal : (0 : ℝ) < q := by exact_mod_cast hq
  have hp_real : (0 : ℝ) ≤ p := by
    have ht : (0 : ℝ) < (p : ℝ) / q := by rw [← hS]; linarith [total_gt_one]
    exact ((div_pos_iff.mp ht).resolve_right (by intro h; linarith [h.2])).1.le
  have hp : 0 ≤ p := by exact_mod_cast hp_real
  have hnat : ((p.toNat : ℕ) : ℝ) = (p : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hp
  apply denominator_from_certificate D N a b c d p.toNat q hD hb hd hq hdet hleft hright
  simpa only [hnat] using hS

end Erdos68Certificate
