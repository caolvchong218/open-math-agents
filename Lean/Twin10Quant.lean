import Twin10Blocks
import Twin10Small

/-! A quantitative consequence and a check of the finite initial segment. -/
namespace Twin10
open Finset

theorem from_two (n : ℕ) (lo : 1 < n) (hi : n ≤ 1024) : Success n := by
  by_cases h : n ≤ 6
  · exact through6 n lo h
  exact through1024 n (by omega) hi

def centres (b : ℕ) : Finset ℕ :=
  (range b).filter fun t => Nat.Prime (t-1) ∧ Nat.Prime (t+1)

lemma shell {n : ℕ} (h : Success n) :
    ∃ t ∈ centres (5^(n+n)), 5^n ≤ t := by
  obtain ⟨k,hk,l,r⟩ := h
  have lt : k < 5^n := by
    by_contra! eq
    rw [Nat.sub_eq_zero_of_le eq,zero_mul,Nat.zero_sub] at l
    exact Nat.not_prime_zero l
  have size : (5^n-k)*5^n < 5^(n+n) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by decide) _)
  refine ⟨_,mem_filter.mpr ⟨mem_range.mpr size,l,r⟩,?_⟩
  exact Nat.le_mul_of_pos_left _ (by omega)

/-- Every doubling of the exponent starts a disjoint interval of centres.
The hypothesis only needs to hold at the m sampled exponents. -/
theorem many (m : ℕ) (h : ∀ i < m, Success (7*2^i)) :
    m ≤ (centres (5^(7*2^m))).card := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have q := ih (fun i hi => h i (by omega))
    let r := 7*2^m
    have expo : 7*2^(m+1) = r+r := by unfold r; ring
    rw [expo]
    obtain ⟨t,ht,lo⟩ := shell (h m (by omega))
    have nt : t ∉ centres (5^r) :=
      fun e => not_lt.mpr lo (mem_range.mp (mem_filter.mp e).1)
    have inc : insert t (centres (5^r)) ⊆ centres (5^(r+r)) := by
      apply insert_subset ht
      intro u hu
      obtain ⟨ub,win⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp ub).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))),win⟩
    have le := card_le_card inc
    rw [card_insert_of_notMem nt] at le
    exact (Nat.add_le_add_right q 1).trans le

end Twin10
#print axioms Twin10.from_two
#print axioms Twin10.many
