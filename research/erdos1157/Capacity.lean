import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-! The numerical upper bound for the linear range of Erdős 1157.
The component decomposition and its geometric capacity condition
are supplied as hypotheses. d denotes r−1. -/
open Finset
namespace LinearRange
theorem component_bound {ι : Type*} [DecidableEq ι]
    (C : Finset ι) (f : ι → ℕ) (n d s t q a E E₀ δ : ℕ)
    (hs : s = q*t+a+1) (ha : a < t) (hn : d*s+t ≤ n)
    (hE : E = E₀ + ∑ i ∈ C, f i)
    (hv : d*E + C.card ≤ n+δ)
    (hcapacity : ∀ B ⊆ C, B.card ≤ t+δ → E₀ + (∑ i ∈ B, f i) < s) :
    E ≤ (q*n+a)/(d*q+1) := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < d*q+1)).mpr
  by_cases he : E < s
  · have h1 := Nat.mul_le_mul_right (d*q+1) (show E+1 ≤ s by omega)
    have h2 := Nat.mul_le_mul_left q hn
    nlinarith only [h1,h2,hs,Nat.zero_le (d*q)]
  have hc : t+δ < C.card := by
    by_contra! h
    have := hcapacity C Subset.rfl h
    omega
  let L := C.filter (fun i => q < f i)
  have hl : L.card < t := by
    by_contra! h
    obtain ⟨T,hT,ht⟩ := exists_subset_card_eq h
    have small := hcapacity T (hT.trans (filter_subset _ _)) (by omega)
    have big : t*(q+1) ≤ ∑ i ∈ T, f i := by
      rw [← ht]
      calc
        _ = ∑ _i ∈ T, (q+1) := by simp
        _ ≤ _ := sum_le_sum (fun i hi => (mem_filter.mp (hT hi)).2)
    nlinarith only [hs,ha,small,big,Nat.zero_le E₀]
  obtain ⟨B,hLB,hBC,hcard⟩ := exists_subsuperset_card_eq
    (show L ⊆ C from filter_subset _ _) (show L.card ≤ t+δ by omega) hc.le
  have hr : (∑ i ∈ C \ B, f i) ≤ (C \ B).card*q := by
    calc
      _ ≤ ∑ _i ∈ C \ B, q := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hm,hn'⟩ := mem_sdiff.mp hi
        by_contra! hiq
        exact hn' (hLB (mem_filter.mpr ⟨hm,hiq⟩))
      _ = _ := by simp
  have hsum : (∑ i ∈ C \ B, f i) + (∑ i ∈ B, f i) = ∑ i ∈ C, f i :=
    sum_sdiff hBC
  have htotal : (C \ B).card + (t+δ) = C.card := by
    rw [card_sdiff_of_subset hBC,hcard]; omega
  have htop := hcapacity B hBC hcard.le
  have hx := Nat.mul_le_mul_left q hv
  have hy := congrArg (fun z => q*z) htotal
  nlinarith only [hE,hr,hsum,hs,htop,hx,hy]

#print axioms component_bound
end LinearRange
