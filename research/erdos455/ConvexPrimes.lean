import FormalConjectures.ErdosProblems.«455»

/-! Inspired by the chain-count approach of https://satoru.net/math/455/
(section 5). Overlap allows us to count distinct starting primes. H1 is
deterministic. H2 concerns only finite chains, with arbitrary continuation
of the function a beyond k+1. The scarcity in H2 is unproved. -/

namespace OMA.R_Erdos455_erdos_455_R3
open Filter

def H1 : Prop :=
  ∀ (q : ℕ → ℕ), StrictMono q → Monotone (fun i => q (i+1) - q i) →
  ∀ C n k : ℕ, 4*(k+1) ≤ n → q n ≤ C*n^2 →
  ∃ F : Finset ℕ, n ≤ 8*F.card ∧ ∀ i ∈ F, 1 ≤ i ∧ i+k+1 ≤ n ∧
    q (i+k+1) - q (i+k) ≤ 2*C*n ∧
    (q (i+k+1) - q (i+k)) - (q (i+1) - q i) ≤ 16*C*k

def H2 : Prop :=
  ∀ C : ℕ, ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, k ≤ Nat.sqrt n ∧ 4*(k+1) ≤ n ∧
    ∀ S : Finset ℕ, (∀ x ∈ S, ∃ a : ℕ → ℕ, a 0 = x ∧ a (k+1) ≤ C*n^2 ∧
      (∀ j ≤ k+1, (a j).Prime) ∧ (∀ j ≤ k, a j < a (j+1)) ∧
      (∀ j < k, a (j+1) - a j ≤ a (j+2) - a (j+1)) ∧
      a (k+1) - a k ≤ 2*C*n ∧ (a (k+1) - a k) - (a 1 - a 0) ≤ 16*C*k) →
      8*S.card < n

theorem main : H1 → H2 → type_of% @Erdos455.erdos_455 := by
  intro hw hs q hq hp
  have hd : Monotone (fun i => q (i+1) - q i) :=
    monotone_nat_of_le_succ (fun i => (hp i).2)
  refine tendsto_atTop.mpr ?_
  intro b
  obtain ⟨C, hC⟩ := exists_nat_gt b
  filter_upwards [hs C, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  obtain ⟨k, _, hk, hrare⟩ := hn
  have hlarge : C*n^2 < q n := by
    by_contra! hsmall
    obtain ⟨F, hF, hgood⟩ := hw q hq hd C n k hk hsmall
    have hbad : 8*(F.image q).card < n := by
      apply hrare
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨_, hend, hgap, hspread⟩ := hgood i hi
      refine ⟨fun j => q (i+j), rfl, ?_, fun j _ => (hp (i+j)).1, ?_, ?_, ?_, ?_⟩
      · exact (hq.monotone (by omega)).trans hsmall
      · intro j _
        exact hq (by omega)
      · intro j _
        simpa only [Nat.add_assoc] using (hp (i+j)).2
      · simpa only [Nat.add_assoc] using hgap
      · simpa only [Nat.add_assoc, Nat.add_zero] using hspread
    rw [Finset.card_image_of_injective _ hq.injective] at hbad
    omega
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn1
  apply le_trans hC.le
  apply (le_div_iff₀ (sq_pos_of_pos hnpos)).2
  exact_mod_cast hlarge.le

end OMA.R_Erdos455_erdos_455_R3



/-
# Many overlapping windows of low gap variation in a convex sequence

Section 5 of https://satoru.net/math/455/ counts disjoint blocks. Summing
gap variations over all starting positions avoids losing a factor of the
block length. This estimate requires no primality assumption.
-/
namespace Erdos455
open Finset

abbrev gap (q : ℕ → ℕ) (i : ℕ) := q (i+1) - q i

private lemma early_gap (q : ℕ → ℕ) (hq : StrictMono q) (hd : Monotone (gap q))
    {C n i : ℕ} (h : q n ≤ C*n^2) (hn : 0<n) (hi : 2*i ≤ n) :
    gap q i ≤ 2*C*n := by
  have hl (j : ℕ) : j*gap q i ≤ q (i+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hh := hd (show i ≤ i+j by omega)
      have hm : q (i+j) ≤ q (i+j+1) := hq.monotone (by omega)
      rw [Nat.succ_mul, ← Nat.add_assoc]
      change gap q i ≤ q (i+j+1) - q (i+j) at hh
      omega
  have ht := hl (n-i)
  rw [show i+(n-i)=n by omega] at ht
  have hb : n * gap q i ≤ n * (2*C*n) := calc
    _ ≤ (2*(n-i)) * gap q i := Nat.mul_le_mul_right _ (by omega)
    _ = 2*((n-i)*gap q i) := by ring
    _ ≤ 2*(C*n^2) := Nat.mul_le_mul_left _ (ht.trans h)
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hb hn

/-- In the sum of overlapping differences, only the two end blocks remain. -/
theorem variation_sum (u : ℕ → ℕ) (hu : Monotone u) (m k U : ℕ)
    (hb : ∀ j < k, u (m+j) ≤ U) :
    (∑ j ∈ range m, (u (k+j) - u j)) ≤ k*U := by
  have h : (∑ j ∈ range m, (u (k+j) - u j)) + (∑ j ∈ range m, u j) =
      ∑ j ∈ range m, u (k+j) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    exact Nat.sub_add_cancel (hu (by omega))
  have he := sum_range_add u m k
  have he' := sum_range_add u k m
  rw [Nat.add_comm k m] at he'
  have ht : (∑ j ∈ range k, u (m+j)) ≤ k*U := calc
    _ ≤ ∑ _j ∈ range k, U := sum_le_sum (fun j hj => hb j (mem_range.mp hj))
    _ = _ := by simp
  omega

/-- A low quadratic prefix guarantees at least n/8 good windows of k+1 gaps. -/
theorem good_windows (q : ℕ → ℕ) (hq : StrictMono q) (hd : Monotone (gap q))
    (C n k : ℕ) (hk : 4*(k+1) ≤ n) (hn : q n ≤ C*n^2) :
    ∃ F : Finset ℕ, n ≤ 8*F.card ∧ ∀ i ∈ F, 1 ≤ i ∧ i+k+1 ≤ n ∧
      gap q (i+k) ≤ 2*C*n ∧ gap q (i+k) - gap q i ≤ 16*C*k := by
  let m := n/4+1
  let u := fun j => gap q (j+1)
  let Δ := fun j => u (k+j) - u j
  let G := (range m).filter fun j => Δ j ≤ 16*C*k
  let B := (range m).filter fun j => ¬ Δ j ≤ 16*C*k
  have hsize : G.card+B.card = m := by
    unfold G B
    rw [card_filter_add_card_filter_not,card_range]
  have hh (i : ℕ) (hi : i ≤ m+k) : gap q i ≤ 2*C*n :=
    early_gap q hq hd hn (by omega) (by dsimp [m] at hi; omega)
  have hu : Monotone u := fun _ _ h => hd (Nat.add_le_add_right h 1)
  have ht : (∑ j ∈ range m, Δ j) ≤ k*(2*C*n) :=
    variation_sum u hu m k _ (fun j hj => hh _ (by omega))
  have hb : B.card*(16*C*k+1) ≤ k*(2*C*n) := calc
    _ = ∑ _j ∈ B, (16*C*k+1) := by simp
    _ ≤ ∑ j ∈ B, Δ j := sum_le_sum (fun j hj => Nat.lt_of_not_ge (mem_filter.mp hj).2)
    _ ≤ ∑ j ∈ range m, Δ j := sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ _ := ht
  have hB : 8*B.card ≤ n := by
    by_contra! hb'
    have he : k*(2*C*n) ≤ B.card*(16*C*k) := calc
      _ ≤ k*(2*C*(8*B.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb'.le)
      _ = _ := by ring
    rw [mul_add, mul_one] at hb
    omega
  refine ⟨G.image Nat.succ,?_,?_⟩
  · rw [card_image_of_injective _ Nat.succ_injective]
    dsimp [m] at hsize
    omega
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  obtain ⟨hj,hg⟩ := mem_filter.mp hj
  have hj' := mem_range.mp hj
  refine ⟨by omega,by dsimp [m] at hj'; omega,hh _ (by omega),?_⟩
  simpa only [Δ, u, show k+j+1 = j.succ+k by omega] using hg

/-- Strict increase makes the starting values of the good windows distinct. -/
theorem window_starts (q : ℕ → ℕ) (hq : StrictMono q) (hd : Monotone (gap q))
    (C n k : ℕ) (hk : 4*(k+1) ≤ n) (hn : q n ≤ C*n^2) :
    ∃ S : Finset ℕ, n ≤ 8*S.card ∧ ∀ x ∈ S, ∃ i, q i = x ∧ 1 ≤ i ∧ i+k+1 ≤ n ∧
      gap q (i+k) ≤ 2*C*n ∧ gap q (i+k) - gap q i ≤ 16*C*k := by
  obtain ⟨F,hF,h⟩ := good_windows q hq hd C n k hk hn
  refine ⟨F.image q,by simpa only [card_image_of_injective _ hq.injective] using hF,?_⟩
  intro x hx
  obtain ⟨i,hi,he⟩ := mem_image.mp hx
  exact ⟨i,he,h i hi⟩

end Erdos455
namespace OMA.R_Erdos455_erdos_455_R3
theorem finite_windows : H1 := Erdos455.good_windows
theorem of_scarcity : H2 → type_of% @Erdos455.erdos_455 := main finite_windows
#print axioms of_scarcity
end OMA.R_Erdos455_erdos_455_R3

/- Primorial divisibility from repeated gaps in a convex prime sequence. -/

namespace Erdos455
open Finset

/-- The terms at offsets 1 through p exceed p if p ≤ d+1. -/
private lemma small_prime_dvd {x d r p : ℕ} (hp : p.Prime)
    (h : ∀ i ≤ r, (x + i * d).Prime) (hr : p ≤ r) (hd : p ≤ d + 1) : p ∣ d := by
  by_contra hn
  have : Fact p.Prime := ⟨hp⟩
  have hne : (d : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff d p).mp hn
  let w : ZMod p := -(x + d : ZMod p) / d
  let i := w.val + 1
  have hi : i ≤ r := (ZMod.val_lt w).trans_le hr
  have hm : p ∣ x + i * d := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simp only [i, Nat.cast_add, Nat.cast_mul, Nat.cast_one, ZMod.natCast_zmod_val]
    rw [add_mul, show w * d = -(x + d : ZMod p) from div_mul_cancel₀ _ hne]
    ring
  have heq := (Nat.dvd_prime (h i hi)).mp hm
  have hx : 2 ≤ x := by simpa using (h 0 (Nat.zero_le _)).two_le
  have hmul : d ≤ i * d := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have := hp.two_le
  omega

/-- Every prime at most the number of steps divides the step size. -/
theorem prime_dvd_step {x d r p : ℕ} (hd : 0 < d)
    (h : ∀ i ≤ r, (x + i * d).Prime) (hp : p.Prime) (hr : p ≤ r) : p ∣ d := by
  have hrd : r ≤ d := by
    by_contra! hlarge
    obtain ⟨l, hl, hld⟩ := Nat.exists_prime_and_dvd (show d + 1 ≠ 1 by omega)
    have hle : l ≤ d + 1 := Nat.le_of_dvd (Nat.succ_pos _) hld
    have hdiv := small_prime_dvd hl h (hle.trans hlarge) hle
    exact hl.not_dvd_one (by simpa using Nat.dvd_sub hld hdiv)
  exact small_prime_dvd hp h hr (by omega)

/-- A fiber of a monotone sequence of gaps is an interval. -/
theorem prime_dvd_of_multiplicity (q : ℕ → ℕ) (hq : StrictMono q)
    (hp : ∀ i, (q i).Prime) (hm : Monotone (fun i => q (i + 1) - q i))
    {M d p : ℕ} (hprime : p.Prime)
    (hc : p ≤ ((range M).filter (fun i => q (i + 1) - q i = d)).card) : p ∣ d := by
  let T := (range M).filter (fun i => q (i + 1) - q i = d)
  have ht : T.Nonempty := card_pos.mp (hprime.pos.trans_le hc)
  let a := T.min' ht
  let b := T.max' ht
  have ha : q (a + 1) - q a = d := (mem_filter.mp (T.min'_mem ht)).2
  have hb : q (b + 1) - q b = d := (mem_filter.mp (T.max'_mem ht)).2
  have hd : 0 < d := by rw [← ha]; exact Nat.sub_pos_of_lt (hq (by omega))
  have hlen : p ≤ b + 1 - a := by
    rw [← Nat.card_Icc]
    refine hc.trans (card_le_card ?_)
    exact fun i hi => mem_Icc.mpr ⟨min'_le T i hi, le_max' T i hi⟩
  have heq : ∀ i ≤ p, q (a + i) = q a + i * d := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have lo := hm (show a ≤ a + i by omega)
      have up := hm (show a + i ≤ b by omega)
      dsimp only at lo up
      rw [← Nat.add_assoc, Nat.succ_mul, ← Nat.add_assoc, ← ih (by omega)]
      omega
  exact prime_dvd_step hd (fun i hi => (heq i hi) ▸ hp (a + i)) hprime le_rfl

theorem primorial_dvd_of_multiplicity (q : ℕ → ℕ) (hq : StrictMono q)
    (hp : ∀ i, (q i).Prime) (hm : Monotone (fun i => q (i + 1) - q i))
    {M d r : ℕ} (hc : r ≤ ((range M).filter (fun i => q (i + 1) - q i = d)).card) :
    primorial r ∣ d := by
  unfold primorial
  refine prod_primes_dvd _ (fun _ h => (mem_filter.mp h).2.prime) ?_
  intro p h
  obtain ⟨hr, hprime⟩ := mem_filter.mp h
  exact prime_dvd_of_multiplicity q hq hp hm hprime
    ((Nat.le_of_lt_succ (mem_range.mp hr)).trans hc)

/-- Count occurrences of any selected positive gap values by multiplicity layers. -/
theorem count_gap_values_le (q : ℕ → ℕ) (hq : StrictMono q)
    (hp : ∀ i, (q i).Prime) (hm : Monotone (fun i => q (i + 1) - q i))
    (M D : ℕ) (B : Finset ℕ) (hB : B ⊆ Ioc 0 D) :
    ((range M).filter (fun i => q (i + 1) - q i ∈ B)).card ≤
      ∑ r ∈ Ioc 0 M, min B.card (D / primorial r) := by
  let g := fun i => q (i + 1) - q i
  let f := fun d => ((range M).filter (fun i => g i = d)).card
  have hf (d) : f d ≤ M := (card_filter_le _ _).trans_eq (card_range _)
  have he (d) : ((Ioc 0 M).filter (fun r => r ≤ f d)).card = f d := by
    have eq : (Ioc 0 M).filter (fun r => r ≤ f d) = Ioc 0 (f d) := by
      ext r
      simp only [mem_filter, mem_Ioc]
      have := hf d
      omega
    simp [eq]
  calc
    _ = ∑ d ∈ B, f d := (sum_card_fiberwise_eq_card_filter (range M) B g).symm
    _ = ∑ d ∈ B, ∑ r ∈ Ioc 0 M, if r ≤ f d then 1 else 0 := by
      apply sum_congr rfl
      intro d _
      rw [← sum_filter, ← card_eq_sum_ones, he]
    _ = ∑ r ∈ Ioc 0 M, (B.filter (fun d => r ≤ f d)).card := by
      rw [sum_comm]
      simp_rw [card_eq_sum_ones, sum_filter]
    _ ≤ _ := by
      apply sum_le_sum
      intro r _
      refine le_min (card_filter_le _ _) ?_
      rw [← Nat.Ioc_filter_dvd_card_eq_div]
      apply card_le_card
      intro d hd
      obtain ⟨hb, hc⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨hB hb, primorial_dvd_of_multiplicity q hq hp hm hc⟩

#print axioms count_gap_values_le

end Erdos455

/- Removing multiplicities from the growth criterion for convex prime sequences. -/

open Filter Finset Topology
namespace Erdos455

private lemma square_le_primorial (r : ℕ) : r * r ≤ 16 * primorial r := by
  by_cases hr : r < 4
  · have := primorial_pos r
    nlinarith
  obtain ⟨p, hp, hpl, hpu⟩ := Nat.bertrand (r / 4) (by omega)
  obtain ⟨q, hq, hql, hqu⟩ := Nat.bertrand (r / 2) (by omega)
  have hd : p * q ∣ primorial r :=
    ((Nat.coprime_primes hp hq).mpr (by omega)).mul_dvd_of_dvd_of_dvd
      (hp.dvd_primorial_iff.mpr (by omega)) (hq.dvd_primorial_iff.mpr (by omega))
  calc
    _ ≤ (4 * p) * (4 * q) := Nat.mul_le_mul (by omega) (by omega)
    _ = 16 * (p * q) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_dvd (primorial_pos r) hd)

private lemma layer_le (b D m : ℕ) (hm : 0 < m) :
    (min b (D / primorial (m + 1)) : ℕ) ≤
      16 * (D : ℝ) / m - 16 * (D : ℝ) / (m + 1) := by
  have hp : (0 : ℝ) < primorial (m + 1) := Nat.cast_pos.mpr (primorial_pos _)
  have h : (m : ℝ) * (m + 1) ≤ 16 * primorial (m + 1) := by
    exact_mod_cast (Nat.mul_le_mul_right (m + 1) (Nat.le_succ m)).trans
      (square_le_primorial (m + 1))
  calc
    _ ≤ (↑(D / primorial (m + 1)) : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
    _ ≤ (D : ℝ) / primorial (m + 1) := Nat.cast_div_le
    _ ≤ 16 * (D : ℝ) / ((m : ℝ) * (m + 1)) := by
      rw [div_le_div_iff₀ hp (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ D by positivity)]
    _ = _ := by field_simp; ring

/-- Uniform integrability of the multiplicities, with a free cutoff L. -/
theorem gap_count_cutoff (q : ℕ → ℕ) (hq : StrictMono q)
    (hp : ∀ i, (q i).Prime) (hm : Monotone (fun i => q (i + 1) - q i))
    (M D L : ℕ) (hL : 0 < L) (B : Finset ℕ) (hB : B ⊆ Ioc 0 D) :
    (((range M).filter (fun i => q (i + 1) - q i ∈ B)).card : ℝ) ≤
      L * (B.card : ℝ) + 16 * (D : ℝ) / L := by
  let f (r : ℕ) := (↑(min B.card (D / primorial r)) : ℝ)
  have hsum (k : ℕ) :
      ∑ r ∈ Ioc 0 (L + k), f r ≤ L * (B.card : ℝ) + 16 * (D : ℝ) / L -
        16 * (D : ℝ) / ↑(L + k) := by
    induction k with
    | zero =>
      simp only [add_zero, add_sub_cancel_right]
      calc
        _ ≤ ∑ _r ∈ Ioc 0 L, (B.card : ℝ) := sum_le_sum fun _ _ =>
          Nat.cast_le.mpr (min_le_left _ _)
        _ = _ := by simp
    | succ k ih =>
      rw [← Nat.add_assoc, sum_Ioc_succ_top (Nat.zero_le _)]
      have hs := layer_le B.card D (L + k) (by omega)
      rw [Nat.cast_add (L + k), Nat.cast_one]
      change f (L + k + 1) ≤ _ at hs
      linarith
  calc
    _ ≤ ∑ r ∈ Ioc 0 M, f r := by
      unfold f
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr (count_gap_values_le q hq hp hm M D B hB)
    _ ≤ ∑ r ∈ Ioc 0 (L + M), f r :=
      sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (by omega))
        (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ _ := (hsum M).trans (sub_le_self _ (by positivity))



/-- On every sufficiently long initial interval of positive integers,
at most a prescribed fraction of the integers can occur as gap values.
The quantifier over finite subsets avoids choosing an enumeration of the image. -/
def SparseGapValues (q : ℕ → ℕ) : Prop :=
  ∀ K : ℕ, ∀ᶠ D : ℕ in atTop, ∀ B : Finset ℕ, B ⊆ Ioc 0 D →
    (∀ d ∈ B, ∃ i, gap q i = d) → B.card * K ≤ D

theorem growth_of_sparse (q : ℕ → ℕ) (hq : StrictMono q)
    (hp : ∀ i, (q i).Prime) (hm : Monotone (gap q)) (hs : SparseGapValues q) :
    Tendsto (fun n : ℕ => (q n : ℝ) / n^2) atTop atTop := by
  refine tendsto_atTop.mpr ?_
  intro b
  obtain ⟨A, hA⟩ := exists_nat_gt b
  let C := A+1
  let L := 1024*C
  have hc : 0 < C := by dsimp [C]; omega
  have hl : 0 < L := by dsimp [L]; positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hs (L^2))
  filter_upwards [eventually_ge_atTop (max 4 N)] with n hn
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlarge : C*n^2 < q n := by
    by_contra! hsmall
    obtain ⟨F,hF,hw⟩ := good_windows q hq hm C n 0 (by omega) hsmall
    let D := 2*C*n
    let B := F.image (gap q)
    have hB : B ⊆ Ioc 0 D := by
      intro d hd
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
      exact mem_Ioc.mpr ⟨Nat.sub_pos_of_lt (hq (by omega)), (hw i hi).2.2.1⟩
    have hD : N ≤ D :=
      ((le_max_right _ _).trans hn).trans (Nat.le_mul_of_pos_left n (by positivity))
    have hb : B.card * L^2 ≤ D := hN D hD B hB (by
      intro d hd
      obtain ⟨i,_,he⟩ := mem_image.mp hd
      exact ⟨i,he⟩)
    have hsubset : F ⊆ (range n).filter (fun i => gap q i ∈ B) := by
      intro i hi
      have := (hw i hi).2.1
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), mem_image.mpr ⟨i,hi,rfl⟩⟩
    have hupper : (F.card : ℝ) ≤ L * (B.card : ℝ) + 16 * (D : ℝ) / L :=
      (Nat.cast_le.mpr (card_le_card hsubset)).trans (gap_count_cutoff q hq hp hm n D L hl B hB)
    have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hl
    have h1 := mul_le_mul_of_nonneg_right hupper hLpos.le
    rw [add_mul, div_mul_cancel₀ _ hLpos.ne'] at h1
    have h2 : (B.card : ℝ) * (L : ℝ)^2 ≤ D := by exact_mod_cast hb
    have h3 : (n : ℝ) * L ≤ 8 * (F.card : ℝ) * L :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hF) hLpos.le
    have h4 : (n : ℝ) * L ≤ 136 * (D : ℝ) := by nlinarith only [h1,h2,h3]
    simp only [L,D,Nat.cast_mul,Nat.cast_ofNat] at h4
    have hmul : 0 < (n : ℝ) * C := mul_pos hnpos (Nat.cast_pos.mpr hc)
    nlinarith only [h4,hmul]
  have hbc : b ≤ (C : ℝ) := le_trans hA.le (Nat.cast_le.mpr (by dsimp [C]; omega))
  apply le_trans hbc
  apply (le_div_iff₀ (sq_pos_of_pos hnpos)).2
  exact_mod_cast hlarge.le

theorem sparse_of_growth (q : ℕ → ℕ) (hm : Monotone (gap q))
    (hg : Tendsto (fun n : ℕ => (q n : ℝ) / n^2) atTop atTop) :
    SparseGapValues q := by
  intro K
  by_cases hk : K = 0
  · simp [hk]
  have hk' : 0 < K := Nat.pos_of_ne_zero hk
  obtain ⟨N,hN⟩ := eventually_atTop.1 (tendsto_atTop.1 hg (↑(K + q 0) : ℝ))
  filter_upwards [eventually_ge_atTop (N*K)] with D hD
  intro B hB hb
  have hsub : B ⊆ (range (D / K)).image (gap q) := by
    intro d hd
    obtain ⟨i,hi⟩ := hb d hd
    have hdi := (mem_Ioc.mp (hB hd)).2
    have hmul : (i+1)*K ≤ D := by
      by_cases hiN : i+1 ≤ N
      · exact (Nat.mul_le_mul_right _ hiN).trans hD
      have hq1 (j : ℕ) (hj : j ≤ i+1) : q j ≤ q 0 + j*d := by
        induction j with
        | zero => simp
        | succ j ih =>
          have hprev := ih (by omega)
          have hstep : q (j+1) - q j ≤ d := (hm (by omega : j ≤ i)).trans_eq hi
          rw [Nat.succ_mul]
          omega
      have hq2 : (K + q 0)*(i+1)^2 ≤ q (i+1) := by
        have hh := (le_div_iff₀ (show 0 < (↑(i+1) : ℝ)^2 by positivity)).mp (hN (i+1) (by omega))
        exact_mod_cast hh
      have hq3 : q 0 ≤ q 0 * (i+1)^2 := Nat.le_mul_of_pos_right _ (by positivity)
      have hh : (i+1)*((i+1)*K) ≤ (i+1)*d := by
        nlinarith only [hq1 (i+1) le_rfl, hq2, hq3]
      exact (Nat.le_of_mul_le_mul_left hh (by omega)).trans hdi
    exact mem_image.mpr ⟨i,mem_range.mpr ((Nat.le_div_iff_mul_le hk').mpr hmul),hi⟩
  have hcard : B.card ≤ D / K := by
    simpa only [card_range] using (card_le_card hsub).trans card_image_le
  exact (Nat.le_div_iff_mul_le hk').mp hcard

/-- For a convex strictly increasing prime sequence, growth faster than quadratic
is equivalent to zero asymptotic density of the set of gap values. -/
theorem growth_iff_sparse (q : ℕ → ℕ) (hq : StrictMono q)
    (hp : ∀ i, (q i).Prime) (hm : Monotone (gap q)) :
    Tendsto (fun n : ℕ => (q n : ℝ) / n^2) atTop atTop ↔ SparseGapValues q :=
  ⟨sparse_of_growth q hm, growth_of_sparse q hq hp hm⟩

end Erdos455
#print axioms Erdos455.growth_iff_sparse
