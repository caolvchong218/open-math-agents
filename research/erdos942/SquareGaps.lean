import FormalConjectures.ErdosProblems.«942»
import Mathlib

/-! Partial result on Erdős Problem 942. The squarefree-period idea is due to rickyc.
The existence of a polylogarithmic upper bound remains open.
FC revision 9097e2f90e66. -/
section

namespace Erdos942

/-- Partition the remainder modulo each period into intervals of length 1/4.
Two of the first Q^t+1 integers occupy the same interval in every coordinate. -/
theorem simultaneous_approx {ι : Type*} [Fintype ι] (d : ι → ℝ) (Q : ℕ)
    (hQ : 0 < Q) (hd : ∀ i, 0 < d i) (hbound : ∀ i, d i ≤ (Q:ℝ)/4) :
    ∃ m : ℕ, 0 < m ∧ m ≤ Q ^ Fintype.card ι ∧
      ∃ a : ι → ℕ, ∀ i, 0 < a i ∧ |(a i:ℝ)*d i - m| < (1/4:ℝ) := by
  classical
  let b (n : ℕ) (i : ι) := ⌊(n:ℝ) / d i⌋₊
  let r (n : ℕ) (i : ι) := 4 * ((n:ℝ) - b n i * d i)
  have hr (n : ℕ) (i : ι) : 0 ≤ r n i ∧ r n i < Q := by
    have hl : (b n i:ℝ) * d i ≤ n := (le_div_iff₀ (hd i)).mp
      (Nat.floor_le (div_nonneg (Nat.cast_nonneg _) (hd i).le))
    have hu : (n:ℝ) < (b n i + 1) * d i := (div_lt_iff₀ (hd i)).mp
      (Nat.lt_floor_add_one ((n:ℝ) / d i))
    dsimp only [r]
    constructor <;> linarith [hbound i]
  let N := Q ^ Fintype.card ι
  let f (n : Fin (N+1)) (i : ι) : Fin Q :=
    ⟨⌊r n.val i⌋₊, (Nat.floor_lt' (Nat.ne_of_gt hQ)).mpr (hr n.val i).2⟩
  obtain ⟨u,v,huv,hf⟩ : ∃ u v : Fin (N+1), u.val < v.val ∧ f u = f v := by
    obtain ⟨x,y,hxy,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [N])
    rcases lt_or_gt_of_ne hxy with hh | hh
    · exact ⟨x,y,hh,he⟩
    · exact ⟨y,x,hh,he.symm⟩
  let m := v.val - u.val
  have hm : 0 < m := by omega
  let a := fun i => b v.val i - b u.val i
  refine ⟨m,hm,by change m ≤ N; omega,a,?_⟩
  intro i
  have hb : b u.val i ≤ b v.val i := Nat.floor_mono
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr huv.le) (hd i).le)
  have he : ⌊r u.val i⌋₊ = ⌊r v.val i⌋₊ := congrArg Fin.val (congrFun hf i)
  have hl := Nat.floor_le (hr u.val i).1
  have hu := Nat.lt_floor_add_one (r u.val i)
  rw [he] at hl hu
  have hv := Nat.floor_le (hr v.val i).1
  have hw := Nat.lt_floor_add_one (r v.val i)
  have hbnd : |(a i:ℝ)*d i - m| < (1/4:ℝ) := by
    rw [abs_lt]
    dsimp only [a,m]
    rw [Nat.cast_sub hb, Nat.cast_sub huv.le]
    dsimp only [r] at hl hu hv hw
    constructor <;> linarith
  refine ⟨?_,hbnd⟩
  by_contra! hz
  have hlo := (abs_lt.mp hbnd).1
  rw [show a i = 0 by omega, Nat.cast_zero, zero_mul] at hlo
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  linarith

end Erdos942
end

section

/-
This specializes the squarefree-period construction of rickyc
(https://www.erdosproblems.com/forum/thread/942#post-8340, 2 Aug 2026)
to prime periods bounded using Chebyshev's estimate.
-/

namespace Erdos942

/-- In a² p³ the exponent of p is odd; every other exponent is even. -/
private lemma exponents {a p : ℕ} (ha : 0 < a) (hp : p.Prime) (r : ℕ) :
    (a^2 * p^3).factorization r = 2 * a.factorization r + if p = r then 3 else 0 := by
  rw [Nat.factorization_mul (pow_ne_zero _ ha.ne') (pow_ne_zero _ hp.ne_zero),
    Nat.factorization_pow, hp.factorization_pow]
  simp [Finsupp.single_apply]

private lemma square_cube_powerful {a p : ℕ} (ha : 0 < a) (hp : p.Prime) :
    Nat.Powerful (a^2 * p^3) := by
  intro r hr
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hn : a^2 * p^3 ≠ 0 := mul_ne_zero (pow_ne_zero _ ha.ne') (pow_ne_zero _ hp.ne_zero)
  have h1 := (hrp.dvd_iff_one_le_factorization hn).mp (Nat.dvd_of_mem_primeFactors hr)
  apply (hrp.pow_dvd_iff_le_factorization hn).mpr
  rw [exponents ha hp] at h1 ⊢
  split_ifs at h1 ⊢ <;> omega

/-- A simultaneous approximation for t prime periods gives t distinct powerful
numbers, spread across at most two consecutive square intervals. -/
theorem cluster_from_primes {t P : ℕ} (hP : 0 < P) (p : Fin t → ℕ)
    (hinj : Function.Injective p) (hp : ∀ i, (p i).Prime) (hle : ∀ i, p i ≤ P) :
    ∃ n, n ≤ (4 * P^2)^t ∧ t ≤ 2 * erdos_942.h n := by
  let d (i : Fin t) : ℝ := p i * Real.sqrt (p i)
  have hd (i : Fin t) : 0 < d i := by
    have := (hp i).pos
    dsimp [d]
    positivity
  have db (i : Fin t) : d i ≤ ((4 * P^2 : ℕ) : ℝ) / 4 := by
    have h1 : (1 : ℝ) ≤ p i := by exact_mod_cast (hp i).one_le
    have hs : Real.sqrt (p i) ≤ p i := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hu : (p i : ℝ) ≤ P := by exact_mod_cast hle i
    calc
      d i ≤ (P : ℝ) * P := mul_le_mul hu (hs.trans hu) (by positivity) (by positivity)
      _ = _ := by push_cast; ring
  obtain ⟨m, hm, hmQ, a, ha⟩ := simultaneous_approx d (4 * P^2) (by positivity) hd db
  rw [Fintype.card_fin] at hmQ
  let f (i : Fin t) := (a i)^2 * (p i)^3
  have fi : Function.Injective f := by
    intro i j eq
    apply hinj
    by_contra h
    have hval := congrArg (fun x : ℕ => x.factorization (p i)) eq
    dsimp only [f] at hval
    rw [exponents (ha i).1 (hp i), exponents (ha j).1 (hp j),
      if_pos rfl, if_neg (Ne.symm h)] at hval
    omega
  let S (n : ℕ) := (Finset.Ico (n^2) ((n+1)^2)).filter Nat.Powerful
  have hit (i : Fin t) : f i ∈ S (m-1) ∪ S m := by
    have hf : (f i : ℝ) = ((a i : ℝ) * d i)^2 := by
      simp only [f, d, Nat.cast_mul, Nat.cast_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    obtain ⟨hl, hu⟩ := abs_lt.mp (ha i).2
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hlo : (m-1)^2 ≤ f i := by
      apply Nat.cast_le (α := ℝ) |>.mp
      rw [Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one, hf]
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
    have hhi : f i < (m+1)^2 := by
      apply Nat.cast_lt (α := ℝ) |>.mp
      rw [hf, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      exact pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
    have hpow : Nat.Powerful (f i) := square_cube_powerful (ha i).1 (hp i)
    simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, Nat.sub_add_cancel hm]
    rcases lt_or_ge (f i) (m^2) with h | h
    · exact Or.inl ⟨⟨hlo, h⟩, hpow⟩
    · exact Or.inr ⟨⟨h, hhi⟩, hpow⟩
  have count : t ≤ erdos_942.h (m-1) + erdos_942.h m := calc
    t = (Finset.univ.image f).card := by rw [Finset.card_image_of_injective _ fi]; simp
    _ ≤ (S (m-1) ∪ S m).card := Finset.card_le_card (Finset.image_subset_iff.mpr fun i _ => hit i)
    _ ≤ _ := Finset.card_union_le _ _
  by_cases h : t ≤ 2 * erdos_942.h m
  · exact ⟨m, hmQ, h⟩
  · exact ⟨m-1, by omega, by omega⟩

/-- Chebyshev's elementary bounds already give enough primes below a quadratic. -/
private lemma enough_primes (t : ℕ) : t ≤ ((8 * (t+1))^2).primeCounting := by
  let P := (8 * (t+1))^2
  let x : ℝ := 8 * (t+1)
  have hx : 0 < x := by dsimp [x]; positivity
  have heq : (P : ℝ) = x^2 := by simp [P, x]
  have h := (Chebyshev.psi_ge P).trans (Chebyshev.psi_le_primeCounting_mul_log P)
  rw [heq] at h
  have hu : Real.log (x^2 + 1) ≤ 2*x := calc
    _ ≤ Real.log ((x+1)^2) := Real.log_le_log (by positivity) (by nlinarith)
    _ ≤ _ := by
      rw [Real.log_pow]
      norm_num
      linarith [Real.log_le_sub_one_of_pos (x := x+1) (by positivity)]
  have hu' : Real.log (x^2) ≤ 2*x :=
    (Real.log_le_log (by positivity) (by linarith)).trans hu
  have hlim : x^2 / 2 - 2*x ≤ (P.primeCounting : ℝ) * (2*x) := by
    have hlog : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_left hlog (sq_nonneg x),
      mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg (α := ℝ) P.primeCounting)]
  have ht : (t : ℝ) ≤ P.primeCounting := by
    by_contra! hn
    have hh := mul_lt_mul_of_pos_right hn hx
    dsimp [x] at hh hlim
    nlinarith
  exact_mod_cast ht

theorem cluster_poly (t : ℕ) :
    ∃ n : ℕ, n ≤ (4 * (8 * (t+1))^4)^t ∧ t ≤ 2 * erdos_942.h n := by
  let P := (8 * (t+1))^2
  have ht : t ≤ P.primesLE.card := by rw [Nat.primesLE_card_eq_primeCounting]; exact enough_primes t
  obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq ht
  let e := (Finset.equivFinOfCardEq hc).symm
  let p (i : Fin t) := (e i).val
  have hm (i : Fin t) : p i ∈ P.primesLE := hs (e i).property
  have h := cluster_from_primes (P := P) (by dsimp [P]; positivity) p
    (Subtype.val_injective.comp e.injective)
    (fun i => Nat.prime_of_mem_primesLE (hm i)) (fun i => Nat.le_of_mem_primesLE (hm i))
  simpa only [P, ← pow_mul, Nat.reduceMul] using h

end Erdos942
end

section

open Filter

namespace Erdos942

/-- Explicit size control turns the simultaneous approximation into a
logarithmic lower bound along an unbounded set of square gaps. -/
theorem poly_to_log (h : ℕ → ℕ)
    (H : ∀ t : ℕ, ∃ n : ℕ, n ≤ (4 * (8 * (t+1))^4)^t ∧ t ≤ 2 * h n) :
    ∃ᶠ n : ℕ in atTop, Real.log n ≤ 10 * (h n : ℝ) * Real.log (Real.log n) := by
  have hl : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hl.eventually (eventually_ge_atTop 1))
  apply frequently_atTop.mpr
  intro N
  let B := (Finset.range (N + N₀ + 1)).sup h
  let t := 2*B + 2*1327104
  obtain ⟨n, hn, ht⟩ := H t
  have hn' : N + N₀ < n := by
    by_contra! hb
    have hb' : h n ≤ B := Finset.le_sup (Finset.mem_range.mpr (by omega))
    dsimp [t] at ht
    omega
  refine ⟨n, by omega, ?_⟩
  have hll : 1 ≤ Real.log (Real.log n) := hN₀ n (by omega)
  let x : ℝ := h n
  have hx : 1327104 ≤ x := by
    dsimp [x]
    exact_mod_cast (show 1327104 ≤ h n by dsimp [t] at ht; omega)
  have hm : (t:ℝ) ≤ 2 * x := by dsimp [x]; exact_mod_cast ht
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  clear_value t
  change Real.log n ≤ 10 * x * Real.log (Real.log n)
  by_cases hsmall : Real.log n ≤ x
  · exact hsmall.trans (by nlinarith)
  have hb : 4 * (8*((t:ℝ)+1))^4 ≤ x^5 := calc
    _ ≤ 4 * (24*x)^4 := by
      have hbase : 8*((t:ℝ)+1) ≤ 24*x := by linarith
      gcongr
    _ = 1327104 * x^4 := by ring
    _ ≤ x * x^4 := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = _ := by ring
  have hnR : (n:ℝ) ≤ (4 * (8*((t:ℝ)+1))^4)^t := by exact_mod_cast hn
  have hpow : (n:ℝ) ≤ (x^5)^t := hnR.trans (by gcongr)
  have hxlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  calc
    Real.log n ≤ Real.log ((x^5)^t) := Real.log_le_log hp hpow
    _ = (t:ℝ) * (5 * Real.log x) := by simp [Real.log_pow]
    _ ≤ (2*x) * (5 * Real.log x) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = 10 * x * Real.log x := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.log_le_log (by linarith) (le_of_not_ge hsmall)) (by linarith)

end Erdos942
end

section

open Filter Topology Asymptotics
namespace Erdos942

/-- A frequent lower bound of order log n / log log n exceeds every smaller
power of log n infinitely often. -/
theorem frequent_lower (h : ℕ → ℕ)
    (H : ∃ᶠ n : ℕ in atTop, Real.log n ≤ 10 * (h n : ℝ) * Real.log (Real.log n))
    (a : ℝ) (ha : a < 1) :
    ∃ᶠ n : ℕ in atTop, Real.log n ^ a ≤ (h n : ℝ) := by
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hb := ht.eventually ((isLittleO_log_rpow_atTop (sub_pos.mpr ha)).def
    (show (0:ℝ) < 1/10 by norm_num))
  refine (H.and_eventually ((ht.eventually (eventually_gt_atTop 0)).and hb)).mono ?_
  rintro n ⟨hn,hx,hy⟩
  let x := Real.log n
  change 0 < x at hx
  change ‖Real.log x‖ ≤ (1/10:ℝ) * ‖x ^ (1-a)‖ at hy
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.le _),
      Real.rpow_sub hx, Real.rpow_one] at hy
  have hh : x ≤ (h n : ℝ) * x / x ^ a := calc
    x ≤ 10 * (h n : ℝ) * Real.log x := hn
    _ ≤ 10 * (h n : ℝ) * ((1/10:ℝ) * (x / x ^ a)) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hy) (by positivity)
    _ = (h n : ℝ) * x / x ^ a := by ring
  have hmul := (le_div_iff₀ (Real.rpow_pos_of_pos hx a)).mp hh
  rw [mul_comm x] at hmul
  exact le_of_mul_le_mul_right hmul hx

/-- Any exponent giving the upper half of the proposed asymptotic must be at least one. -/
theorem one_le_upper_exponent (h : ℕ → ℕ)
    (H : ∃ᶠ n : ℕ in atTop, Real.log n ≤ 10 * (h n : ℝ) * Real.log (Real.log n))
    (c : ℝ) (o : ℕ → ℝ) (ho : o =o[atTop] (1 : ℕ → ℝ))
    (hu : ∀ᶠ n : ℕ in atTop, (h n : ℝ) < Real.log n ^ (c + o n)) : 1 ≤ c := by
  by_contra! hc
  obtain ⟨a, hca, ha⟩ := exists_between hc
  have hv : ∀ᶠ n : ℕ in atTop, o n < a-c :=
    ((isLittleO_one_iff ℝ).mp ho).eventually (gt_mem_nhds (sub_pos.mpr hca))
  have hb : ∀ᶠ n : ℕ in atTop, 1 < Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 1)
  obtain ⟨n,hl,hu',hv',hb'⟩ := ((frequent_lower h H a ha).and_eventually (hu.and (hv.and hb))).exists
  exact (not_lt_of_ge hl) (hu'.trans (Real.rpow_lt_rpow_of_exponent_lt hb' (by linarith)))

end Erdos942
end

section

/- A common vanishing error for the strict bounds in Erdős problem 942. -/

open Filter Topology Asymptotics

namespace Erdos942Exponent

/-- Off a sequence realizing the limsup only the excess above it matters.
On that sequence use the absolute error to obtain both inequalities. -/
theorem limsup_error (u : ℕ → ℝ) (hu : atTop.IsBoundedUnder (· ≤ ·) u)
    (hl : atTop.IsCoboundedUnder (· ≤ ·) u) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      (∀ n, u n < limsup u atTop + o n) ∧
      (∃ᶠ n in atTop, limsup u atTop - o n < u n) := by
  classical
  let c := limsup u atTop
  obtain ⟨x, hx, htop⟩ := exists_seq_tendsto_limsup hl hu
  let v (n : ℕ) := if n ∈ Set.range x then |u n - c| else max (u n - c) 0
  have hv : Tendsto v atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro a ha
      exact Eventually.of_forall fun n => ha.trans_le (by unfold v; split <;> positivity)
    · intro a ha
      obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hx a ha
      have he : ∀ᶠ n in atTop, n ∉ (Finset.range m).image x := by
        rw [← Nat.cofinite_eq_atTop]
        exact Finset.eventually_cofinite_notMem _
      filter_upwards [he, eventually_lt_of_limsup_lt (lt_add_of_pos_right c ha) hu]
        with n hn hupper
      unfold v
      split
      · obtain ⟨i, rfl⟩ := ‹n ∈ Set.range x›
        have hi : m ≤ i := le_of_not_gt fun hi =>
          hn (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
        simpa only [Real.dist_eq, Function.comp_apply] using hm i hi
      · exact max_lt (by linarith) ha
  let o (n : ℕ) := v n + 1 / ((n : ℝ) + 1)
  have hvo (n : ℕ) : v n < o n := lt_add_of_pos_right _ (by positivity)
  refine ⟨o, ?_, ?_, ?_⟩
  · simpa only [add_zero] using hv.add tendsto_one_div_add_atTop_nhds_zero_nat
  · intro n
    have he : u n - c ≤ v n := by
      unfold v
      split
      · exact le_abs_self _
      · exact le_max_left _ _
    change u n < c + o n
    linarith [hvo n]
  · apply frequently_atTop.mpr
    intro N
    obtain ⟨i, hi⟩ := (htop.eventually (eventually_ge_atTop N)).exists
    refine ⟨x i, hi, ?_⟩
    have he : -(u (x i) - c) ≤ v (x i) := by
      rw [show v (x i) = |u (x i) - c| from if_pos ⟨i, rfl⟩]
      exact neg_le_abs _
    change c - o (x i) < u (x i)
    linarith [hvo (x i)]

theorem of_power_bounds (h : ℕ → ℕ)
    (upper : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, (h n : ℝ) ≤ Real.log n ^ C)
    (lower : ∃ a : ℝ, 0 < a ∧ ∃ᶠ n : ℕ in atTop, Real.log n ^ a ≤ (h n : ℝ)) :
    ∃ c > 0, ∃ (o : ℕ → ℝ), o =o[atTop] (1 : ℕ → ℝ) ∧
      (∀ᶠ n in atTop, h n < (Real.log n) ^ (c + o n)) ∧
      {n | h n > (Real.log n) ^ (c - o n)}.Infinite := by
  obtain ⟨C, hC⟩ := upper
  obtain ⟨a, ha, hfreq⟩ := lower
  let u (n : ℕ) := Real.logb (Real.log n) (h n)
  have hbase : ∀ᶠ n : ℕ in atTop, 1 < Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 1)
  have hu : atTop.IsBoundedUnder (· ≤ ·) u := by
    refine ⟨max C 0, ?_⟩
    change ∀ᶠ n in atTop, u n ≤ max C 0
    filter_upwards [hbase, hC] with n hb hn
    by_cases hz : h n = 0
    · simp [u, hz]
    · exact ((Real.logb_le_iff_le_rpow hb (by positivity)).mpr hn).trans (le_max_left _ _)
  have hf : ∃ᶠ n in atTop, a ≤ u n := by
    refine (hfreq.and_eventually hbase).mono ?_
    rintro n ⟨hn, hb⟩
    exact (Real.le_logb_iff_rpow_le hb
      ((Real.rpow_pos_of_pos (zero_lt_one.trans hb) a).trans_le hn)).mpr hn
  have hl : atTop.IsCoboundedUnder (· ≤ ·) u := by
    refine ⟨a, fun b hbound => ?_⟩
    obtain ⟨n, h₁, h₂⟩ := (hf.and_eventually hbound).exists
    exact h₁.trans h₂
  let c := limsup u atTop
  have hc : 0 < c := ha.trans_le (le_limsup_of_frequently_le hf hu)
  obtain ⟨o, ho, hhigh, hlow⟩ := limsup_error u hu hl
  refine ⟨c, hc, o, (isLittleO_one_iff ℝ).mpr ho, ?_, ?_⟩
  · filter_upwards [hbase] with n hb
    by_cases hz : h n = 0
    · rw [hz, Nat.cast_zero]
      exact Real.rpow_pos_of_pos (zero_lt_one.trans hb) _
    · exact (Real.logb_lt_iff_lt_rpow hb (by positivity)).mp (hhigh n)
  · apply Nat.frequently_atTop_iff_infinite.mp
    refine (hlow.and_eventually (hbase.and (ho.eventually (gt_mem_nhds hc)))).mono ?_
    rintro n ⟨hn, hb, he⟩
    have hz : h n ≠ 0 := by
      intro hz
      have : u n = 0 := by simp [u, hz]
      exact (not_lt_of_ge (sub_nonneg.mpr he.le)) (hn.trans_eq this)
    exact (Real.lt_logb_iff_rpow_lt hb (by positivity)).mp hn


end Erdos942Exponent
end

section
open Filter Asymptotics

namespace Erdos942
theorem lower_bound :
    ∃ᶠ n : ℕ in atTop, Real.log n ≤ 10 * (erdos_942.h n : ℝ) * Real.log (Real.log n) :=
  poly_to_log _ cluster_poly

theorem necessary_exponent (c : ℝ) (o : ℕ → ℝ) (ho : o =o[atTop] (1 : ℕ → ℝ))
    (hu : ∀ᶠ n : ℕ in atTop, (erdos_942.h n : ℝ) < Real.log n ^ (c + o n)) : 1 ≤ c :=
  one_le_upper_exponent _ lower_bound c o ho hu

theorem iff_polylog :
    (type_of% @Erdos942.erdos_942) ↔
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, (erdos_942.h n : ℝ) ≤ Real.log n ^ C := by
  constructor
  · rintro ⟨c, _, o, ho, hu, _⟩
    refine ⟨c+1, ?_⟩
    have hv : ∀ᶠ n : ℕ in atTop, o n < 1 :=
      ((isLittleO_one_iff ℝ).mp ho).eventually (gt_mem_nhds zero_lt_one)
    have hb : ∀ᶠ n : ℕ in atTop, 1 < Real.log n :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 1)
    filter_upwards [hu, hv, hb] with n hn he hb'
    exact (hn.trans (Real.rpow_lt_rpow_of_exponent_lt hb' (by linarith))).le
  · intro upper
    exact Erdos942Exponent.of_power_bounds _ upper
      ⟨1/2, by norm_num, frequent_lower _ lower_bound _ (by norm_num)⟩
end Erdos942
end
#print axioms Erdos942.cluster_poly
#print axioms Erdos942.lower_bound
#print axioms Erdos942.necessary_exponent
#print axioms Erdos942.iff_polylog
