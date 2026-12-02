import FineInduction
import Erdos539Asymptotic
import FormalConjectures.ErdosProblems.«539»

/-! Explicit effective lower bound using sparse projection. -/
namespace FineGrowth
open Filter Erdos539Geometry Erdos539Asymptotic
noncomputable section

def Bridge : Prop := ∀ (A : Finset ℕ), (∀ a ∈ A, 0 < a) → 2 ≤ A.card →
    ∀ k : ℕ, 0 < k → (cofactors A).card^2 ≤ k*A.card →
      ∃ (ι : Type) (_ : Fintype ι) (B : Finset (ι → ℝ)), B.Nonempty ∧
        2^(Fintype.card ι) ≤ 2*k ∧
        A.card ≤ 16*k^3*B.card ∧ B.card ≤ A.card ∧
        AnchorComb.R2 B ≤ (cofactors A).card^2

lemma log_error {N : ℕ} (hp : 0 < N) {u : ℝ} (hu : 1000000000000000000000000 ≤ u)
    (hN : Real.log N ≤ u^2) :
    (Real.log ((1 + Nat.log 2 N : ℕ) : ℝ))^2 ≤ u/1000000 := by
  have htwo : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hpow : (2:ℝ)^Nat.log 2 N ≤ N := by
    exact_mod_cast Nat.pow_log_le_self 2 hp.ne'
  have hb := Real.log_le_log (show 0 < (2:ℝ)^Nat.log 2 N by positivity) hpow
  rw [Real.log_pow] at hb
  let w : ℝ := ((1+Nat.log 2 N : ℕ) : ℝ)
  have hw : 1 ≤ w := by dsimp [w]; exact_mod_cast (show 1 ≤ 1+Nat.log 2 N by omega)
  have hw' : w ≤ 3*u^2 := by
    dsimp [w]
    push_cast
    nlinarith only [hu, hN, hb,
      mul_le_mul_of_nonneg_left htwo (show (0:ℝ) ≤ Nat.log 2 N by positivity)]
  have he := Real.pow_div_factorial_le_exp (Real.log w) (Real.log_nonneg hw) 6
  rw [Real.exp_log (by linarith : 0 < w)] at he
  norm_num [Nat.factorial] at he
  change (Real.log w)^2 ≤ u/1000000
  by_contra! hh
  have hx := pow_le_pow_left₀ (by linarith : 0 ≤ u/1000000) hh.le 3
  have hy := mul_le_mul_of_nonneg_right hu (sq_nonneg u)
  nlinarith only [he, hw', hx, hy, hu]


lemma incompatible {u d W z t : ℝ} (hu : 1000000000000000000000000 ≤ u)
    (hd : 1 ≤ d) (hd' : d ≤ 33*u/100) (hw : u^2-68*u/100 ≤ W)
    (hz : z ≤ u^2/2+u/9) (he : t^2 ≤ u/1000000)
    (hg : d/(2*d-1)*W ≤ z+(4/5)*d+1000*(1+t)^2) : False := by
  have den : 0 < 2*d-1 := by linarith
  have h1 : W/2+3*u/4 ≤ d/(2*d-1)*W := by
    rw [div_mul_eq_mul_div,le_div_iff₀ den]
    have h := mul_le_mul_of_nonneg_right hd' (show 0 ≤ u by linarith)
    nlinarith only [h,hu,hw]
  have h2 : 1000*(1+t)^2 ≤ u/100 := by nlinarith [sq_nonneg (t-1)]
  linarith

lemma large_lower (hb : Bridge) (n : ℕ) (hn : 3 ≤ n)
    (hu : (1000000000000000000000000:ℝ) ≤ Real.sqrt (Real.log n)) :
    Real.log (n : ℝ) / 2 + Real.sqrt (Real.log n) / 9 ≤
      Real.log (Erdos539.cofactorThreshold n) := by
  classical
  let u := Real.sqrt (Real.log n)
  change 1000000000000000000000000 ≤ u at hu
  have hL : u^2 = Real.log n :=
    Real.sq_sqrt (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
  change Real.log (n : ℝ) / 2 + u / 9 ≤ Real.log (threshold n)
  by_contra! hh
  obtain ⟨T,hT,hval⟩ := threshold_attained n
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨A,hAT,hA,hpos⟩ := positive_subset_pred hTne
  have hA2 : 2 ≤ A.card := by omega
  have hApos : (0:ℝ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
  let q : ℝ := (cofactors A).card
  have hq : 0 < q := by
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hqne : (cofactors A).Nonempty := (hne.product hne).image _
    dsimp [q]
    exact_mod_cast hqne.card_pos
  have hqle : q ≤ threshold n := by
    dsimp [q]
    rw [← hval]
    exact_mod_cast Finset.card_le_card (cofactors_mono hAT)
  have hz : Real.log q ≤ u^2/2+u/9 := by
    rw [hL]
    exact (Real.log_le_log hq hqle).trans hh.le
  have hlower : u^2-1 ≤ Real.log A.card := by
    have h : (n:ℝ) ≤ 2*(A.card:ℝ) := by exact_mod_cast (show n ≤ 2*A.card by omega)
    have h' := Real.log_le_log (show (0:ℝ)<n by exact_mod_cast (show 0<n by omega)) h
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hApos.ne'] at h'
    linarith only [hL,h',Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

  let k := ⌈Real.exp (224*u/1000)⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (Real.exp_pos _)
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hka : 224*u/1000 ≤ Real.log (k:ℝ) := by
    have := Real.log_le_log (Real.exp_pos (224*u/1000)) (Nat.le_ceil _)
    rw [Real.log_exp] at this
    exact this
  have htwo : (69/100:ℝ) ≤ Real.log 2 ∧ Real.log (2:ℝ) ≤ 1 := by
    constructor
    · linarith [Real.log_two_gt_d9]
    · linarith [Real.log_two_lt_d9]
  have hkb : Real.log (k:ℝ) ≤ 225*u/1000 := by
    have he := Real.one_le_exp_iff.mpr (show 0 ≤ 224*u/1000 by linarith)
    have hceil : (k:ℝ) < Real.exp (224*u/1000)+1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have h' := Real.log_le_log hk' (show (k:ℝ) ≤ 2*Real.exp (224*u/1000) by linarith)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_exp] at h'
    linarith only [h',hu,htwo.2]
  have hqk : (cofactors A).card^2 ≤ k*A.card := by
    have h' : q^2 ≤ (k:ℝ)*(A.card:ℝ) := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow,Real.log_mul hk'.ne' hApos.ne']
      norm_num
      linarith only [hu,hz,hka,hlower]
    dsimp [q] at h'
    exact_mod_cast h'
  obtain ⟨ι,inst,B,hB,hd,hsize,hup,hD⟩ := hb A hpos hA2 k hk hqk
  let _ : Fintype ι := inst
  let d := Fintype.card ι
  have hbc : (0:ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hw : u^2-68*u/100 ≤ Real.log B.card := by
    have h' : (A.card:ℝ) ≤ 16*(k:ℝ)^3*(B.card:ℝ) := by exact_mod_cast hsize
    have h := Real.log_le_log hApos h'
    rw [Real.log_mul (by positivity) hbc.ne', Real.log_mul (by norm_num) (by positivity),
      Real.log_pow] at h
    have hl := Real.log_le_sub_one_of_pos (show (0:ℝ) < 16 by norm_num)
    push_cast at h
    linarith only [h,hkb,hlower,hu,hl]
  have hdpos : 0 < d := by
    by_contra! hh0
    have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by dsimp [d] at hh0; omega)
    have hsmall : B.card ≤ 1 := Finset.card_le_one.mpr (by
      intro x _ y _
      funext i
      exact (hempty.false i).elim)
    have hone : B.card = 1 := by have := hB.card_pos; omega
    rw [hone, Nat.cast_one, Real.log_one] at hw
    nlinarith only [hu,hw]
  have hd' : (d:ℝ) ≤ 33*u/100 := by
    have h' : (2:ℝ)^d ≤ 2*(k:ℝ) := by exact_mod_cast hd
    have h := Real.log_le_log (show 0 < (2:ℝ)^d by positivity) h'
    rw [Real.log_pow,Real.log_mul (by norm_num) hk'.ne'] at h
    linarith only [h,htwo.2,hkb,hu,
      mul_le_mul_of_nonneg_left htwo.1 (show (0:ℝ) ≤ d by positivity)]
  have hN : Real.log B.card ≤ u^2 := by
    rw [hL]
    apply Real.log_le_log hbc
    exact_mod_cast (show B.card ≤ n by omega)
  have hr := AnchorInduction.rpos hB
  have hR : (AnchorComb.R2 B:ℝ) ≤ q^2 := by
    dsimp [q]
    exact_mod_cast hD
  have hroot : Real.log (AnchorComb.R2 B) / 2 ≤ Real.log q := by
    have he := Real.log_le_log (show (0:ℝ)<AnchorComb.R2 B by exact_mod_cast hr) hR
    rw [Real.log_pow] at he
    norm_num at he
    linarith
  exact incompatible hu (by exact_mod_cast hdpos) hd' hw (hroot.trans hz)
    (log_error hB.card_pos hu hN) (FineInduction.bound B hB hdpos)

theorem eventual_lower (hb : Bridge) :
    ∀ᶠ n : ℕ in atTop, Real.log (n:ℝ)/2 + Real.sqrt (Real.log n)/9 ≤
      Real.log (Erdos539.cofactorThreshold n) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 3, hs.eventually (eventually_ge_atTop 1000000000000000000000000)]
    with n hn hu
  exact large_lower hb n hn hu

theorem eventual_exp (hb : Bridge) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt (n:ℝ) * Real.exp (Real.sqrt (Real.log n)/9) ≤
      (Erdos539.cofactorThreshold n : ℝ) := by
  filter_upwards [eventual_lower hb, eventually_ge_atTop 2] with n h hn
  have hp : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hq : (0:ℝ) < Erdos539.cofactorThreshold n := by
    by_contra! hnon
    have hz := le_antisymm hnon (Nat.cast_nonneg _)
    rw [hz, Real.log_zero] at h
    linarith [Real.log_pos hp, Real.sqrt_nonneg (Real.log (n:ℝ))]
  have hx : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (zero_lt_one.trans hp)
  apply (Real.log_le_log_iff (mul_pos hx (Real.exp_pos _)) hq).mp
  rw [Real.log_mul hx.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_sqrt (by positivity)]
  exact h

#print axioms eventual_exp
#print axioms eventual_lower

end
end FineGrowth

