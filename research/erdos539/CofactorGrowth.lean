import AnchorComb
import Erdos539PositiveDiff
import Erdos539Asymptotic
import FormalConjectures.ErdosProblems.«539»

/-! Quantitative cofactor growth from geometric and weak PFR estimates. -/
namespace CofactorGrowth
open Filter Erdos539Geometry Erdos539Asymptotic
noncomputable section

def Geometry : Prop :=
    ∀ (d : ℕ) (A : Finset (Fin d → ℝ)), A.Nonempty → 0 < d →
    ((d : ℝ) / (2*d-1)) * Real.log A.card ≤ Real.log (AnchorComb.R2 A) / 2 +
    10 * (d : ℝ) + 10 * (Real.log ((1 + Nat.log 2 A.card : ℕ) : ℝ))^2

def Bridge : Prop := ∀ (A : Finset ℕ), (∀ a ∈ A, 0 < a) → 2 ≤ A.card →
    let K : ℝ := ((cofactors A).card : ℝ)^2 / A.card
    ∃ d : ℕ, (d : ℝ) ≤ (40 / Real.log 2) * Real.log K ∧
      ∃ B : Finset (Fin d → ℝ), B.Nonempty ∧
        K ^ (-17 : ℝ) * A.card ≤ B.card ∧ B.card ≤ A.card ∧
        (posDiff B).card ≤ (cofactors A).card

lemma anchor_bound {d : ℕ} (B : Finset (Fin d → ℝ)) (h : B.Nonempty) :
    0 < AnchorComb.R2 B ∧ AnchorComb.R2 B ≤ (posDiff B).card ^ 2 := by
  classical
  have hc (s : Bool) (z : Fin d → ℝ) (hz : z ∈ B) :
      AnchorComb.count s B z ≤ (posDiff B).card := by
    unfold AnchorComb.count
    apply Finset.card_le_card
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    rw [mem_posDiff]
    cases s
    · exact ⟨z,hz,x,hx,rfl⟩
    · exact ⟨x,hx,z,hz,rfl⟩
  refine ⟨?_,?_⟩
  · obtain ⟨z,hz⟩ := h
    exact lt_of_lt_of_le (Nat.mul_pos (AnchorComb.cntpos true ⟨z,hz⟩ z)
      (AnchorComb.cntpos false ⟨z,hz⟩ z)) (AnchorComb.at_le hz)
  · unfold AnchorComb.R2
    apply Finset.sup_le
    intro z hz
    rw [AnchorComb.prodAt,pow_two]
    exact Nat.mul_le_mul (hc true z hz) (hc false z hz)

lemma log_error {N : ℕ} (hp : 0 < N) {u : ℝ} (hu : 1000000000000 ≤ u)
    (hN : Real.log N ≤ u^2) :
    (Real.log ((1 + Nat.log 2 N : ℕ) : ℝ))^2 ≤ u/100 := by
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
  change (Real.log w)^2 ≤ u/100
  by_contra! hh
  have hx := pow_le_pow_left₀ (by linarith : 0 ≤ u/100) hh.le 3
  have hy := mul_le_mul_of_nonneg_right hu (sq_nonneg u)
  nlinarith only [he, hw', hx, hy, hu]

lemma incompatible {u d W z e : ℝ} (hu : 1000000000000 ≤ u)
    (hd : 1 ≤ d) (hd' : d ≤ u/12) (hw : u^2-u/10 ≤ W)
    (hz : z ≤ u^2/2+u/10000) (he : e ≤ u/100)
    (hg : d/(2*d-1)*W ≤ z+10*d+10*e) : False := by
  have den : 0 < 2*d-1 := by linarith
  have h1 : W/2+2*u ≤ d/(2*d-1)*W := by
    rw [div_mul_eq_mul_div,le_div_iff₀ den]
    have h := mul_le_mul_of_nonneg_right hd' (show 0 ≤ u by linarith)
    nlinarith only [h,hu,hw]
  linarith

lemma large_lower (hb : Bridge) (hg : Geometry) (n : ℕ) (hn : 3 ≤ n)
    (hu : (1000000000000:ℝ) ≤ Real.sqrt (Real.log n)) :
    Real.log (n : ℝ) / 2 + Real.sqrt (Real.log n) / 10000 ≤
      Real.log (Erdos539.cofactorThreshold n) := by
  classical
  let u := Real.sqrt (Real.log n)
  change 1000000000000 ≤ u at hu
  have hL : u^2 = Real.log n :=
    Real.sq_sqrt (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
  change Real.log (n : ℝ) / 2 + u / 10000 ≤ Real.log (threshold n)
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
  have hz : Real.log q ≤ u^2/2+u/10000 := by
    rw [hL]
    exact (Real.log_le_log hq hqle).trans hh.le
  have hlower : u^2-1 ≤ Real.log A.card := by
    have h : (n:ℝ) ≤ 2*(A.card:ℝ) := by exact_mod_cast (show n ≤ 2*A.card by omega)
    have h' := Real.log_le_log (show (0:ℝ)<n by exact_mod_cast (show 0<n by omega)) h
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hApos.ne'] at h'
    linarith only [hL,h',Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  let K := q^2/(A.card:ℝ)
  have hK : 0 < K := div_pos (sq_pos_of_pos hq) hApos
  have ht : Real.log K ≤ u/1000 := by
    dsimp [K]
    rw [Real.log_div (pow_ne_zero _ hq.ne') hApos.ne',Real.log_pow]
    norm_num
    linarith only [hu,hlower,hz]
  obtain ⟨d,hd,B,hB,hsize,hup,hD⟩ := hb A hpos hA2
  change (d:ℝ) ≤ (40/Real.log 2)*Real.log K at hd
  change K ^ (-17:ℝ)*(A.card:ℝ) ≤ B.card at hsize
  have hw : u^2-u/10 ≤ Real.log B.card := by
    have h := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hK _) hApos) hsize
    rw [Real.log_mul (Real.rpow_pos_of_pos hK _).ne' hApos.ne', Real.log_rpow hK] at h
    linarith only [h,ht,hlower,hu]
  have hdpos : 0 < d := by
    by_contra! hz'
    have hzero : d = 0 := by omega
    subst d
    have hsmall : B.card ≤ 1 := Finset.card_le_one.mpr (by
      intro x _ y _
      funext i
      exact Fin.elim0 i)
    have hone : B.card = 1 := by have := hB.card_pos; omega
    rw [hone, Nat.cast_one, Real.log_one] at hw
    nlinarith only [hu,hw]
  have hd' : (d:ℝ) ≤ u/12 := by
    have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [div_mul_eq_mul_div,le_div_iff₀ hp] at hd
    have htwo : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith only [hd,ht,hu,mul_le_mul_of_nonneg_left htwo (show (0:ℝ) ≤ d by positivity)]
  have hN : Real.log B.card ≤ u^2 := by
    rw [hL]
    apply Real.log_le_log
    · exact_mod_cast hB.card_pos
    · exact_mod_cast (show B.card ≤ n by omega)
  obtain ⟨hr,hr'⟩ := anchor_bound B hB
  have hR : (AnchorComb.R2 B:ℝ) ≤ q^2 := by
    dsimp [q]
    exact_mod_cast hr'.trans (Nat.pow_le_pow_left hD 2)
  have hroot : Real.log (AnchorComb.R2 B) / 2 ≤ Real.log q := by
    have he := Real.log_le_log (show (0:ℝ)<AnchorComb.R2 B by exact_mod_cast hr) hR
    rw [Real.log_pow] at he
    norm_num at he
    linarith
  exact incompatible hu (by exact_mod_cast hdpos) hd' hw (hroot.trans hz)
    (log_error hB.card_pos hu hN) (hg d B hB hdpos)

theorem eventual_lower (hb : Bridge) (hg : Geometry) :
    ∀ᶠ n : ℕ in atTop, Real.log (n:ℝ)/2 + Real.sqrt (Real.log n)/10000 ≤
      Real.log (Erdos539.cofactorThreshold n) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 3, hs.eventually (eventually_ge_atTop 1000000000000)]
    with n hn hu
  exact large_lower hb hg n hn hu

theorem eventual_exp (hb : Bridge) (hg : Geometry) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt (n:ℝ) * Real.exp (Real.sqrt (Real.log n)/10000) ≤
      (Erdos539.cofactorThreshold n : ℝ) := by
  filter_upwards [eventual_lower hb hg, eventually_ge_atTop 2] with n h hn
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
end CofactorGrowth
