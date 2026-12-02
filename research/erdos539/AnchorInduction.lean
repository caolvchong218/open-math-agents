import AnchorScalar
import AnchorComb

namespace AnchorInduction
noncomputable section
open AnchorComb AnchorScalar

def ell (n : ℕ) := Real.log (n : ℝ)
lemma mono {m n : ℕ} (h : 0 < m) (h' : m ≤ n) : ell m ≤ ell n :=
  Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast h')
lemma nn {n : ℕ} (h : 0 < n) : 0 ≤ ell n :=
  Real.log_nonneg (by exact_mod_cast h)
lemma prod {m n : ℕ} (h : 0 < m) (h' : 0 < n) : ell (m*n) = ell m + ell n := by
  unfold ell
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
lemma powL (m n : ℕ) : ell (m^n) = (n:ℝ)*ell m := by
  simp [ell, Real.log_pow]
lemma two : ell 2 ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  unfold ell
  norm_num at *
  assumption
lemma rpos {ι : Type} [Fintype ι] {A : Finset (ι → ℝ)} (h : A.Nonempty) :
    0 < R2 A := by
  obtain ⟨z,hz⟩ := h
  exact lt_of_lt_of_le (Nat.mul_pos (cntpos true ⟨z,hz⟩ z)
    (cntpos false ⟨z,hz⟩ z)) (at_le hz)

def Splits : Prop := ∀ {ι : Type} [Fintype ι] (A : Finset (ι → ℝ)), A.Nonempty →
  A.card^2 ≤ (2^(Fintype.card ι+1))^2 * R2 A ∨
  ∃ (κ τ : Type) (_ : Fintype κ) (_ : Fintype τ) (P Q : ℕ)
    (U : Finset (κ → ℝ)) (V : Finset (τ → ℝ)),
    0 < Fintype.card κ ∧ Fintype.card κ ≤ Fintype.card τ ∧
    Fintype.card ι = Fintype.card κ + Fintype.card τ ∧
    0 < Q ∧ Q ≤ P ∧ P*Q ≤ R2 A ∧ U.Nonempty ∧ V.Nonempty ∧
    U.card ≤ A.card ∧ V.card ≤ A.card ∧
    A.card ≤ 2^(Fintype.card ι+3)*Q*(1+Nat.log 2 A.card)*U.card ∧
    A.card ≤ 2^(Fintype.card ι+3)*P*V.card ∧ R2 U * R2 V ≤ 2*R2 A

lemma main (hh : Splits) (t : ℝ) (ht : 0 ≤ t) (d : ℕ) :
    ∀ {ι : Type} [Fintype ι] (A : Finset (ι → ℝ)), A.Nonempty →
      Fintype.card ι = d → 0 < d → ell (1+Nat.log 2 A.card) ≤ t →
      E d * ell A.card ≤ ell (R2 A) / 2 + 10*(d:ℝ)+10*t^2 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro ι inst A hn eq hd htA
    have hr := rpos hn
    have hc := hn.card_pos
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    rcases hh A hn with h | ⟨κ,τ,ik,it,P,Q,U,V,hk,hkt,hs,hq,hqp,hpq,hu,hv,huA,hvA,hnu,hnv,huv⟩
    · rw [eq] at h
      have h' := mono (by positivity) h
      rw [prod (by positivity) hr, powL, powL, powL] at h'
      push_cast at h'
      have he := mul_le_mul_of_nonneg_right (bounds hd').2 (nn hc)
      have hl := mul_le_mul_of_nonneg_left two (show 0 ≤ (d:ℝ)+1 by positivity)
      nlinarith only [he, hl, h', hd', sq_nonneg t]
    · let _ : Fintype κ := ik
      let _ : Fintype τ := it
      rw [eq] at hs hnu hnv
      have hp := lt_of_lt_of_le hq hqp
      have hcu := hu.card_pos
      have hcv := hv.card_pos
      have hru := rpos hu
      have hrv := rpos hv
      have help : ∀ m ≤ A.card, ell (1+Nat.log 2 m) ≤ t := fun m hm =>
        (mono (by omega) (Nat.add_le_add_left (Nat.log_mono_right hm) 1)).trans htA
      have iu := ih (Fintype.card κ) (by omega) U hu rfl hk (help _ huA)
      have iv := ih (Fintype.card τ) (by omega) V hv rfl (by omega) (help _ hvA)
      have p1 := mono (Nat.mul_pos hp hq) hpq
      rw [prod hp hq] at p1
      have p2 := mono hc hnu
      rw [prod (by positivity) hcu, prod (by positivity) (by positivity),
        prod (by positivity) hq, powL] at p2
      have p3 := mono hc hnv
      rw [prod (by positivity) hcv, prod (by positivity) hp, powL] at p3
      have p4 := mono (Nat.mul_pos hru hrv) huv
      rw [prod hru hrv, prod (by norm_num) hr] at p4
      push_cast at p2 p3
      have hl := mul_le_mul_of_nonneg_left two (show 0 ≤ (d:ℝ)+3 by positivity)
      exact AnchorScalar.step (by exact_mod_cast hk) (by exact_mod_cast hkt)
        (by exact_mod_cast hs) ht (nn hc) (mono hq hqp) (by linarith only [p1])
        (by linarith only [p2,hl,htA]) (by linarith only [p3,hl])
        (by linarith only [p4,two]) iu iv

theorem bound_of_splits (hh : Splits) {ι : Type} [Fintype ι] (A : Finset (ι → ℝ))
    (hn : A.Nonempty) (hd : 0 < Fintype.card ι) :
    AnchorScalar.E (Fintype.card ι) * Real.log A.card ≤ Real.log (AnchorComb.R2 A) / 2
        + 10 * (Fintype.card ι : ℝ) + 10 * (Real.log ((1 + Nat.log 2 A.card : ℕ) : ℝ))^2 :=
  main hh _ (nn (by omega)) _ A hn rfl hd le_rfl
theorem bound {ι : Type} [Fintype ι] (A : Finset (ι → ℝ))
    (hn : A.Nonempty) (hd : 0 < Fintype.card ι) :
    AnchorScalar.E (Fintype.card ι) * Real.log A.card ≤ Real.log (AnchorComb.R2 A) / 2
      + 10 * (Fintype.card ι : ℝ) + 10 * (Real.log ((1 + Nat.log 2 A.card : ℕ) : ℝ))^2 :=
  bound_of_splits (@AnchorComb.split) A hn hd

end
end AnchorInduction
#print axioms AnchorInduction.bound
