import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace AnchorScalar
noncomputable def E (d : ℝ) := d / (2*d - 1)

lemma bounds {d : ℝ} (hd : 1 ≤ d) : 0 ≤ E d ∧ E d ≤ 1 := by
  have hp : 0 < 2*d-1 := by linarith
  constructor
  · exact div_nonneg (by linarith) hp.le
  · exact (div_le_iff₀ hp).2 (by linarith)

lemma decreasing {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : E b ≤ E a := by
  unfold E
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith

lemma convex {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a+b) ≤ (a+b-1)*(E a + E b) := by
  have pa : 0 < 2*a-1 := by linarith
  have pb : 0 < 2*b-1 := by linarith
  have eqn : ((a+b-1)*(E a + E b)-(a+b))*(2*a-1)*(2*b-1)
      = (a-b)^2 := by
    unfold E
    have pa' : a*2-1 ≠ 0 := by linarith
    have pb' : b*2-1 ≠ 0 := by linarith
    field_simp [pa.ne', pb.ne', pa', pb']
    <;> ring
  have pos : 0 ≤ ((a+b-1)*(E a + E b)-(a+b))*(2*a-1)*(2*b-1) := by
    rw [eqn]; positivity
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left pos pb) pa)

lemma credit {d S t : ℝ} (hd : 2 ≤ d) (h : d ≤ (d-1)*S) (_hS : S ≤ 2) (ht : 0 ≤ t) :
    10*d + 20*t^2 + 1 + S*(d+3) + t ≤ (1+S)*(10*d+10*t^2) := by
  have hs : 1 ≤ S := by nlinarith
  have hsd : 1 ≤ (S-1)*d := by nlinarith
  have aux : t ≤ d+(S-1)*t^2 := by
    rcases le_total t d with h'|h'
    · nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg t)]
    · have : 1 ≤ (S-1)*t := le_trans hsd (mul_le_mul_of_nonneg_left h' (by linarith))
      nlinarith [mul_le_mul_of_nonneg_right this ht]
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg t)]

theorem step {a b d t n u v p q z zu zv : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hd : d=a+b) (ht : 0 ≤ t) (hn : 0 ≤ n)
    (order : q ≤ p) (pq : p+q ≤ 2*z)
    (nu : n ≤ d+3+q+t+u) (nv : n ≤ d+3+p+v)
    (uv : zu+zv ≤ 1+z)
    (iu : E a*u ≤ zu+10*a+10*t^2) (iv : E b*v ≤ zv+10*b+10*t^2) :
    E d*n ≤ z+10*d+10*t^2 := by
  have hb : 1 ≤ b := ha.trans hab
  have hdd : 2 ≤ d := by linarith
  obtain ⟨ea,ea'⟩ := bounds ha
  obtain ⟨eb,eb'⟩ := bounds hb
  let S := E a + E b
  have hs : d ≤ (d-1)*S := by rw [hd]; exact convex ha hb
  have s0 : 0 ≤ S := add_nonneg ea eb
  have s2 : S ≤ 2 := by dsimp [S]; linarith
  have rel : (1+S)*E d ≤ S := by
    unfold E
    rw [← mul_div_assoc, div_le_iff₀ (show 0 < 2*d-1 by linarith)]
    nlinarith only [hs]
  have cost : E a*q + E b*p ≤ S*z := by
    have := mul_nonneg (sub_nonneg.mpr (decreasing ha hab)) (sub_nonneg.mpr order)
    have h' := mul_le_mul_of_nonneg_left pq s0
    dsimp [S] at h' ⊢
    nlinarith only [this,h']
  have sum : S*n ≤ (1+S)*z+10*d+20*t^2+1+S*(d+3)+t := by
    have hu := mul_le_mul_of_nonneg_left nu ea
    have hv := mul_le_mul_of_nonneg_left nv eb
    have ht' := mul_le_mul_of_nonneg_right ea' ht
    dsimp [S] at cost ⊢
    nlinarith only [hu,hv,iu,iv,uv,cost,ht',hd]
  have hc := credit hdd hs s2 ht
  have hh := mul_le_mul_of_nonneg_right rel hn
  apply le_of_mul_le_mul_left _ (show 0 < 1+S by linarith)
  nlinarith only [hh,hc,sum]

end AnchorScalar
