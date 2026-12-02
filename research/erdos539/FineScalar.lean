import AnchorScalar
namespace FineScalar
open AnchorScalar
lemma credit {d S t : ℝ} (hd : 2 ≤ d) (h : d ≤ (d-1)*S) (_hS : S ≤ 2) (ht : 0 ≤ t) :
    (4/5)*d + 2000*(1+t)^2 + 1 + S*((7/10)*(d+3)) + t ≤ (1+S)*((4/5)*d+1000*(1+t)^2) := by
  have hs : 1 ≤ S := by nlinarith
  have hsd : 1 ≤ (S-1)*d := by nlinarith
  have aux : 6+t ≤ d/10+1000*(S-1)*(1+t)^2 := by
    rcases le_total (1+t) (d/100) with h'|h'
    · nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg (1+t))]
    · have hx : 1/100 ≤ (S-1)*(1+t) := by
        nlinarith only [hsd,mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr hs)]
      nlinarith [mul_le_mul_of_nonneg_right hx (show 0 ≤ 1+t by linarith)]
  nlinarith only [aux, _hS, hsd]

theorem step {a b d t n u v p q z zu zv : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hd : d=a+b) (ht : 0 ≤ t) (hn : 0 ≤ n)
    (order : q ≤ p) (pq : p+q ≤ 2*z)
    (nu : n ≤ (7/10)*(d+3)+q+t+u) (nv : n ≤ (7/10)*(d+3)+p+v)
    (uv : zu+zv ≤ 1+z)
    (iu : E a*u ≤ zu+(4/5)*a+1000*(1+t)^2) (iv : E b*v ≤ zv+(4/5)*b+1000*(1+t)^2) :
    E d*n ≤ z+(4/5)*d+1000*(1+t)^2 := by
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
  have sum : S*n ≤ (1+S)*z+(4/5)*d+2000*(1+t)^2+1+S*((7/10)*(d+3))+t := by
    have hu := mul_le_mul_of_nonneg_left nu ea
    have hv := mul_le_mul_of_nonneg_left nv eb
    have ht' := mul_le_mul_of_nonneg_right ea' ht
    dsimp [S] at cost ⊢
    nlinarith only [hu,hv,iu,iv,uv,cost,ht',hd]
  have hc := credit hdd hs s2 ht
  have hh := mul_le_mul_of_nonneg_right rel hn
  apply le_of_mul_le_mul_left _ (show 0 < 1+S by linarith)
  nlinarith only [hh,hc,sum]

end FineScalar

