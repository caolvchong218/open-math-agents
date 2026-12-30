import Lean

namespace E151Next.Frontier14.Slope.Patch.Narrow

set_option maxHeartbeats 1600000 in
theorem evaluate {d t s e m p b r a f q : Nat}
    (q3 : t=3 → q=2) (q4 : t=4 → q=6) (q5 : t=5 → q=12)
    (hi : d ≤ 13) (raw : s ≤ (14-d)*t) (walk : 10*t+s ≤ e+m+42) (mix : p ≤ m)
    (bs : b ≤ s) (small : r ≤ t) (paid : (13-d+(t-1))*r = a)
    (full : d=13 → s=0 ∧ 9*t ≤ 13+9*p+e+r)
    (near : d=12 → s ≤ 2 ∧ (t=2 → p=0 → (e=0 → (s=1 → 1≤b+r ∨ 3≤f) ∧ (s=2 → 3≤b+r)) ∧
      (s=2 → 2 ≤ b+r ∨ 4 ≤ b+r+2*e)) ∧ (0<s → 9*t+s ≤ 24+8*p+e))
    (two : d=11 → 2*s ≤ 8+b ∧ (p=0 → e=0 → b=0 → r=0 → s≤3) ∧ (t=2 → s=5 → 3 ≤ b) ∧ (t=2 → s=6 → 6 ≤ b))
    (three : d=10 → (t=2 ∨ t=3) → 2*s ≤ 2*(2*t+2)+b) :
    210*t + 30*r + 70*s ≤ 240 + 110*((13-d)*t) + 82*e + 82*m + 98*p +
      54*q + 30*b + 35*a + 14*f := by
  have pos : d < 13 → r ≤ a := fun low => by
    rw [← paid]
    exact Nat.le_mul_of_pos_left r (by omega)
  by_cases big : 6 ≤ t
  · clear full near two three paid pos raw
    omega
  by_cases d4 : 4 ≤ 13-d
  · have l := Nat.mul_le_mul_right t d4
    have h := pos (by omega)
    clear full near two three pos paid
    rw [show 14-d = 13-d + 1 by omega,Nat.add_mul,Nat.one_mul] at raw
    by_cases sm : t ≤ 2
    · omega
    by_cases th : t = 3
    · have := q3 th; omega
    omega
  rcases (show d=10 ∨ d=11 ∨ d=12 ∨ d=13 by omega) with hd|hd|hd|hd
  · have h := pos (by omega)
    specialize three hd
    clear near two full pos paid
    rw [hd] at raw ⊢
    by_cases middle : t=2 ∨ t=3
    · specialize three middle; omega
    clear three
    omega
  · have h : 2*r ≤ a := by rw [← paid]; exact Nat.mul_le_mul_right _ (by omega)
    obtain ⟨few,thin,five,six⟩ := two hd
    clear near two full three pos paid
    rw [hd] at raw ⊢
    by_cases t2 : t=2
    · specialize five t2
      specialize six t2
      by_cases four : s=4
      · by_cases all : p=0 ∧ e=0 ∧ b=0 ∧ r=0
        · have := thin all.1 all.2.1 all.2.2.1 all.2.2.2; omega
        clear thin five six
        omega
      clear thin
      omega
    clear thin five six
    by_cases t3 : t=3 <;> omega
  · obtain ⟨cap,pair,few⟩ := near hd
    rw [hd] at raw ⊢
    have h := pos (by omega)
    clear full near two three pos
    by_cases hit : t=2 ∧ p=0
    · have eq : 2*r=a := by rw [hd,hit.1] at paid; exact paid
      obtain ⟨lo,hi'⟩ := pair hit.1 hit.2
      clear pair few paid
      by_cases ow : s=2
      · have hw := hi' ow
        by_cases ez : e=0
        · have := (lo ez).2 ow; omega
        clear lo
        omega
      by_cases ez : e=0
      · have := (lo ez).1; omega
      clear lo
      omega
    clear pair paid
    by_cases positive : 0<s
    · specialize few positive
      omega
    clear few
    omega
  · obtain ⟨zero,pr⟩ := full hd
    clear full near two three pos
    rw [hd]
    by_cases top : t ≤ 1
    · omega
    have A : r ≤ a := by rw [← paid]; exact Nat.le_mul_of_pos_left r (by omega)
    by_cases enough : t ≤ p+1 <;> omega


end E151Next.Frontier14.Slope.Patch.Narrow
#print axioms E151Next.Frontier14.Slope.Patch.Narrow.evaluate
