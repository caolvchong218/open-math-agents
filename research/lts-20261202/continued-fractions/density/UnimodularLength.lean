import OMAStatements.S_oeis_a336344

/- Two input ratios having equal Euclidean lengths in both orientations retain that
   property under a common nonnegative determinant-one linear fractional map. -/
namespace A336344Period
open OMA.S_oeis_a336344

def SameLengths (x y u v : ℕ) : Prop :=
  cfLen x y = cfLen u v ∧ cfLen y x = cfLen v u

lemma len_add (x y : ℕ) : cfLen (x+y) y = cfLen x y := by
  cases y with
  | zero => simp [cfLen]
  | succ y =>
    conv_lhs => rw [cfLen]
    conv_rhs => rw [cfLen]
    simp

lemma len_of_lt {x y : ℕ} (h : x<y) : cfLen x y = cfLen y x + 1 := by
  cases y with
  | zero => omega
  | succ y => rw [cfLen, Nat.mod_eq_of_lt h]

lemma SameLengths.swap {x y u v : ℕ} (h : SameLengths x y u v) :
    SameLengths y x v u := ⟨h.2,h.1⟩

lemma SameLengths.add_first {x y u v : ℕ} (h : SameLengths x y u v) (hx : 0<x) (hu : 0<u) :
    SameLengths (x+y) y (u+v) v := by
  constructor
  · simpa [len_add] using h.1
  · rw [len_of_lt (show y<x+y by omega), len_of_lt (show v<u+v by omega), len_add, len_add, h.1]

lemma SameLengths.add_second {x y u v : ℕ} (h : SameLengths x y u v) (hy : 0<y) (hv : 0<v) :
    SameLengths x (x+y) u (u+v) := by
  simpa [add_comm] using (h.swap.add_first hy hv).swap

theorem transform (a b c d : ℕ) (det : a*d=b*c+1) {x y u v : ℕ}
    (hx : 0<x) (hy : 0<y) (hu : 0<u) (hv : 0<v) (h : SameLengths x y u v) :
    SameLengths (a*x+b*y) (c*x+d*y) (a*u+b*v) (c*u+d*v) := by
  by_cases hac : c ≤ a
  · by_cases hbd : d ≤ b
    · obtain ⟨A,rfl⟩ := Nat.exists_eq_add_of_le hac
      obtain ⟨B,rfl⟩ := Nat.exists_eq_add_of_le hbd
      have de : A*d = B*c+1 := by nlinarith [det]
      have ha : 0<A := by by_contra! hz; simp [show A=0 by omega] at de
      have hd : 0<d := by by_contra! hz; simp [show d=0 by omega] at de
      have ih := transform A B c d de hx hy hu hv h
      have ht := ih.add_first (by positivity) (by positivity)
      simpa only [add_mul, add_assoc, add_left_comm, add_comm] using ht
    · have hlt : b+1 ≤ d := by omega
      by_cases he : c=a
      · subst c
        obtain ⟨D,rfl⟩ := Nat.exists_eq_add_of_le hlt
        have de : a*(1+D)=b*0+1 := by nlinarith [det]
        have hz : 0<a := by by_contra! hh; simp [show a=0 by omega] at de
        have ih := transform a b 0 (1+D) de hx hy hu hv h
        have ht := ih.add_second (by positivity) (by positivity)
        convert ht using 1 <;> ring
      · have hb : (c+1)*(b+1) ≤ a*d := Nat.mul_le_mul (by omega) hlt
        have hzero : b=0 ∧ c=0 := by constructor <;> nlinarith [det,hb]
        obtain ⟨rfl,rfl⟩ := hzero
        have head : a*d=1 := by simpa using det
        have ha : a=1 := by
          have had : a ∣ 1 := ⟨d,head.symm⟩
          simpa using had
        subst a
        have hd : d=1 := by simpa using head
        subst d
        simpa using h
  · have hbd : b≤d := by
      by_contra! hn
      have hle : a*d ≤ b*c := le_trans (Nat.mul_le_mul (by omega : a≤c) (by omega : d≤b)) (le_of_eq (Nat.mul_comm _ _))
      omega
    obtain ⟨C,rfl⟩ := Nat.exists_eq_add_of_le (by omega : a≤c)
    obtain ⟨D,rfl⟩ := Nat.exists_eq_add_of_le hbd
    have de : a*D=b*C+1 := by nlinarith [det]
    have hd : 0<D := by by_contra! hz; simp [show D=0 by omega] at de
    have ha : 0<a := by by_contra! hz; simp [show a=0 by omega] at de
    have ih := transform a b C D de hx hy hu hv h
    have ht := ih.add_second (by positivity) (by positivity)
    simpa only [add_mul, add_assoc, add_left_comm, add_comm] using ht
termination_by a+b+c+d
decreasing_by all_goals omega

end A336344Period
