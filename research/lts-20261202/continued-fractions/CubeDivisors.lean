import OMAStatements.S_oeis_a336344

/-!
# Cube-divisor criteria for continued-fraction length doubling

The Euclidean induction follows the terminal/prepend argument of the registered
first reduction of OEIS A336344. Each family below supplies actual quotients of
the two continued fractions and handles its finite initial segment separately.
-/
namespace A336344CubeDivisors
open OMA.S_oeis_a336344

def Good (n : ℕ) : Prop := ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧
  cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k

def Chain (a b l : ℕ) : Prop :=
  0 < b ∧ b < a ∧ Nat.gcd a b = 1 ∧ cfLen a b = l

lemma terminal (a : ℕ) (ha : 2 ≤ a) : Chain a 1 1 := by
  refine ⟨by decide, ha, Nat.gcd_one_right _, ?_⟩
  rw [cfLen, Nat.mod_one, cfLen]

lemma step (q a b c l : ℕ) (hq : 0 < q) (eqn : c = q*a+b)
    (h : Chain a b l) : Chain c a (l+1) := by
  subst c
  obtain ⟨hb, hba, hg, hl⟩ := h
  have hm : (q*a+b) % a = b := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hba]
  refine ⟨by omega, by nlinarith [Nat.mul_le_mul_right a hq], ?_, ?_⟩
  · rw [Nat.gcd_comm, Nat.gcd_rec, hm, Nat.gcd_comm, hg]
  · obtain ⟨u, hu⟩ : ∃ u, a = u+1 := ⟨a-1, by omega⟩
    rw [hu, cfLen, ← hu, hm, hl]


private lemma prepend (q : ℕ) {a b l : ℕ} (hq : 0 < q)
    (h : Chain a b l) : Chain (q*a+b) a (l+1) :=
  step q a b (q*a+b) l hq rfl h

private lemma finish {n k a b l c d m : ℕ}
    (h : Chain a b l) (j : Chain c d m)
    (ha : a=n) (hb : b=k) (hc : c=n^2) (hd : d=k^2) (hl : m=2*l) :
    Good n := by
  subst a; subst b; subst c; subst d
  exact ⟨k,h.1,h.2.1.le,h.2.2.1,by rw [j.2.2.2,h.2.2.2,hl]⟩


private theorem tail53 (x y : ℕ) : Good ((53+96*x)^3*(54+32*y)) := by
  have s0 := terminal (7) (by omega)
  have s1 := prepend (1) (by positivity) s0
  have s2 := prepend (5 + 12*x) (by positivity) s1
  have s3 := prepend (1) (by positivity) s2
  have s4 := prepend (2) (by positivity) s3
  have s5 := prepend (1) (by positivity) s4
  have s6 := prepend (357 + 212*y + 648*x + 384*x*y) (by positivity) s5
  have s7 := prepend (106 + 192*x) (by positivity) s6
  have b0 := terminal (2) (by omega)
  have b1 := prepend (2) (by positivity) b0
  have b2 := prepend (1) (by positivity) b1
  have b3 := prepend (2) (by positivity) b2
  have b4 := prepend (3) (by positivity) b3
  have b5 := prepend (14 + 53*x + 48*x^2) (by positivity) b4
  have b6 := prepend (3) (by positivity) b5
  have b7 := prepend (431 + 256*y) (by positivity) b6
  have b8 := prepend (1) (by positivity) b7
  have b9 := prepend (2) (by positivity) b8
  have b10 := prepend (58 + 212*x + 192*x^2) (by positivity) b9
  have b11 := prepend (5) (by positivity) b10
  have b12 := prepend (2) (by positivity) b11
  have b13 := prepend (1) (by positivity) b12
  have b14 := prepend (1 + y) (by positivity) b13
  have b15 := prepend (11236 + 40704*x + 36864*x^2) (by positivity) b14
  exact finish (n := (53+96*x)^3*(54+32*y)) (k := (75841 + 44944*y + 274752*x + 162816*x*y + 248832*x^2 + 147456*x^2*y)) s7 b15 (by ring) (by ring) (by ring) (by ring) (by decide)

private theorem first53mod96 (x : ℕ) : Good ((53+96*x)^3*22) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (1) (by positivity) s0
  have s2 := prepend (2) (by positivity) s1
  have s3 := prepend (6 + 12*x) (by positivity) s2
  have s4 := prepend (3) (by positivity) s3
  have s5 := prepend (1) (by positivity) s4
  have s6 := prepend (144 + 264*x) (by positivity) s5
  have s7 := prepend (1) (by positivity) s6
  have s8 := prepend (105 + 192*x) (by positivity) s7
  have b0 := terminal (21) (by omega)
  have b1 := prepend (2) (by positivity) b0
  have b2 := prepend (1) (by positivity) b1
  have b3 := prepend (13 + 53*x + 48*x^2) (by positivity) b2
  have b4 := prepend (1) (by positivity) b3
  have b5 := prepend (23) (by positivity) b4
  have b6 := prepend (2) (by positivity) b5
  have b7 := prepend (1) (by positivity) b6
  have b8 := prepend (2) (by positivity) b7
  have b9 := prepend (2) (by positivity) b8
  have b10 := prepend (2) (by positivity) b9
  have b11 := prepend (1) (by positivity) b10
  have b12 := prepend (57 + 212*x + 192*x^2) (by positivity) b11
  have b13 := prepend (1) (by positivity) b12
  have b14 := prepend (4) (by positivity) b13
  have b15 := prepend (1) (by positivity) b14
  have b16 := prepend (1) (by positivity) b15
  have b17 := prepend (11234 + 40704*x + 36864*x^2) (by positivity) b16
  exact finish (n := (53+96*x)^3*22) (k := (30901 + 111936*x + 101376*x^2)) s8 b17 (by ring) (by ring) (by ring) (by ring) (by decide)

private theorem cube53 (q n : ℕ) (hq : q % 96 = 53)
    (hn : n % 32 = 30) (hd : q^3 ∣ n) : Good n := by
  obtain ⟨u,rfl⟩ := hd
  have hq32 : q % 32 = 21 := by omega
  have hpow : q^3 % 32 = 13 := by
    rw [Nat.pow_mod, hq32] <;> decide
  rw [Nat.mul_mod, hpow] at hn
  have hu : u % 32 = 22 := by omega
  obtain ⟨y,hy⟩ : ∃ y, u = 22+32*y := ⟨u/32,by omega⟩
  cases y with
  | zero =>
    simp at hy
    subst u
    by_cases h : q % 96 = 53
    · obtain ⟨x,rfl⟩ : ∃ x, q = 53+96*x := ⟨q/96, by omega⟩
      exact first53mod96 x
    omega
  | succ y =>
    obtain ⟨x,rfl⟩ : ∃ x, q = 53+96*x := ⟨q/96,by omega⟩
    rw [hy]
    convert tail53 x y using 1 <;> ring

private theorem tail75 (x y : ℕ) : Good ((75+96*x)^3*(42+32*y)) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (1) (by positivity) s0
  have s2 := prepend (1) (by positivity) s1
  have s3 := prepend (1) (by positivity) s2
  have s4 := prepend (8 + 12*x) (by positivity) s3
  have s5 := prepend (1) (by positivity) s4
  have s6 := prepend (2) (by positivity) s5
  have s7 := prepend (1) (by positivity) s6
  have s8 := prepend (393 + 300*y + 504*x + 384*x*y) (by positivity) s7
  have s9 := prepend (150 + 192*x) (by positivity) s8
  have b0 := terminal (21) (by omega)
  have b1 := prepend (2) (by positivity) b0
  have b2 := prepend (1) (by positivity) b1
  have b3 := prepend (28 + 75*x + 48*x^2) (by positivity) b2
  have b4 := prepend (1) (by positivity) b3
  have b5 := prepend (1) (by positivity) b4
  have b6 := prepend (1) (by positivity) b5
  have b7 := prepend (1) (by positivity) b6
  have b8 := prepend (1) (by positivity) b7
  have b9 := prepend (46 + 36*y) (by positivity) b8
  have b10 := prepend (1) (by positivity) b9
  have b11 := prepend (1) (by positivity) b10
  have b12 := prepend (1) (by positivity) b11
  have b13 := prepend (2) (by positivity) b12
  have b14 := prepend (116 + 300*x + 192*x^2) (by positivity) b13
  have b15 := prepend (1) (by positivity) b14
  have b16 := prepend (4) (by positivity) b15
  have b17 := prepend (3) (by positivity) b16
  have b18 := prepend (1 + y) (by positivity) b17
  have b19 := prepend (22500 + 57600*x + 36864*x^2) (by positivity) b18
  exact finish (n := (75+96*x)^3*(42+32*y)) (k := (118123 + 90000*y + 302400*x + 230400*x*y + 193536*x^2 + 147456*x^2*y)) s9 b19 (by ring) (by ring) (by ring) (by ring) (by decide)

private theorem first75mod96 (x : ℕ) : Good ((75+96*x)^3*10) := by
  have s0 := terminal (11) (by omega)
  have s1 := prepend (1) (by positivity) s0
  have s2 := prepend (58592 + 225000*x + 288000*x^2 + 122880*x^3) (by positivity) s1
  have s3 := prepend (1) (by positivity) s2
  have s4 := prepend (4) (by positivity) s3
  have s5 := prepend (1) (by positivity) s4
  have b0 := terminal (24) (by omega)
  have b1 := prepend (35156 + 135000*x + 172800*x^2 + 73728*x^3) (by positivity) b0
  have b2 := prepend (5) (by positivity) b1
  have b3 := prepend (23) (by positivity) b2
  have b4 := prepend (1) (by positivity) b3
  have b5 := prepend (4) (by positivity) b4
  have b6 := prepend (976 + 3750*x + 4800*x^2 + 2048*x^3) (by positivity) b5
  have b7 := prepend (2) (by positivity) b6
  have b8 := prepend (1) (by positivity) b7
  have b9 := prepend (3) (by positivity) b8
  have b10 := prepend (2) (by positivity) b9
  have b11 := prepend (1) (by positivity) b10
  exact finish (n := (75+96*x)^3*10) (k := (3515623 + 13500000*x + 17280000*x^2 + 7372800*x^3)) s5 b11 (by ring) (by ring) (by ring) (by ring) (by decide)

private theorem cube75 (q n : ℕ) (hq : q % 96 = 75)
    (hn : n % 32 = 30) (hd : q^3 ∣ n) : Good n := by
  obtain ⟨u,rfl⟩ := hd
  have hq32 : q % 32 = 11 := by omega
  have hpow : q^3 % 32 = 19 := by
    rw [Nat.pow_mod, hq32] <;> decide
  rw [Nat.mul_mod, hpow] at hn
  have hu : u % 32 = 10 := by omega
  obtain ⟨y,hy⟩ : ∃ y, u = 10+32*y := ⟨u/32,by omega⟩
  cases y with
  | zero =>
    simp at hy
    subst u
    by_cases h : q % 96 = 75
    · obtain ⟨x,rfl⟩ : ∃ x, q = 75+96*x := ⟨q/96, by omega⟩
      exact first75mod96 x
    omega
  | succ y =>
    obtain ⟨x,rfl⟩ : ∃ x, q = 75+96*x := ⟨q/96,by omega⟩
    rw [hy]
    convert tail75 x y using 1 <;> ring

private theorem tail81 (x y : ℕ) : Good ((81+96*x)^3*(62+32*y)) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (1) (by positivity) s0
  have s2 := prepend (2) (by positivity) s1
  have s3 := prepend (9 + 12*x) (by positivity) s2
  have s4 := prepend (1) (by positivity) s3
  have s5 := prepend (2) (by positivity) s4
  have s6 := prepend (1) (by positivity) s5
  have s7 := prepend (627 + 324*y + 744*x + 384*x*y) (by positivity) s6
  have s8 := prepend (162 + 192*x) (by positivity) s7
  have b0 := terminal (3) (by omega)
  have b1 := prepend (2) (by positivity) b0
  have b2 := prepend (1) (by positivity) b1
  have b3 := prepend (2) (by positivity) b2
  have b4 := prepend (2) (by positivity) b3
  have b5 := prepend (33 + 81*x + 48*x^2) (by positivity) b4
  have b6 := prepend (1) (by positivity) b5
  have b7 := prepend (2) (by positivity) b6
  have b8 := prepend (1) (by positivity) b7
  have b9 := prepend (278 + 144*y) (by positivity) b8
  have b10 := prepend (3) (by positivity) b9
  have b11 := prepend (1) (by positivity) b10
  have b12 := prepend (135 + 324*x + 192*x^2) (by positivity) b11
  have b13 := prepend (1) (by positivity) b12
  have b14 := prepend (14) (by positivity) b13
  have b15 := prepend (1) (by positivity) b14
  have b16 := prepend (1 + y) (by positivity) b15
  have b17 := prepend (26244 + 62208*x + 36864*x^2) (by positivity) b16
  exact finish (n := (81+96*x)^3*(62+32*y)) (k := (203389 + 104976*y + 482112*x + 248832*x*y + 285696*x^2 + 147456*x^2*y)) s8 b17 (by ring) (by ring) (by ring) (by ring) (by decide)

private theorem first81mod96 (x : ℕ) : Good ((81+96*x)^3*30) := by
  have s0 := terminal (11) (by omega)
  have s1 := prepend (1) (by positivity) s0
  have s2 := prepend (221432 + 787320*x + 933120*x^2 + 368640*x^3) (by positivity) s1
  have s3 := prepend (1) (by positivity) s2
  have s4 := prepend (4) (by positivity) s3
  have s5 := prepend (1) (by positivity) s4
  have b0 := terminal (24) (by omega)
  have b1 := prepend (132860 + 472392*x + 559872*x^2 + 221184*x^3) (by positivity) b0
  have b2 := prepend (5) (by positivity) b1
  have b3 := prepend (23) (by positivity) b2
  have b4 := prepend (1) (by positivity) b3
  have b5 := prepend (4) (by positivity) b4
  have b6 := prepend (3690 + 13122*x + 15552*x^2 + 6144*x^3) (by positivity) b5
  have b7 := prepend (2) (by positivity) b6
  have b8 := prepend (1) (by positivity) b7
  have b9 := prepend (3) (by positivity) b8
  have b10 := prepend (2) (by positivity) b9
  have b11 := prepend (1) (by positivity) b10
  exact finish (n := (81+96*x)^3*30) (k := (13286023 + 47239200*x + 55987200*x^2 + 22118400*x^3)) s5 b11 (by ring) (by ring) (by ring) (by ring) (by decide)

private theorem cube81 (q n : ℕ) (hq : q % 96 = 81)
    (hn : n % 32 = 30) (hd : q^3 ∣ n) : Good n := by
  obtain ⟨u,rfl⟩ := hd
  have hq32 : q % 32 = 17 := by omega
  have hpow : q^3 % 32 = 17 := by
    rw [Nat.pow_mod, hq32] <;> decide
  rw [Nat.mul_mod, hpow] at hn
  have hu : u % 32 = 30 := by omega
  obtain ⟨y,hy⟩ : ∃ y, u = 30+32*y := ⟨u/32,by omega⟩
  cases y with
  | zero =>
    simp at hy
    subst u
    by_cases h : q % 96 = 81
    · obtain ⟨x,rfl⟩ : ∃ x, q = 81+96*x := ⟨q/96, by omega⟩
      exact first81mod96 x
    omega
  | succ y =>
    obtain ⟨x,rfl⟩ : ∃ x, q = 81+96*x := ⟨q/96,by omega⟩
    rw [hy]
    convert tail81 x y using 1 <;> ring

private theorem tail83 (x y : ℕ) : Good ((83+96*x)^3*(58+32*y)) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (1) (by positivity) s0
  have s2 := prepend (1) (by positivity) s1
  have s3 := prepend (1) (by positivity) s2
  have s4 := prepend (9 + 12*x) (by positivity) s3
  have s5 := prepend (1) (by positivity) s4
  have s6 := prepend (2) (by positivity) s5
  have s7 := prepend (1) (by positivity) s6
  have s8 := prepend (601 + 332*y + 696*x + 384*x*y) (by positivity) s7
  have s9 := prepend (166 + 192*x) (by positivity) s8
  have b0 := terminal (3) (by omega)
  have b1 := prepend (2) (by positivity) b0
  have b2 := prepend (1) (by positivity) b1
  have b3 := prepend (2) (by positivity) b2
  have b4 := prepend (2) (by positivity) b3
  have b5 := prepend (35 + 83*x + 48*x^2) (by positivity) b4
  have b6 := prepend (2) (by positivity) b5
  have b7 := prepend (5) (by positivity) b6
  have b8 := prepend (2) (by positivity) b7
  have b9 := prepend (6 + 4*y) (by positivity) b8
  have b10 := prepend (1) (by positivity) b9
  have b11 := prepend (3) (by positivity) b10
  have b12 := prepend (1) (by positivity) b11
  have b13 := prepend (4) (by positivity) b12
  have b14 := prepend (143 + 332*x + 192*x^2) (by positivity) b13
  have b15 := prepend (3) (by positivity) b14
  have b16 := prepend (4) (by positivity) b15
  have b17 := prepend (1) (by positivity) b16
  have b18 := prepend (1 + y) (by positivity) b17
  have b19 := prepend (27556 + 63744*x + 36864*x^2) (by positivity) b18
  exact finish (n := (83+96*x)^3*(58+32*y)) (k := (199779 + 110224*y + 462144*x + 254976*x*y + 267264*x^2 + 147456*x^2*y)) s9 b19 (by ring) (by ring) (by ring) (by ring) (by decide)

private theorem first83mod864 (x : ℕ) : Good ((83+864*x)^3*26) := by
  have s0 := terminal (3) (by omega)
  have s1 := prepend (1) (by positivity) s0
  have s2 := prepend (1) (by positivity) s1
  have s3 := prepend (2) (by positivity) s2
  have s4 := prepend (1 + 24*x) (by positivity) s3
  have s5 := prepend (1) (by positivity) s4
  have s6 := prepend (10) (by positivity) s5
  have s7 := prepend (1) (by positivity) s6
  have s8 := prepend (89 + 936*x) (by positivity) s7
  have s9 := prepend (332 + 3456*x) (by positivity) s8
  have b0 := terminal (5) (by omega)
  have b1 := prepend (6) (by positivity) b0
  have b2 := prepend (1) (by positivity) b1
  have b3 := prepend (142 + 2988*x + 15552*x^2) (by positivity) b2
  have b4 := prepend (1) (by positivity) b3
  have b5 := prepend (1) (by positivity) b4
  have b6 := prepend (1) (by positivity) b5
  have b7 := prepend (10) (by positivity) b6
  have b8 := prepend (3) (by positivity) b7
  have b9 := prepend (1) (by positivity) b8
  have b10 := prepend (1) (by positivity) b9
  have b11 := prepend (3) (by positivity) b10
  have b12 := prepend (1) (by positivity) b11
  have b13 := prepend (1) (by positivity) b12
  have b14 := prepend (15 + 332*x + 1728*x^2) (by positivity) b13
  have b15 := prepend (2) (by positivity) b14
  have b16 := prepend (1) (by positivity) b15
  have b17 := prepend (1) (by positivity) b16
  have b18 := prepend (2) (by positivity) b17
  have b19 := prepend (110231 + 2294784*x + 11943936*x^2) (by positivity) b18
  exact finish (n := (83+864*x)^3*26) (k := (44777 + 932256*x + 4852224*x^2)) s9 b19 (by ring) (by ring) (by ring) (by ring) (by decide)

private theorem first179mod864 (x : ℕ) : Good ((179+864*x)^3*26) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (1) (by positivity) s0
  have s2 := prepend (2) (by positivity) s1
  have s3 := prepend (7 + 36*x) (by positivity) s2
  have s4 := prepend (11) (by positivity) s3
  have s5 := prepend (1) (by positivity) s4
  have s6 := prepend (192 + 936*x) (by positivity) s5
  have s7 := prepend (1) (by positivity) s6
  have s8 := prepend (1073 + 5184*x) (by positivity) s7
  have b0 := terminal (21) (by omega)
  have b1 := prepend (2) (by positivity) b0
  have b2 := prepend (1) (by positivity) b1
  have b3 := prepend (17 + 179*x + 432*x^2) (by positivity) b2
  have b4 := prepend (1) (by positivity) b3
  have b5 := prepend (6) (by positivity) b4
  have b6 := prepend (1) (by positivity) b5
  have b7 := prepend (2) (by positivity) b6
  have b8 := prepend (1) (by positivity) b7
  have b9 := prepend (1) (by positivity) b8
  have b10 := prepend (5) (by positivity) b9
  have b11 := prepend (4) (by positivity) b10
  have b12 := prepend (1) (by positivity) b11
  have b13 := prepend (10) (by positivity) b12
  have b14 := prepend (74 + 716*x + 1728*x^2) (by positivity) b13
  have b15 := prepend (12) (by positivity) b14
  have b16 := prepend (1) (by positivity) b15
  have b17 := prepend (1153464 + 11135232*x + 26873856*x^2) (by positivity) b16
  exact finish (n := (179+864*x)^3*26) (k := (138845 + 1340352*x + 3234816*x^2)) s8 b17 (by ring) (by ring) (by ring) (by ring) (by decide)

private theorem first275mod864 (x : ℕ) : Good ((275+864*x)^3*26) := by
  have s0 := terminal (6) (by omega)
  have s1 := prepend (11 + 36*x) (by positivity) s0
  have s2 := prepend (3) (by positivity) s1
  have s3 := prepend (2) (by positivity) s2
  have s4 := prepend (3) (by positivity) s3
  have s5 := prepend (148 + 468*x) (by positivity) s4
  have s6 := prepend (1) (by positivity) s5
  have s7 := prepend (2) (by positivity) s6
  have s8 := prepend (733 + 2304*x) (by positivity) s7
  have b0 := terminal (2) (by omega)
  have b1 := prepend (2) (by positivity) b0
  have b2 := prepend (2) (by positivity) b1
  have b3 := prepend (393 + 2475*x + 3888*x^2) (by positivity) b2
  have b4 := prepend (2) (by positivity) b3
  have b5 := prepend (6) (by positivity) b4
  have b6 := prepend (3) (by positivity) b5
  have b7 := prepend (3) (by positivity) b6
  have b8 := prepend (1) (by positivity) b7
  have b9 := prepend (13) (by positivity) b8
  have b10 := prepend (2) (by positivity) b9
  have b11 := prepend (1) (by positivity) b10
  have b12 := prepend (393 + 2475*x + 3888*x^2) (by positivity) b11
  have b13 := prepend (4) (by positivity) b12
  have b14 := prepend (1) (by positivity) b13
  have b15 := prepend (6) (by positivity) b14
  have b16 := prepend (1) (by positivity) b15
  have b17 := prepend (537778 + 3379200*x + 5308416*x^2) (by positivity) b16
  exact finish (n := (275+864*x)^3*26) (k := (737343 + 4633200*x + 7278336*x^2)) s8 b17 (by ring) (by ring) (by ring) (by ring) (by decide)

private theorem first371mod864 (x : ℕ) : Good ((371+864*x)^3*26) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (2) (by positivity) s0
  have s2 := prepend (14) (by positivity) s1
  have s3 := prepend (5 + 12*x) (by positivity) s2
  have s4 := prepend (11) (by positivity) s3
  have s5 := prepend (1) (by positivity) s4
  have s6 := prepend (400 + 936*x) (by positivity) s5
  have s7 := prepend (1) (by positivity) s6
  have s8 := prepend (741 + 1728*x) (by positivity) s7
  have b0 := terminal (52) (by omega)
  have b1 := prepend (2) (by positivity) b0
  have b2 := prepend (1) (by positivity) b1
  have b3 := prepend (2) (by positivity) b2
  have b4 := prepend (1) (by positivity) b3
  have b5 := prepend (716 + 3339*x + 3888*x^2) (by positivity) b4
  have b6 := prepend (6) (by positivity) b5
  have b7 := prepend (2) (by positivity) b6
  have b8 := prepend (10) (by positivity) b7
  have b9 := prepend (1) (by positivity) b8
  have b10 := prepend (1) (by positivity) b9
  have b11 := prepend (1) (by positivity) b10
  have b12 := prepend (1) (by positivity) b11
  have b13 := prepend (2) (by positivity) b12
  have b14 := prepend (318 + 1484*x + 1728*x^2) (by positivity) b13
  have b15 := prepend (4) (by positivity) b14
  have b16 := prepend (3) (by positivity) b15
  have b17 := prepend (550560 + 2564352*x + 2985984*x^2) (by positivity) b16
  exact finish (n := (371+864*x)^3*26) (k := (1789339 + 8334144*x + 9704448*x^2)) s8 b17 (by ring) (by ring) (by ring) (by ring) (by decide)

private theorem first467mod864 (x : ℕ) : Good ((467+864*x)^3*26) := by
  have s0 := terminal (9) (by omega)
  have s1 := prepend (25 + 48*x) (by positivity) s0
  have s2 := prepend (1) (by positivity) s1
  have s3 := prepend (4) (by positivity) s2
  have s4 := prepend (1) (by positivity) s3
  have s5 := prepend (4046 + 7488*x) (by positivity) s4
  have s6 := prepend (1) (by positivity) s5
  have s7 := prepend (1) (by positivity) s6
  have s8 := prepend (233 + 432*x) (by positivity) s7
  have b0 := terminal (2) (by omega)
  have b1 := prepend (3) (by positivity) b0
  have b2 := prepend (1) (by positivity) b1
  have b3 := prepend (18173 + 67248*x + 62208*x^2) (by positivity) b2
  have b4 := prepend (3) (by positivity) b3
  have b5 := prepend (3) (by positivity) b4
  have b6 := prepend (3) (by positivity) b5
  have b7 := prepend (1) (by positivity) b6
  have b8 := prepend (20) (by positivity) b7
  have b9 := prepend (1) (by positivity) b8
  have b10 := prepend (8076 + 29888*x + 27648*x^2) (by positivity) b9
  have b11 := prepend (2) (by positivity) b10
  have b12 := prepend (2) (by positivity) b11
  have b13 := prepend (2) (by positivity) b12
  have b14 := prepend (1) (by positivity) b13
  have b15 := prepend (1) (by positivity) b14
  have b16 := prepend (3) (by positivity) b15
  have b17 := prepend (54522 + 201744*x + 186624*x^2) (by positivity) b16
  exact finish (n := (467+864*x)^3*26) (k := (11340625 + 41962752*x + 38817792*x^2)) s8 b17 (by ring) (by ring) (by ring) (by ring) (by decide)

private theorem first563mod864 (x : ℕ) : Good ((563+864*x)^3*26) := by
  have s0 := terminal (9) (by omega)
  have s1 := prepend (515532469 + 2373463872*x + 3642402816*x^2 + 1863254016*x^3) (by positivity) s0
  have b0 := terminal (8) (by omega)
  have b1 := prepend (9) (by positivity) b0
  have b2 := prepend (1) (by positivity) b1
  have b3 := prepend (265773726707798731 + 2447195380556356352*x + 9388884586148720640*x^2 + 19211358868993474560*x^3 + 22111830456674549760*x^4 + 13573443349603418112*x^5 + 3471715528140128256*x^6) (by positivity) b2
  exact finish (n := (563+864*x)^3*26) (k := (9)) s1 b3 (by ring) (by ring) (by ring) (by ring) (by decide)

private theorem first659mod864 (x : ℕ) : Good ((659+864*x)^3*26) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (1) (by positivity) s0
  have s2 := prepend (2) (by positivity) s1
  have s3 := prepend (27 + 36*x) (by positivity) s2
  have s4 := prepend (11) (by positivity) s3
  have s5 := prepend (1) (by positivity) s4
  have s6 := prepend (712 + 936*x) (by positivity) s5
  have s7 := prepend (1) (by positivity) s6
  have s8 := prepend (3953 + 5184*x) (by positivity) s7
  have b0 := terminal (21) (by omega)
  have b1 := prepend (2) (by positivity) b0
  have b2 := prepend (1) (by positivity) b1
  have b3 := prepend (250 + 659*x + 432*x^2) (by positivity) b2
  have b4 := prepend (1) (by positivity) b3
  have b5 := prepend (1) (by positivity) b4
  have b6 := prepend (1) (by positivity) b5
  have b7 := prepend (5) (by positivity) b6
  have b8 := prepend (2) (by positivity) b7
  have b9 := prepend (1) (by positivity) b8
  have b10 := prepend (5) (by positivity) b9
  have b11 := prepend (10) (by positivity) b10
  have b12 := prepend (1) (by positivity) b11
  have b13 := prepend (4) (by positivity) b12
  have b14 := prepend (1005 + 2636*x + 1728*x^2) (by positivity) b13
  have b15 := prepend (12) (by positivity) b14
  have b16 := prepend (1) (by positivity) b15
  have b17 := prepend (15634104 + 40995072*x + 26873856*x^2) (by positivity) b16
  exact finish (n := (659+864*x)^3*26) (k := (1881885 + 4934592*x + 3234816*x^2)) s8 b17 (by ring) (by ring) (by ring) (by ring) (by decide)

private theorem first755mod864 (x : ℕ) : Good ((755+864*x)^3*26) := by
  have s0 := terminal (4) (by omega)
  have s1 := prepend (1) (by positivity) s0
  have s2 := prepend (1) (by positivity) s1
  have s3 := prepend (83 + 96*x) (by positivity) s2
  have s4 := prepend (3) (by positivity) s3
  have s5 := prepend (6543 + 7488*x) (by positivity) s4
  have s6 := prepend (755 + 864*x) (by positivity) s5
  have b0 := terminal (13) (by omega)
  have b1 := prepend (1) (by positivity) b0
  have b2 := prepend (1) (by positivity) b1
  have b3 := prepend (21111 + 48320*x + 27648*x^2) (by positivity) b2
  have b4 := prepend (1) (by positivity) b3
  have b5 := prepend (1) (by positivity) b4
  have b6 := prepend (15) (by positivity) b5
  have b7 := prepend (2) (by positivity) b6
  have b8 := prepend (4) (by positivity) b7
  have b9 := prepend (1) (by positivity) b8
  have b10 := prepend (84447 + 193280*x + 110592*x^2) (by positivity) b9
  have b11 := prepend (3) (by positivity) b10
  have b12 := prepend (4) (by positivity) b11
  have b13 := prepend (570025 + 1304640*x + 746496*x^2) (by positivity) b12
  exact finish (n := (755+864*x)^3*26) (k := (14820647 + 33920640*x + 19408896*x^2)) s6 b13 (by ring) (by ring) (by ring) (by ring) (by decide)

private theorem first851mod864 (x : ℕ) : Good ((851+864*x)^3*26) := by
  have s0 := terminal (7) (by omega)
  have s1 := prepend (1) (by positivity) s0
  have s2 := prepend (34 + 36*x) (by positivity) s1
  have s3 := prepend (1) (by positivity) s2
  have s4 := prepend (1) (by positivity) s3
  have s5 := prepend (2) (by positivity) s4
  have s6 := prepend (2) (by positivity) s5
  have s7 := prepend (2765 + 2808*x) (by positivity) s6
  have s8 := prepend (3) (by positivity) s7
  have s9 := prepend (567 + 576*x) (by positivity) s8
  have b0 := terminal (2) (by omega)
  have b1 := prepend (2) (by positivity) b0
  have b2 := prepend (1) (by positivity) b1
  have b3 := prepend (2) (by positivity) b2
  have b4 := prepend (3) (by positivity) b3
  have b5 := prepend (418 + 851*x + 432*x^2) (by positivity) b4
  have b6 := prepend (1) (by positivity) b5
  have b7 := prepend (4) (by positivity) b6
  have b8 := prepend (42) (by positivity) b7
  have b9 := prepend (10) (by positivity) b8
  have b10 := prepend (2) (by positivity) b9
  have b11 := prepend (1) (by positivity) b10
  have b12 := prepend (1) (by positivity) b11
  have b13 := prepend (4) (by positivity) b12
  have b14 := prepend (1676 + 3404*x + 1728*x^2) (by positivity) b13
  have b15 := prepend (5) (by positivity) b14
  have b16 := prepend (1) (by positivity) b15
  have b17 := prepend (3) (by positivity) b16
  have b18 := prepend (15) (by positivity) b17
  have b19 := prepend (321867 + 653568*x + 331776*x^2) (by positivity) b18
  exact finish (n := (851+864*x)^3*26) (k := (28243841 + 57350592*x + 29113344*x^2)) s9 b19 (by ring) (by ring) (by ring) (by ring) (by decide)

private theorem cube83 (q n : ℕ) (hq : q % 96 = 83)
    (hn : n % 32 = 30) (hd : q^3 ∣ n) : Good n := by
  obtain ⟨u,rfl⟩ := hd
  have hq32 : q % 32 = 19 := by omega
  have hpow : q^3 % 32 = 11 := by
    rw [Nat.pow_mod, hq32] <;> decide
  rw [Nat.mul_mod, hpow] at hn
  have hu : u % 32 = 26 := by omega
  obtain ⟨y,hy⟩ : ∃ y, u = 26+32*y := ⟨u/32,by omega⟩
  cases y with
  | zero =>
    simp at hy
    subst u
    by_cases h : q % 864 = 83
    · obtain ⟨x,rfl⟩ : ∃ x, q = 83+864*x := ⟨q/864, by omega⟩
      exact first83mod864 x
    by_cases h : q % 864 = 179
    · obtain ⟨x,rfl⟩ : ∃ x, q = 179+864*x := ⟨q/864, by omega⟩
      exact first179mod864 x
    by_cases h : q % 864 = 275
    · obtain ⟨x,rfl⟩ : ∃ x, q = 275+864*x := ⟨q/864, by omega⟩
      exact first275mod864 x
    by_cases h : q % 864 = 371
    · obtain ⟨x,rfl⟩ : ∃ x, q = 371+864*x := ⟨q/864, by omega⟩
      exact first371mod864 x
    by_cases h : q % 864 = 467
    · obtain ⟨x,rfl⟩ : ∃ x, q = 467+864*x := ⟨q/864, by omega⟩
      exact first467mod864 x
    by_cases h : q % 864 = 563
    · obtain ⟨x,rfl⟩ : ∃ x, q = 563+864*x := ⟨q/864, by omega⟩
      exact first563mod864 x
    by_cases h : q % 864 = 659
    · obtain ⟨x,rfl⟩ : ∃ x, q = 659+864*x := ⟨q/864, by omega⟩
      exact first659mod864 x
    by_cases h : q % 864 = 755
    · obtain ⟨x,rfl⟩ : ∃ x, q = 755+864*x := ⟨q/864, by omega⟩
      exact first755mod864 x
    by_cases h : q % 864 = 851
    · obtain ⟨x,rfl⟩ : ∃ x, q = 851+864*x := ⟨q/864, by omega⟩
      exact first851mod864 x
    omega
  | succ y =>
    obtain ⟨x,rfl⟩ : ∃ x, q = 83+96*x := ⟨q/96,by omega⟩
    rw [hy]
    convert tail83 x y using 1 <;> ring

private theorem tail85 (x y : ℕ) : Good ((85+96*x)^3*(54+32*y)) := by
  have s0 := terminal (7) (by omega)
  have s1 := prepend (1) (by positivity) s0
  have s2 := prepend (9 + 12*x) (by positivity) s1
  have s3 := prepend (1) (by positivity) s2
  have s4 := prepend (2) (by positivity) s3
  have s5 := prepend (1) (by positivity) s4
  have s6 := prepend (573 + 340*y + 648*x + 384*x*y) (by positivity) s5
  have s7 := prepend (170 + 192*x) (by positivity) s6
  have b0 := terminal (2) (by omega)
  have b1 := prepend (2) (by positivity) b0
  have b2 := prepend (1) (by positivity) b1
  have b3 := prepend (2) (by positivity) b2
  have b4 := prepend (3) (by positivity) b3
  have b5 := prepend (37 + 85*x + 48*x^2) (by positivity) b4
  have b6 := prepend (3) (by positivity) b5
  have b7 := prepend (431 + 256*y) (by positivity) b6
  have b8 := prepend (1) (by positivity) b7
  have b9 := prepend (2) (by positivity) b8
  have b10 := prepend (150 + 340*x + 192*x^2) (by positivity) b9
  have b11 := prepend (5) (by positivity) b10
  have b12 := prepend (2) (by positivity) b11
  have b13 := prepend (1) (by positivity) b12
  have b14 := prepend (1 + y) (by positivity) b13
  have b15 := prepend (28900 + 65280*x + 36864*x^2) (by positivity) b14
  exact finish (n := (85+96*x)^3*(54+32*y)) (k := (195073 + 115600*y + 440640*x + 261120*x*y + 248832*x^2 + 147456*x^2*y)) s7 b15 (by ring) (by ring) (by ring) (by ring) (by decide)

private theorem first85mod96 (x : ℕ) : Good ((85+96*x)^3*22) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend (1) (by positivity) s0
  have s2 := prepend (2) (by positivity) s1
  have s3 := prepend (10 + 12*x) (by positivity) s2
  have s4 := prepend (3) (by positivity) s3
  have s5 := prepend (1) (by positivity) s4
  have s6 := prepend (232 + 264*x) (by positivity) s5
  have s7 := prepend (1) (by positivity) s6
  have s8 := prepend (169 + 192*x) (by positivity) s7
  have b0 := terminal (21) (by omega)
  have b1 := prepend (2) (by positivity) b0
  have b2 := prepend (1) (by positivity) b1
  have b3 := prepend (36 + 85*x + 48*x^2) (by positivity) b2
  have b4 := prepend (1) (by positivity) b3
  have b5 := prepend (23) (by positivity) b4
  have b6 := prepend (2) (by positivity) b5
  have b7 := prepend (1) (by positivity) b6
  have b8 := prepend (2) (by positivity) b7
  have b9 := prepend (2) (by positivity) b8
  have b10 := prepend (2) (by positivity) b9
  have b11 := prepend (1) (by positivity) b10
  have b12 := prepend (149 + 340*x + 192*x^2) (by positivity) b11
  have b13 := prepend (1) (by positivity) b12
  have b14 := prepend (4) (by positivity) b13
  have b15 := prepend (1) (by positivity) b14
  have b16 := prepend (1) (by positivity) b15
  have b17 := prepend (28898 + 65280*x + 36864*x^2) (by positivity) b16
  exact finish (n := (85+96*x)^3*22) (k := (79477 + 179520*x + 101376*x^2)) s8 b17 (by ring) (by ring) (by ring) (by ring) (by decide)

private theorem cube85 (q n : ℕ) (hq : q % 96 = 85)
    (hn : n % 32 = 30) (hd : q^3 ∣ n) : Good n := by
  obtain ⟨u,rfl⟩ := hd
  have hq32 : q % 32 = 21 := by omega
  have hpow : q^3 % 32 = 13 := by
    rw [Nat.pow_mod, hq32] <;> decide
  rw [Nat.mul_mod, hpow] at hn
  have hu : u % 32 = 22 := by omega
  obtain ⟨y,hy⟩ : ∃ y, u = 22+32*y := ⟨u/32,by omega⟩
  cases y with
  | zero =>
    simp at hy
    subst u
    by_cases h : q % 96 = 85
    · obtain ⟨x,rfl⟩ : ∃ x, q = 85+96*x := ⟨q/96, by omega⟩
      exact first85mod96 x
    omega
  | succ y =>
    obtain ⟨x,rfl⟩ : ∃ x, q = 85+96*x := ⟨q/96,by omega⟩
    rw [hy]
    convert tail85 x y using 1 <;> ring

private theorem tail93 (x y : ℕ) : Good ((93+96*x)^3*(38+32*y)) := by
  have s0 := terminal (7) (by omega)
  have s1 := prepend (1) (by positivity) s0
  have s2 := prepend (10 + 12*x) (by positivity) s1
  have s3 := prepend (1) (by positivity) s2
  have s4 := prepend (2) (by positivity) s3
  have s5 := prepend (1) (by positivity) s4
  have s6 := prepend (441 + 372*y + 456*x + 384*x*y) (by positivity) s5
  have s7 := prepend (186 + 192*x) (by positivity) s6
  have b0 := terminal (5) (by omega)
  have b1 := prepend (1) (by positivity) b0
  have b2 := prepend (4) (by positivity) b1
  have b3 := prepend (1) (by positivity) b2
  have b4 := prepend (1) (by positivity) b3
  have b5 := prepend (44 + 93*x + 48*x^2) (by positivity) b4
  have b6 := prepend (2) (by positivity) b5
  have b7 := prepend (683 + 576*y) (by positivity) b6
  have b8 := prepend (1) (by positivity) b7
  have b9 := prepend (1) (by positivity) b8
  have b10 := prepend (179 + 372*x + 192*x^2) (by positivity) b9
  have b11 := prepend (1) (by positivity) b10
  have b12 := prepend (2) (by positivity) b11
  have b13 := prepend (5) (by positivity) b12
  have b14 := prepend (1 + y) (by positivity) b13
  have b15 := prepend (34596 + 71424*x + 36864*x^2) (by positivity) b14
  exact finish (n := (93+96*x)^3*(38+32*y)) (k := (164329 + 138384*y + 339264*x + 285696*x*y + 175104*x^2 + 147456*x^2*y)) s7 b15 (by ring) (by ring) (by ring) (by ring) (by decide)

private theorem first93mod288 (x : ℕ) : Good ((93+288*x)^3*6) := by
  have s0 := terminal (278 + 864*x) (by omega)
  have s1 := prepend (1) (by positivity) s0
  have s2 := prepend (61 + 192*x) (by positivity) s1
  have s3 := prepend (279 + 864*x) (by positivity) s2
  have b0 := terminal (9) (by omega)
  have b1 := prepend (320 + 1984*x + 3072*x^2) (by positivity) b0
  have b2 := prepend (4) (by positivity) b1
  have b3 := prepend (1) (by positivity) b2
  have b4 := prepend (3) (by positivity) b3
  have b5 := prepend (4) (by positivity) b4
  have b6 := prepend (1281 + 7936*x + 12288*x^2) (by positivity) b5
  have b7 := prepend (77850 + 482112*x + 746496*x^2) (by positivity) b6
  exact finish (n := (93+288*x)^3*6) (k := (17297 + 107136*x + 165888*x^2)) s3 b7 (by ring) (by ring) (by ring) (by ring) (by decide)

private theorem first189mod288 (x : ℕ) : Good ((189+288*x)^3*6) := by
  have s0 := terminal (566 + 864*x) (by omega)
  have s1 := prepend (1) (by positivity) s0
  have s2 := prepend (125 + 192*x) (by positivity) s1
  have s3 := prepend (567 + 864*x) (by positivity) s2
  have b0 := terminal (9) (by omega)
  have b1 := prepend (1322 + 4032*x + 3072*x^2) (by positivity) b0
  have b2 := prepend (1) (by positivity) b1
  have b3 := prepend (7) (by positivity) b2
  have b4 := prepend (9) (by positivity) b3
  have b5 := prepend (1) (by positivity) b4
  have b6 := prepend (5291 + 16128*x + 12288*x^2) (by positivity) b5
  have b7 := prepend (321498 + 979776*x + 746496*x^2) (by positivity) b6
  exact finish (n := (189+288*x)^3*6) (k := (71441 + 217728*x + 165888*x^2)) s3 b7 (by ring) (by ring) (by ring) (by ring) (by decide)

private theorem first285mod288 (x : ℕ) : Good ((285+288*x)^3*6) := by
  have s0 := terminal (854 + 864*x) (by omega)
  have s1 := prepend (1) (by positivity) s0
  have s2 := prepend (189 + 192*x) (by positivity) s1
  have s3 := prepend (855 + 864*x) (by positivity) s2
  have b0 := terminal (9) (by omega)
  have b1 := prepend (3008 + 6080*x + 3072*x^2) (by positivity) b0
  have b2 := prepend (4) (by positivity) b1
  have b3 := prepend (1) (by positivity) b2
  have b4 := prepend (3) (by positivity) b3
  have b5 := prepend (4) (by positivity) b4
  have b6 := prepend (12033 + 24320*x + 12288*x^2) (by positivity) b5
  have b7 := prepend (731034 + 1477440*x + 746496*x^2) (by positivity) b6
  exact finish (n := (285+288*x)^3*6) (k := (162449 + 328320*x + 165888*x^2)) s3 b7 (by ring) (by ring) (by ring) (by ring) (by decide)

private theorem cube93 (q n : ℕ) (hq : q % 96 = 93)
    (hn : n % 32 = 30) (hd : q^3 ∣ n) : Good n := by
  obtain ⟨u,rfl⟩ := hd
  have hq32 : q % 32 = 29 := by omega
  have hpow : q^3 % 32 = 5 := by
    rw [Nat.pow_mod, hq32] <;> decide
  rw [Nat.mul_mod, hpow] at hn
  have hu : u % 32 = 6 := by omega
  obtain ⟨y,hy⟩ : ∃ y, u = 6+32*y := ⟨u/32,by omega⟩
  cases y with
  | zero =>
    simp at hy
    subst u
    by_cases h : q % 288 = 93
    · obtain ⟨x,rfl⟩ : ∃ x, q = 93+288*x := ⟨q/288, by omega⟩
      exact first93mod288 x
    by_cases h : q % 288 = 189
    · obtain ⟨x,rfl⟩ : ∃ x, q = 189+288*x := ⟨q/288, by omega⟩
      exact first189mod288 x
    by_cases h : q % 288 = 285
    · obtain ⟨x,rfl⟩ : ∃ x, q = 285+288*x := ⟨q/288, by omega⟩
      exact first285mod288 x
    omega
  | succ y =>
    obtain ⟨x,rfl⟩ : ∃ x, q = 93+96*x := ⟨q/96,by omega⟩
    rw [hy]
    convert tail93 x y using 1 <;> ring

theorem cube_divisor (q n : ℕ) (hq : q % 96 = 53 ∨ q % 96 = 75 ∨ q % 96 = 81 ∨ q % 96 = 83 ∨ q % 96 = 85 ∨ q % 96 = 93)
    (hn : n % 32 = 30) (hd : q^3 ∣ n) : Good n := by
  rcases hq with h53 | h75 | h81 | h83 | h85 | h93
  · exact cube53 q n h53 hn hd
  · exact cube75 q n h75 hn hd
  · exact cube81 q n h81 hn hd
  · exact cube83 q n h83 hn hd
  · exact cube85 q n h85 hn hd
  · exact cube93 q n h93 hn hd

end A336344CubeDivisors

#print axioms A336344CubeDivisors.cube_divisor
