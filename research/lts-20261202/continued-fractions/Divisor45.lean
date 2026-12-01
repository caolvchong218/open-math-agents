import OMAStatements.S_oeis_a336344

/-!
# A divisibility criterion for continued-fraction length doubling

The Euclidean induction follows the terminal/prepend argument of the registered
first reduction of OEIS A336344. Each family below supplies actual quotients of
the two continued fractions and handles its finite initial segment separately.
-/
namespace A336344Divisor45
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

lemma tail0 (t : ℕ) : Good (4320*t+990) := by
  have a0 := terminal (3) (by omega)
  have a1 := step (480*t+109) (3) (1) (1440*t+328) 1 (by positivity) (by ring) a0
  have a2 := step (1) (1440*t+328) (3) (1440*t+331) 2 (by positivity) (by ring) a1
  have a3 := step (1) (1440*t+331) (1440*t+328) (2880*t+659) 3 (by positivity) (by ring) a2
  have a4 := step (1) (2880*t+659) (1440*t+331) (4320*t+990) 4 (by positivity) (by ring) a3
  have b0 := terminal (3) (by omega)
  have b1 := step (360*t+82) (3) (1) (1080*t+247) 1 (by positivity) (by ring) b0
  have b2 := step (9) (1080*t+247) (3) (9720*t+2226) 2 (by positivity) (by ring) b1
  have b3 := step (1) (9720*t+2226) (1080*t+247) (10800*t+2473) 3 (by positivity) (by ring) b2
  have b4 := step (1) (10800*t+2473) (9720*t+2226) (20520*t+4699) 4 (by positivity) (by ring) b3
  have b5 := step (2) (20520*t+4699) (10800*t+2473) (51840*t+11871) 5 (by positivity) (by ring) b4
  have b6 := step (40*t+8) (51840*t+11871) (20520*t+4699) (2073600*t^2+910080*t+99667) 6 (by positivity) (by ring) b5
  have b7 := step (1) (2073600*t^2+910080*t+99667) (51840*t+11871) (2073600*t^2+961920*t+111538) 7 (by positivity) (by ring) b6
  have b8 := step (3) (2073600*t^2+961920*t+111538) (2073600*t^2+910080*t+99667) ((2880*t+659)^2) 8 (by positivity) (by ring) b7
  have b9 := step (2) ((2880*t+659)^2) (2073600*t^2+961920*t+111538) ((4320*t+990)^2) 9 (by positivity) (by ring) b8
  exact ⟨(2880*t+659), by omega, by omega, a4.2.2.1, by rw [a4.2.2.2, b9.2.2.2]⟩


lemma tail1 (t : ℕ) : Good (4320*t+6750) := by
  have a0 := terminal (11) (by omega)
  have a1 := step (1) (11) (1) (12) 1 (by positivity) (by ring) a0
  have a2 := step (60*t+92) (12) (11) (720*t+1115) 2 (by positivity) (by ring) a1
  have a3 := step (1) (720*t+1115) (12) (720*t+1127) 3 (by positivity) (by ring) a2
  have a4 := step (4) (720*t+1127) (720*t+1115) (3600*t+5623) 4 (by positivity) (by ring) a3
  have a5 := step (1) (3600*t+5623) (720*t+1127) (4320*t+6750) 5 (by positivity) (by ring) a4
  have b0 := terminal (24) (by omega)
  have b1 := step (36*t+56) (24) (1) (864*t+1345) 1 (by positivity) (by ring) b0
  have b2 := step (5) (864*t+1345) (24) (4320*t+6749) 2 (by positivity) (by ring) b1
  have b3 := step (23) (4320*t+6749) (864*t+1345) (100224*t+156572) 3 (by positivity) (by ring) b2
  have b4 := step (1) (100224*t+156572) (4320*t+6749) (104544*t+163321) 4 (by positivity) (by ring) b3
  have b5 := step (4) (104544*t+163321) (100224*t+156572) (518400*t+809856) 5 (by positivity) (by ring) b4
  have b6 := step (t+1) (518400*t+809856) (104544*t+163321) (518400*t^2+1432800*t+973177) 6 (by positivity) (by ring) b5
  have b7 := step (2) (518400*t^2+1432800*t+973177) (518400*t+809856) (1036800*t^2+3384000*t+2756210) 7 (by positivity) (by ring) b6
  have b8 := step (1) (1036800*t^2+3384000*t+2756210) (518400*t^2+1432800*t+973177) (1555200*t^2+4816800*t+3729387) 8 (by positivity) (by ring) b7
  have b9 := step (3) (1555200*t^2+4816800*t+3729387) (1036800*t^2+3384000*t+2756210) (5702400*t^2+17834400*t+13944371) 9 (by positivity) (by ring) b8
  have b10 := step (2) (5702400*t^2+17834400*t+13944371) (1555200*t^2+4816800*t+3729387) ((3600*t+5623)^2) 10 (by positivity) (by ring) b9
  have b11 := step (1) ((3600*t+5623)^2) (5702400*t^2+17834400*t+13944371) ((4320*t+6750)^2) 11 (by positivity) (by ring) b10
  exact ⟨(3600*t+5623), by omega, by omega, a5.2.2.1, by rw [a5.2.2.2, b11.2.2.2]⟩


lemma tail2 (t : ℕ) : Good (4320*t+3870) := by
  have a0 := terminal (2) (by omega)
  have a1 := step (1) (2) (1) (3) 1 (by positivity) (by ring) a0
  have a2 := step (480*t+429) (3) (2) (1440*t+1289) 2 (by positivity) (by ring) a1
  have a3 := step (3) (1440*t+1289) (3) (4320*t+3870) 3 (by positivity) (by ring) a2
  have b0 := terminal (3) (by omega)
  have b1 := step (720*t+644) (3) (1) (2160*t+1933) 1 (by positivity) (by ring) b0
  have b2 := step (2) (2160*t+1933) (3) (4320*t+3869) 2 (by positivity) (by ring) b1
  have b3 := step (2) (4320*t+3869) (2160*t+1933) (10800*t+9671) 3 (by positivity) (by ring) b2
  have b4 := step (1) (10800*t+9671) (4320*t+3869) (15120*t+13540) 4 (by positivity) (by ring) b3
  have b5 := step (1) (15120*t+13540) (10800*t+9671) (25920*t+23211) 5 (by positivity) (by ring) b4
  have b6 := step (80*t+71) (25920*t+23211) (15120*t+13540) ((1440*t+1289)^2) 6 (by positivity) (by ring) b5
  have b7 := step (9) ((1440*t+1289)^2) (25920*t+23211) ((4320*t+3870)^2) 7 (by positivity) (by ring) b6
  exact ⟨(1440*t+1289), by omega, by omega, a3.2.2.1, by rw [a3.2.2.2, b7.2.2.2]⟩


theorem divisor45 (n : ℕ) (hr : n % 32 = 30) (hd : 45 ∣ n) : Good n := by
  by_cases h0 : n % 4320 = 990
  · have hn : n = 4320*(n/4320)+990 := by omega
    exact hn ▸ tail0 (n/4320)
  by_cases h1 : n % 4320 = 2430
  · by_cases h : n = 2430
    · subst n
      exact ⟨11,by decide +kernel⟩
    · have hn : n = 4320*(n/4320-1)+6750 := by omega
      exact hn ▸ tail1 (n/4320-1)
  have hn : n = 4320*(n/4320)+3870 := by omega
  exact hn ▸ tail2 (n/4320)

end A336344Divisor45

#print axioms A336344Divisor45.divisor45
