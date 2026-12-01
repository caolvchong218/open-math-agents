import OMAStatements.S_oeis_a336344

/-!
# A divisibility criterion for continued-fraction length doubling

The Euclidean induction follows the terminal/prepend argument of the registered
first reduction of OEIS A336344. Each family below supplies actual quotients of
the two continued fractions and handles its finite initial segment separately.
-/
namespace A336344Divisibility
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

lemma tail0 (t : ℕ) : Good (29160*t+65610) := by
  have a0 := terminal (2) (by omega)
  have a1 := step (3) (2) (1) (7) 1 (by positivity) (by ring) a0
  have a2 := step (1) (7) (2) (9) 2 (by positivity) (by ring) a1
  have a3 := step (360*t+809) (9) (7) (3240*t+7288) 3 (by positivity) (by ring) a2
  have a4 := step (4) (3240*t+7288) (9) (12960*t+29161) 4 (by positivity) (by ring) a3
  have a5 := step (1) (12960*t+29161) (3240*t+7288) (16200*t+36449) 5 (by positivity) (by ring) a4
  have a6 := step (1) (16200*t+36449) (12960*t+29161) (29160*t+65610) 6 (by positivity) (by ring) a5
  have b0 := terminal (13) (by omega)
  have b1 := step (1) (13) (1) (14) 1 (by positivity) (by ring) b0
  have b2 := step (1) (14) (13) (27) 2 (by positivity) (by ring) b1
  have b3 := step (36*t+80) (27) (14) (972*t+2174) 3 (by positivity) (by ring) b2
  have b4 := step (2) (972*t+2174) (27) (1944*t+4375) 4 (by positivity) (by ring) b3
  have b5 := step (12) (1944*t+4375) (972*t+2174) (24300*t+54674) 5 (by positivity) (by ring) b4
  have b6 := step (4) (24300*t+54674) (1944*t+4375) (99144*t+223071) 6 (by positivity) (by ring) b5
  have b7 := step (4) (99144*t+223071) (24300*t+54674) (420876*t+946958) 7 (by positivity) (by ring) b6
  have b8 := step (5) (420876*t+946958) (99144*t+223071) (2203524*t+4957861) 8 (by positivity) (by ring) b7
  have b9 := step (1) (2203524*t+4957861) (420876*t+946958) (2624400*t+5904819) 9 (by positivity) (by ring) b8
  have b10 := step (4*t+8) (2624400*t+5904819) (2203524*t+4957861) (10497600*t^2+46818000*t+52196413) 10 (by positivity) (by ring) b9
  have b11 := step (6) (10497600*t^2+46818000*t+52196413) (2624400*t+5904819) (62985600*t^2+283532400*t+319083297) 11 (by positivity) (by ring) b10
  have b12 := step (4) (62985600*t^2+283532400*t+319083297) (10497600*t^2+46818000*t+52196413) ((16200*t+36449)^2) 12 (by positivity) (by ring) b11
  have b13 := step (3) ((16200*t+36449)^2) (62985600*t^2+283532400*t+319083297) ((29160*t+65610)^2) 13 (by positivity) (by ring) b12
  exact ⟨(16200*t+36449), by omega, by omega, a6.2.2.1, by rw [a6.2.2.2, b13.2.2.2]⟩

lemma family0 (t : ℕ) (hn : 71 ≤ 29160*t+7290) : Good (29160*t+7290) := by
  by_cases h : t < 2
  · interval_cases t
    · exact ⟨31, by decide +kernel⟩
    · exact ⟨17, by decide +kernel⟩
  · convert tail0 (t-2) using 1 <;> omega

lemma tail1 (t : ℕ) : Good (29160*t+75330) := by
  have a0 := terminal (4) (by omega)
  have a1 := step (2) (4) (1) (9) 1 (by positivity) (by ring) a0
  have a2 := step (360*t+929) (9) (4) (3240*t+8365) 2 (by positivity) (by ring) a1
  have a3 := step (1) (3240*t+8365) (9) (3240*t+8374) 3 (by positivity) (by ring) a2
  have a4 := step (1) (3240*t+8374) (3240*t+8365) (6480*t+16739) 4 (by positivity) (by ring) a3
  have a5 := step (4) (6480*t+16739) (3240*t+8374) (29160*t+75330) 5 (by positivity) (by ring) a4
  have b0 := terminal (5) (by omega)
  have b1 := step (2) (5) (1) (11) 1 (by positivity) (by ring) b0
  have b2 := step (2) (11) (5) (27) 2 (by positivity) (by ring) b1
  have b3 := step (90*t+232) (27) (11) (2430*t+6275) 3 (by positivity) (by ring) b2
  have b4 := step (11) (2430*t+6275) (27) (26730*t+69052) 4 (by positivity) (by ring) b3
  have b5 := step (1) (26730*t+69052) (2430*t+6275) (29160*t+75327) 5 (by positivity) (by ring) b4
  have b6 := step (2) (29160*t+75327) (26730*t+69052) (85050*t+219706) 6 (by positivity) (by ring) b5
  have b7 := step (12) (85050*t+219706) (29160*t+75327) (1049760*t+2711799) 7 (by positivity) (by ring) b6
  have b8 := step (10*t+25) (1049760*t+2711799) (85050*t+219706) (10497600*t^2+53447040*t+68014681) 8 (by positivity) (by ring) b7
  have b9 := step (1) (10497600*t^2+53447040*t+68014681) (1049760*t+2711799) (10497600*t^2+54496800*t+70726480) 9 (by positivity) (by ring) b8
  have b10 := step (3) (10497600*t^2+54496800*t+70726480) (10497600*t^2+53447040*t+68014681) ((6480*t+16739)^2) 10 (by positivity) (by ring) b9
  have b11 := step (20) ((6480*t+16739)^2) (10497600*t^2+54496800*t+70726480) ((29160*t+75330)^2) 11 (by positivity) (by ring) b10
  exact ⟨(6480*t+16739), by omega, by omega, a5.2.2.1, by rw [a5.2.2.2, b11.2.2.2]⟩

lemma family1 (t : ℕ) (hn : 71 ≤ 29160*t+17010) : Good (29160*t+17010) := by
  by_cases h : t < 2
  · interval_cases t
    · exact ⟨13, by decide +kernel⟩
    · exact ⟨29, by decide +kernel⟩
  · convert tail1 (t-2) using 1 <;> omega

lemma tail2 (t : ℕ) : Good (116640*t+260010) := by
  have a0 := terminal (5) (by omega)
  have a1 := step (6) (5) (1) (31) 1 (by positivity) (by ring) a0
  have a2 := step (1) (31) (5) (36) 2 (by positivity) (by ring) a1
  have a3 := step (180*t+400) (36) (31) (6480*t+14431) 3 (by positivity) (by ring) a2
  have a4 := step (2) (6480*t+14431) (36) (12960*t+28898) 4 (by positivity) (by ring) a3
  have a5 := step (1) (12960*t+28898) (6480*t+14431) (19440*t+43329) 5 (by positivity) (by ring) a4
  have a6 := step (1) (19440*t+43329) (12960*t+28898) (32400*t+72227) 6 (by positivity) (by ring) a5
  have a7 := step (3) (32400*t+72227) (19440*t+43329) (116640*t+260010) 7 (by positivity) (by ring) a6
  have b0 := terminal (2) (by omega)
  have b1 := step (26) (2) (1) (53) 1 (by positivity) (by ring) b0
  have b2 := step (1) (53) (2) (55) 2 (by positivity) (by ring) b1
  have b3 := step (1) (55) (53) (108) 3 (by positivity) (by ring) b2
  have b4 := step (144*t+320) (108) (55) (15552*t+34615) 4 (by positivity) (by ring) b3
  have b5 := step (2) (15552*t+34615) (108) (31104*t+69338) 5 (by positivity) (by ring) b4
  have b6 := step (51) (31104*t+69338) (15552*t+34615) (1601856*t+3570853) 6 (by positivity) (by ring) b5
  have b7 := step (2) (1601856*t+3570853) (31104*t+69338) (3234816*t+7211044) 7 (by positivity) (by ring) b6
  have b8 := step (2) (3234816*t+7211044) (1601856*t+3570853) (8071488*t+17992941) 8 (by positivity) (by ring) b7
  have b9 := step (1) (8071488*t+17992941) (3234816*t+7211044) (11306304*t+25203985) 9 (by positivity) (by ring) b8
  have b10 := step (3) (11306304*t+25203985) (8071488*t+17992941) (41990400*t+93604896) 10 (by positivity) (by ring) b9
  have b11 := step (t+1) (41990400*t+93604896) (11306304*t+25203985) (41990400*t^2+146901600*t+118808881) 11 (by positivity) (by ring) b10
  have b12 := step (1) (41990400*t^2+146901600*t+118808881) (41990400*t+93604896) (41990400*t^2+188892000*t+212413777) 12 (by positivity) (by ring) b11
  have b13 := step (23) (41990400*t^2+188892000*t+212413777) (41990400*t^2+146901600*t+118808881) (1007769600*t^2+4491417600*t+5004325752) 13 (by positivity) (by ring) b12
  have b14 := step (1) (1007769600*t^2+4491417600*t+5004325752) (41990400*t^2+188892000*t+212413777) ((32400*t+72227)^2) 14 (by positivity) (by ring) b13
  have b15 := step (12) ((32400*t+72227)^2) (1007769600*t^2+4491417600*t+5004325752) ((116640*t+260010)^2) 15 (by positivity) (by ring) b14
  exact ⟨(32400*t+72227), by omega, by omega, a7.2.2.1, by rw [a7.2.2.2, b15.2.2.2]⟩

lemma family2 (t : ℕ) (hn : 71 ≤ 116640*t+26730) : Good (116640*t+26730) := by
  by_cases h : t < 2
  · interval_cases t
    · exact ⟨19, by decide +kernel⟩
    · exact ⟨91, by decide +kernel⟩
  · convert tail2 (t-2) using 1 <;> omega

lemma tail3 (t : ℕ) : Good (116640*t+289170) := by
  have a0 := terminal (2) (by omega)
  have a1 := step (2) (2) (1) (5) 1 (by positivity) (by ring) a0
  have a2 := step (2) (5) (2) (12) 2 (by positivity) (by ring) a1
  have a3 := step (1620*t+4015) (12) (5) (19440*t+48185) 3 (by positivity) (by ring) a2
  have a4 := step (1) (19440*t+48185) (12) (19440*t+48197) 4 (by positivity) (by ring) a3
  have a5 := step (5) (19440*t+48197) (19440*t+48185) (116640*t+289170) 5 (by positivity) (by ring) a4
  have b0 := terminal (3) (by omega)
  have b1 := step (2) (3) (1) (7) 1 (by positivity) (by ring) b0
  have b2 := step (2) (7) (3) (17) 2 (by positivity) (by ring) b1
  have b3 := step (1) (17) (7) (24) 3 (by positivity) (by ring) b2
  have b4 := step (4860*t+12048) (24) (17) (116640*t+289169) 4 (by positivity) (by ring) b3
  have b5 := step (3) (116640*t+289169) (24) (349920*t+867531) 5 (by positivity) (by ring) b4
  have b6 := step (2) (349920*t+867531) (116640*t+289169) (816480*t+2024231) 6 (by positivity) (by ring) b5
  have b7 := step (2) (816480*t+2024231) (349920*t+867531) (1982880*t+4915993) 7 (by positivity) (by ring) b6
  have b8 := step (1) (1982880*t+4915993) (816480*t+2024231) (2799360*t+6940224) 8 (by positivity) (by ring) b7
  have b9 := step (135*t+333) (2799360*t+6940224) (1982880*t+4915993) (377913600*t^2+1871100000*t+2316010585) 9 (by positivity) (by ring) b8
  have b10 := step (1) (377913600*t^2+1871100000*t+2316010585) (2799360*t+6940224) ((19440*t+48197)^2) 10 (by positivity) (by ring) b9
  have b11 := step (35) ((19440*t+48197)^2) (377913600*t^2+1871100000*t+2316010585) ((116640*t+289170)^2) 11 (by positivity) (by ring) b10
  exact ⟨(19440*t+48197), by omega, by omega, a5.2.2.1, by rw [a5.2.2.2, b11.2.2.2]⟩

lemma family3 (t : ℕ) (hn : 71 ≤ 116640*t+55890) : Good (116640*t+55890) := by
  by_cases h : t < 2
  · interval_cases t
    · exact ⟨13, by decide +kernel⟩
    · exact ⟨19, by decide +kernel⟩
  · convert tail3 (t-2) using 1 <;> omega

lemma tail4 (t : ℕ) : Good (116640*t+318330) := by
  have a0 := terminal (2) (by omega)
  have a1 := step (1) (2) (1) (3) 1 (by positivity) (by ring) a0
  have a2 := step (3) (3) (2) (11) 2 (by positivity) (by ring) a1
  have a3 := step (3) (11) (3) (36) 3 (by positivity) (by ring) a2
  have a4 := step (180*t+490) (36) (11) (6480*t+17651) 4 (by positivity) (by ring) a3
  have a5 := step (1) (6480*t+17651) (36) (6480*t+17687) 5 (by positivity) (by ring) a4
  have a6 := step (17) (6480*t+17687) (6480*t+17651) (116640*t+318330) 6 (by positivity) (by ring) a5
  have b0 := terminal (2) (by omega)
  have b1 := step (6) (2) (1) (13) 1 (by positivity) (by ring) b0
  have b2 := step (3) (13) (2) (41) 2 (by positivity) (by ring) b1
  have b3 := step (1) (41) (13) (54) 3 (by positivity) (by ring) b2
  have b4 := step (2880*t+7859) (54) (41) (155520*t+424427) 4 (by positivity) (by ring) b3
  have b5 := step (1) (155520*t+424427) (54) (155520*t+424481) 5 (by positivity) (by ring) b4
  have b6 := step (2) (155520*t+424481) (155520*t+424427) (466560*t+1273389) 6 (by positivity) (by ring) b5
  have b7 := step (5) (466560*t+1273389) (155520*t+424481) (2488320*t+6791426) 7 (by positivity) (by ring) b6
  have b8 := step (1) (2488320*t+6791426) (466560*t+1273389) (2954880*t+8064815) 8 (by positivity) (by ring) b7
  have b9 := step (1) (2954880*t+8064815) (2488320*t+6791426) (5443200*t+14856241) 9 (by positivity) (by ring) b8
  have b10 := step (1) (5443200*t+14856241) (2954880*t+8064815) (8398080*t+22921056) 10 (by positivity) (by ring) b9
  have b11 := step (5*t+12) (8398080*t+22921056) (5443200*t+14856241) (41990400*t^2+220825440*t+289908913) 11 (by positivity) (by ring) b10
  have b12 := step (1) (41990400*t^2+220825440*t+289908913) (8398080*t+22921056) ((6480*t+17687)^2) 12 (by positivity) (by ring) b11
  have b13 := step (323) ((6480*t+17687)^2) (41990400*t^2+220825440*t+289908913) ((116640*t+318330)^2) 13 (by positivity) (by ring) b12
  exact ⟨(6480*t+17687), by omega, by omega, a6.2.2.1, by rw [a6.2.2.2, b13.2.2.2]⟩

lemma family4 (t : ℕ) (hn : 71 ≤ 116640*t+85050) : Good (116640*t+85050) := by
  by_cases h : t < 2
  · interval_cases t
    · exact ⟨59, by decide +kernel⟩
    · exact ⟨7, by decide +kernel⟩
  · convert tail4 (t-2) using 1 <;> omega

lemma tail5 (t : ℕ) : Good (116640*t+347490) := by
  have a0 := terminal (12) (by omega)
  have a1 := step (1620*t+4826) (12) (1) (19440*t+57913) 1 (by positivity) (by ring) a0
  have a2 := step (6) (19440*t+57913) (12) (116640*t+347490) 2 (by positivity) (by ring) a1
  have b0 := terminal (6) (by omega)
  have b1 := step (77760*t+231655) (6) (1) (466560*t+1389931) 1 (by positivity) (by ring) b0
  have b2 := step (1) (466560*t+1389931) (6) (466560*t+1389937) 2 (by positivity) (by ring) b1
  have b3 := step (5) (466560*t+1389937) (466560*t+1389931) (2799360*t+8339616) 3 (by positivity) (by ring) b2
  have b4 := step (135*t+402) (2799360*t+8339616) (466560*t+1389937) ((19440*t+57913)^2) 4 (by positivity) (by ring) b3
  have b5 := step (36) ((19440*t+57913)^2) (2799360*t+8339616) ((116640*t+347490)^2) 5 (by positivity) (by ring) b4
  exact ⟨(19440*t+57913), by omega, by omega, a2.2.2.1, by rw [a2.2.2.2, b5.2.2.2]⟩

lemma family5 (t : ℕ) (hn : 71 ≤ 116640*t+114210) : Good (116640*t+114210) := by
  by_cases h : t < 2
  · interval_cases t
    · exact ⟨31, by decide +kernel⟩
    · exact ⟨29, by decide +kernel⟩
  · convert tail5 (t-2) using 1 <;> omega

lemma tail6 (t : ℕ) : Good (38880*t+41310) := by
  have a0 := terminal (11) (by omega)
  have a1 := step (1) (11) (1) (12) 1 (by positivity) (by ring) a0
  have a2 := step (540*t+572) (12) (11) (6480*t+6875) 2 (by positivity) (by ring) a1
  have a3 := step (1) (6480*t+6875) (12) (6480*t+6887) 3 (by positivity) (by ring) a2
  have a4 := step (4) (6480*t+6887) (6480*t+6875) (32400*t+34423) 4 (by positivity) (by ring) a3
  have a5 := step (1) (32400*t+34423) (6480*t+6887) (38880*t+41310) 5 (by positivity) (by ring) a4
  have b0 := terminal (24) (by omega)
  have b1 := step (324*t+344) (24) (1) (7776*t+8257) 1 (by positivity) (by ring) b0
  have b2 := step (5) (7776*t+8257) (24) (38880*t+41309) 2 (by positivity) (by ring) b1
  have b3 := step (23) (38880*t+41309) (7776*t+8257) (902016*t+958364) 3 (by positivity) (by ring) b2
  have b4 := step (1) (902016*t+958364) (38880*t+41309) (940896*t+999673) 4 (by positivity) (by ring) b3
  have b5 := step (4) (940896*t+999673) (902016*t+958364) (4665600*t+4957056) 5 (by positivity) (by ring) b4
  have b6 := step (9*t+9) (4665600*t+4957056) (940896*t+999673) (41990400*t^2+87544800*t+45613177) 6 (by positivity) (by ring) b5
  have b7 := step (2) (41990400*t^2+87544800*t+45613177) (4665600*t+4957056) (83980800*t^2+179755200*t+96183410) 7 (by positivity) (by ring) b6
  have b8 := step (1) (83980800*t^2+179755200*t+96183410) (41990400*t^2+87544800*t+45613177) (125971200*t^2+267300000*t+141796587) 8 (by positivity) (by ring) b7
  have b9 := step (3) (125971200*t^2+267300000*t+141796587) (83980800*t^2+179755200*t+96183410) (461894400*t^2+981655200*t+521573171) 9 (by positivity) (by ring) b8
  have b10 := step (2) (461894400*t^2+981655200*t+521573171) (125971200*t^2+267300000*t+141796587) ((32400*t+34423)^2) 10 (by positivity) (by ring) b9
  have b11 := step (1) ((32400*t+34423)^2) (461894400*t^2+981655200*t+521573171) ((38880*t+41310)^2) 11 (by positivity) (by ring) b10
  exact ⟨(32400*t+34423), by omega, by omega, a5.2.2.1, by rw [a5.2.2.2, b11.2.2.2]⟩

lemma family6 (t : ℕ) (hn : 71 ≤ 38880*t+2430) : Good (38880*t+2430) := by
  by_cases h : t < 1
  · interval_cases t
    · exact ⟨11, by decide +kernel⟩
  · convert tail6 (t-1) using 1 <;> omega

lemma tail7 (t : ℕ) : Good (38880*t+12150) := by
  have a0 := terminal (4) (by omega)
  have a1 := step (4860*t+1518) (4) (1) (19440*t+6073) 1 (by positivity) (by ring) a0
  have a2 := step (1) (19440*t+6073) (4) (19440*t+6077) 2 (by positivity) (by ring) a1
  have a3 := step (1) (19440*t+6077) (19440*t+6073) (38880*t+12150) 3 (by positivity) (by ring) a2
  have b0 := terminal (7) (by omega)
  have b1 := step (1) (7) (1) (8) 1 (by positivity) (by ring) b0
  have b2 := step (4860*t+1518) (8) (7) (38880*t+12151) 2 (by positivity) (by ring) b1
  have b3 := step (7) (38880*t+12151) (8) (272160*t+85065) 3 (by positivity) (by ring) b2
  have b4 := step (1) (272160*t+85065) (38880*t+12151) (311040*t+97216) 4 (by positivity) (by ring) b3
  have b5 := step (1215*t+378) (311040*t+97216) (272160*t+85065) (377913600*t^2+235962720*t+36832713) 5 (by positivity) (by ring) b4
  have b6 := step (1) (377913600*t^2+235962720*t+36832713) (311040*t+97216) ((19440*t+6077)^2) 6 (by positivity) (by ring) b5
  have b7 := step (3) ((19440*t+6077)^2) (377913600*t^2+235962720*t+36832713) ((38880*t+12150)^2) 7 (by positivity) (by ring) b6
  exact ⟨(19440*t+6077), by omega, by omega, a3.2.2.1, by rw [a3.2.2.2, b7.2.2.2]⟩

lemma family7 (t : ℕ) (hn : 71 ≤ 38880*t+12150) : Good (38880*t+12150) := by
  exact tail7 t

lemma tail8 (t : ℕ) : Good (38880*t+21870) := by
  have a0 := terminal (4) (by omega)
  have a1 := step (4860*t+2733) (4) (1) (19440*t+10933) 1 (by positivity) (by ring) a0
  have a2 := step (2) (19440*t+10933) (4) (38880*t+21870) 2 (by positivity) (by ring) a1
  have b0 := terminal (4) (by omega)
  have b1 := step (19440*t+10933) (4) (1) (77760*t+43733) 1 (by positivity) (by ring) b0
  have b2 := step (1) (77760*t+43733) (4) (77760*t+43737) 2 (by positivity) (by ring) b1
  have b3 := step (3) (77760*t+43737) (77760*t+43733) (311040*t+174944) 3 (by positivity) (by ring) b2
  have b4 := step (1215*t+683) (311040*t+174944) (77760*t+43737) ((19440*t+10933)^2) 4 (by positivity) (by ring) b3
  have b5 := step (4) ((19440*t+10933)^2) (311040*t+174944) ((38880*t+21870)^2) 5 (by positivity) (by ring) b4
  exact ⟨(19440*t+10933), by omega, by omega, a2.2.2.1, by rw [a2.2.2.2, b5.2.2.2]⟩

lemma family8 (t : ℕ) (hn : 71 ≤ 38880*t+21870) : Good (38880*t+21870) := by
  exact tail8 t

lemma tail9 (t : ℕ) : Good (38880*t+31590) := by
  have a0 := terminal (2) (by omega)
  have a1 := step (2) (2) (1) (5) 1 (by positivity) (by ring) a0
  have a2 := step (1) (5) (2) (7) 2 (by positivity) (by ring) a1
  have a3 := step (1) (7) (5) (12) 3 (by positivity) (by ring) a2
  have a4 := step (540*t+438) (12) (7) (6480*t+5263) 4 (by positivity) (by ring) a3
  have a5 := step (5) (6480*t+5263) (12) (32400*t+26327) 5 (by positivity) (by ring) a4
  have a6 := step (1) (32400*t+26327) (6480*t+5263) (38880*t+31590) 6 (by positivity) (by ring) a5
  have b0 := terminal (5) (by omega)
  have b1 := step (1) (5) (1) (6) 1 (by positivity) (by ring) b0
  have b2 := step (5184*t+4211) (6) (5) (31104*t+25271) 2 (by positivity) (by ring) b1
  have b3 := step (3) (31104*t+25271) (6) (93312*t+75819) 3 (by positivity) (by ring) b2
  have b4 := step (16) (93312*t+75819) (31104*t+25271) (1524096*t+1238375) 4 (by positivity) (by ring) b3
  have b5 := step (2) (1524096*t+1238375) (93312*t+75819) (3141504*t+2552569) 5 (by positivity) (by ring) b4
  have b6 := step (1) (3141504*t+2552569) (1524096*t+1238375) (4665600*t+3790944) 6 (by positivity) (by ring) b5
  have b7 := step (9*t+6) (4665600*t+3790944) (3141504*t+2552569) (41990400*t^2+65253600*t+25298233) 7 (by positivity) (by ring) b6
  have b8 := step (1) (41990400*t^2+65253600*t+25298233) (4665600*t+3790944) (41990400*t^2+69919200*t+29089177) 8 (by positivity) (by ring) b7
  have b9 := step (1) (41990400*t^2+69919200*t+29089177) (41990400*t^2+65253600*t+25298233) (83980800*t^2+135172800*t+54387410) 9 (by positivity) (by ring) b8
  have b10 := step (1) (83980800*t^2+135172800*t+54387410) (41990400*t^2+69919200*t+29089177) (125971200*t^2+205092000*t+83476587) 10 (by positivity) (by ring) b9
  have b11 := step (3) (125971200*t^2+205092000*t+83476587) (83980800*t^2+135172800*t+54387410) (461894400*t^2+750448800*t+304817171) 11 (by positivity) (by ring) b10
  have b12 := step (2) (461894400*t^2+750448800*t+304817171) (125971200*t^2+205092000*t+83476587) ((32400*t+26327)^2) 12 (by positivity) (by ring) b11
  have b13 := step (1) ((32400*t+26327)^2) (461894400*t^2+750448800*t+304817171) ((38880*t+31590)^2) 13 (by positivity) (by ring) b12
  exact ⟨(32400*t+26327), by omega, by omega, a6.2.2.1, by rw [a6.2.2.2, b13.2.2.2]⟩

lemma family9 (t : ℕ) (hn : 71 ≤ 38880*t+31590) : Good (38880*t+31590) := by
  exact tail9 t

theorem multiple1215_residue_two (n : ℕ) (hn : 71 ≤ n) (hd : 1215 ∣ n) (hr : n % 8 = 2) : Good n := by
  by_cases h0 : n % 29160 = 7290
  · have eqn : n = 29160*(n/29160)+7290 := by omega
    exact eqn ▸ family0 (n/29160) (by omega)
  by_cases h1 : n % 29160 = 17010
  · have eqn : n = 29160*(n/29160)+17010 := by omega
    exact eqn ▸ family1 (n/29160) (by omega)
  by_cases h2 : n % 116640 = 26730
  · have eqn : n = 116640*(n/116640)+26730 := by omega
    exact eqn ▸ family2 (n/116640) (by omega)
  by_cases h3 : n % 116640 = 55890
  · have eqn : n = 116640*(n/116640)+55890 := by omega
    exact eqn ▸ family3 (n/116640) (by omega)
  by_cases h4 : n % 116640 = 85050
  · have eqn : n = 116640*(n/116640)+85050 := by omega
    exact eqn ▸ family4 (n/116640) (by omega)
  by_cases h5 : n % 116640 = 114210
  · have eqn : n = 116640*(n/116640)+114210 := by omega
    exact eqn ▸ family5 (n/116640) (by omega)
  omega

set_option maxHeartbeats 800000 in
theorem multiple1215_residue_two_mod_four (n : ℕ) (hn : 71 ≤ n) (hd : 1215 ∣ n) (hr : n % 4 = 2) : Good n := by
  by_cases h : n % 8 = 2
  · exact multiple1215_residue_two n hn hd h
  by_cases h6 : n % 38880 = 2430
  · have eqn : n = 38880*(n/38880)+2430 := by omega
    exact eqn ▸ family6 (n/38880) (by omega)
  by_cases h7 : n % 38880 = 12150
  · have eqn : n = 38880*(n/38880)+12150 := by omega
    exact eqn ▸ family7 (n/38880) (by omega)
  by_cases h8 : n % 38880 = 21870
  · have eqn : n = 38880*(n/38880)+21870 := by omega
    exact eqn ▸ family8 (n/38880) (by omega)
  by_cases h9 : n % 38880 = 31590
  · have eqn : n = 38880*(n/38880)+31590 := by omega
    exact eqn ▸ family9 (n/38880) (by omega)
  omega
end A336344Divisibility

#print axioms A336344Divisibility.multiple1215_residue_two_mod_four
