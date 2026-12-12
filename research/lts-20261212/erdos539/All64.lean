import FixedBeta
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Cast.Order


namespace Fixed539.Certificate

def combineQ (a b : ℚ) : ℚ := (a + b) / (1 + a + b)

def Valid (f : ℕ → ℚ) (split : ℕ → ℕ) (N : ℕ) : Prop :=
  f 1 = 1 ∧ ∀ d ∈ Finset.Icc 2 N,
    0 < split d ∧ split d < d ∧
    f d = combineQ (f (split d)) (f (d - split d)) ∧
    ∀ a ∈ Finset.Icc 1 (d-1), f d ≤ combineQ (f a) (f (d-a))

theorem sound (f : ℕ → ℚ) (split : ℕ → ℕ) (N : ℕ)
    (h : Valid f split N) :
    ∀ d, 0 < d → d ≤ N → beta d = (f d : ℝ) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hn
    by_cases h1 : d = 1
    · simpa [h1, h.1] using beta_one
    have hc := h.2 d (Finset.mem_Icc.mpr ⟨by omega, hn⟩)
    obtain ⟨hs, hsd, heq, hlow⟩ := hc
    apply le_antisymm
    · have hb := beta_le hs (show 0 < d - split d by omega)
      have hi₁ := ih (split d) hsd hs (by omega)
      have hi₂ := ih (d - split d) (by omega) (by omega) (by omega)
      have hd' : split d + (d - split d) = d := by omega
      rw [hd',hi₁,hi₂] at hb
      have hcast : (f d : ℝ) = ((f (split d) : ℝ) + f (d-split d)) /
          (1 + (f (split d) : ℝ) + f (d-split d)) := by
        exact_mod_cast heq
      exact hb.trans_eq hcast.symm
    · obtain ⟨a,b,ha,hb,hab,hmin⟩ := beta_min (show 2 ≤ d by omega)
      have hi₁ := ih a (by omega) ha (by omega)
      have hi₂ := ih b (by omega) hb (by omega)
      have hc := hlow a (Finset.mem_Icc.mpr ⟨ha,by omega⟩)
      have hsub : d-a=b := by omega
      rw [hsub] at hc
      rw [hmin,hi₁,hi₂]
      exact_mod_cast hc

end Fixed539.Certificate
#print axioms Fixed539.Certificate.sound


namespace Fixed539.Certificate

def Unique (f : ℕ → ℚ) (split : ℕ → ℕ) (N : ℕ) : Prop :=
  ∀ d ∈ Finset.Icc 2 N, ∀ a ∈ Finset.Icc 1 (d - 1),
    f d = combineQ (f a) (f (d-a)) ↔ a = split d ∨ d-a = split d

theorem sound_unique (f : ℕ → ℚ) (split : ℕ → ℕ) (N : ℕ)
    (hv : Valid f split N) (hu : Unique f split N)
    (d a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hd : d = a+b) (hn : d ≤ N) :
    beta d = (beta a + beta b) / (1 + beta a + beta b) ↔
      a = split d ∨ b = split d := by
  have hdpos : 0 < d := by omega
  have hsub : d-a=b := by omega
  have hc := hu d (Finset.mem_Icc.mpr ⟨by omega,hn⟩) a
    (Finset.mem_Icc.mpr ⟨ha,by omega⟩)
  rw [hsub] at hc
  rw [sound f split N hv d hdpos hn,
      sound f split N hv a ha (by omega),
      sound f split N hv b hb (by omega)]
  have he : ((f d : ℝ) = ((f a : ℝ) + f b) / (1 + (f a : ℝ) + f b)) ↔
      f d = combineQ (f a) (f b) := by
    dsimp [combineQ]
    norm_cast
  exact he.trans hc

end Fixed539.Certificate
#print axioms Fixed539.Certificate.sound_unique


namespace Fixed539.Certificate

def values : Array ℚ := #[1 / 1, 1 / 1, 2 / 3, 5 / 8, 4 / 7, 31 / 55, 26 / 47, 67 / 123, 8 / 15, 437 / 822, 370 / 699, 961 / 1822, 116 / 221, 181 / 346, 766 / 1471, 221 / 426, 16 / 31, 1459 / 2829, 1238 / 2403, 28991 / 56321, 3508 / 6823, 5483 / 10673, 23258 / 45323, 747 / 1457, 488 / 953, 26699 / 52181, 22654 / 44323, 58943 / 115425, 7132 / 13983, 11147 / 21873, 47282 / 92883, 13667 / 26873, 32 / 63, 90493 / 178192, 76826 / 151319, 1799857 / 3545808, 217916 / 429429, 340741 / 671604, 1446166 / 2851179, 1499 / 2956, 30376 / 59919, 1662565 / 3280176, 1411442 / 2785455, 3674033 / 7252208, 444820 / 878293, 695525 / 1373588, 2951870 / 5831243, 853645 / 1686708, 2000 / 3953, 60815 / 120224, 17210 / 34031, 3628705 / 7176928, 439340 / 869189, 686965 / 1359364, 2915590 / 5770939, 93685 / 185476, 61240 / 121279, 3351829 / 6639232, 2845538 / 5637887, 823001 / 1630976, 298924 / 592567, 467399 / 926732, 283382 / 562031, 245851 / 487708, 64 / 127]

def splits : Array ℕ := #[0, 0, 1, 1, 2, 2, 2, 3, 4, 4, 4, 4, 4, 5, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 10, 11, 12, 13, 14, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]

def value (d : ℕ) : ℚ := values[d]?.getD 1
def split (d : ℕ) : ℕ := splits[d]?.getD 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem valid64 : Valid value split 64 := by
  unfold Valid
  decide +kernel

theorem beta_le64 (d : ℕ) (hd : 0 < d) (hn : d ≤ 64) : beta d = (value d : ℝ) :=
  sound value split 64 valid64 d hd hn

theorem beta_8 : beta 8 = 8 / 15 := by
  convert beta_le64 8 (by omega) (by omega) using 1; norm_num [value,values]

theorem beta_9 : beta 9 = 437 / 822 := by
  convert beta_le64 9 (by omega) (by omega) using 1; norm_num [value,values]

theorem beta_10 : beta 10 = 370 / 699 := by
  convert beta_le64 10 (by omega) (by omega) using 1; norm_num [value,values]

theorem beta_11 : beta 11 = 961 / 1822 := by
  convert beta_le64 11 (by omega) (by omega) using 1; norm_num [value,values]

theorem beta_12 : beta 12 = 116 / 221 := by
  convert beta_le64 12 (by omega) (by omega) using 1; norm_num [value,values]

theorem beta_13 : beta 13 = 181 / 346 := by
  convert beta_le64 13 (by omega) (by omega) using 1; norm_num [value,values]

theorem beta_14 : beta 14 = 766 / 1471 := by
  convert beta_le64 14 (by omega) (by omega) using 1; norm_num [value,values]

theorem beta_15 : beta 15 = 221 / 426 := by
  convert beta_le64 15 (by omega) (by omega) using 1; norm_num [value,values]

theorem beta_16 : beta 16 = 16 / 31 := by
  convert beta_le64 16 (by omega) (by omega) using 1; norm_num [value,values]

theorem beta_23 : beta 23 = 747 / 1457 := by
  convert beta_le64 23 (by omega) (by omega) using 1; norm_num [value,values]

theorem beta_24 : beta 24 = 488 / 953 := by
  convert beta_le64 24 (by omega) (by omega) using 1; norm_num [value,values]

theorem beta_31 : beta 31 = 13667 / 26873 := by
  convert beta_le64 31 (by omega) (by omega) using 1; norm_num [value,values]

theorem beta_32 : beta 32 = 32 / 63 := by
  convert beta_le64 32 (by omega) (by omega) using 1; norm_num [value,values]

theorem beta_47 : beta 47 = 853645 / 1686708 := by
  convert beta_le64 47 (by omega) (by omega) using 1; norm_num [value,values]

theorem beta_48 : beta 48 = 2000 / 3953 := by
  convert beta_le64 48 (by omega) (by omega) using 1; norm_num [value,values]

theorem beta_63 : beta 63 = 245851 / 487708 := by
  convert beta_le64 63 (by omega) (by omega) using 1; norm_num [value,values]

theorem beta_64 : beta 64 = 64 / 127 := by
  convert beta_le64 64 (by omega) (by omega) using 1; norm_num [value,values]

end Fixed539.Certificate
#print axioms Fixed539.Certificate.valid64
#print axioms Fixed539.Certificate.beta_le64
#print axioms Fixed539.Certificate.beta_63


namespace Fixed539.Certificate

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem unique64 : Unique value split 64 := by
  unfold Unique
  decide +kernel

def dyadicSplit (d : ℕ) : ℕ :=
  let m := 2 ^ Nat.log2 d
  if 2 * (d-m) ≤ m then m/2 else d-m

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem split_formula : ∀ d ∈ Finset.Icc 2 64, split d = dyadicSplit d := by decide

theorem optimal_split_le64 (d a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hd : d = a+b) (hn : d ≤ 64) :
    beta d = (beta a + beta b) / (1 + beta a + beta b) ↔
      a = dyadicSplit d ∨ b = dyadicSplit d := by
  rw [← split_formula d (Finset.mem_Icc.mpr ⟨by omega, hn⟩)]
  exact sound_unique value split 64 valid64 unique64 d a b ha hb hd hn

end Fixed539.Certificate
#print axioms Fixed539.Certificate.unique64
#print axioms Fixed539.Certificate.optimal_split_le64


