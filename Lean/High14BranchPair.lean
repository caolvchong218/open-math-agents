import High14Upper74Defs
import High14BranchPress

namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow (bareCore spill cross rough hot22)
open E151Next.NearFlow.Press22 (spokes)
open E151Next.Outside.Joint
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z : Fin n}

private lemma hot_zero (D : Frontier14.Data G U) (hz : z ∉ U)
    (hd : (N G z).card = 12) (ht : (N G z ∩ U).card = 2)
    (e : spill G U z = 0) (p : cross G U z = 0)
    (sz : (active G U z).card = 2)
    {a : Fin n} (aa : a ∈ active G U z) (r : rough G U z ≤ 1)
    (zero : bareCore G U a = 0) : hot22 G U z a := by
  obtain ⟨_,h,hn,lh,eq⟩ := active_in G aa
  have cost := Near.pressure G D hz hd ht e p aa eq
  have lim := D.core.eight h (mem_inter.mp hn).2
  exact ⟨h,lh,eq,by omega⟩

private lemma two_total74 (x y r s t w : ℕ)
    (base : 1 ≤ x ∧ 1 ≤ y ∨ 4 ≤ x+y+r)
    (a : rate74 x ≤ s) (b : rate74 y ≤ t)
    (az : r ≤ 1 → x = 0 → 2 ≤ s)
    (bz : r ≤ 1 → y = 0 → 2 ≤ t)
    (lo : 3*r ≤ w) (hi : 9*r ≤ w+12) :
    12 ≤ s+t+w := by
  unfold rate74 at a b
  split_ifs at a b <;> omega

theorem pair74 (D : Frontier14.Data G U) (hz : z ∉ U)
    (hd : (N G z).card = 12) (ht : (N G z ∩ U).card = 2) :
    12*(received G U z).card ≤ 12 + extra74 G U z := by
  have inc := received_sub G U z
  have hi := active_one G D hd
  have r := card_le_card inc
  by_contra! bad
  unfold extra74 at bad
  have p : cross G U z = 0 := by omega
  have e : spill G U z = 0 := by omega
  have sz : (active G U z).card = 2 := by omega
  have eq := eq_of_subset_of_card_le inc (by omega)
  obtain ⟨a,b,ab,pair⟩ := card_eq_two.mp sz
  have aa : a ∈ active G U z := by simp [pair]
  have bb : b ∈ active G U z := by simp [pair]
  have bound := Pair.paired G D hz hd ht p aa bb ab
  have fee {v : Fin n} (av : v ∈ active G U z)
      (rl : rough G U z ≤ 1) (zero : bareCore G U v = 0) :
      2 ≤ fee74 G U z v := by
    unfold fee74
    rw [if_pos ⟨zero,hot_zero G D hz hd ht e p sz av rl zero⟩]
    omega
  let T := ∑ h ∈ N G z ∩ U, tax74 (bareCore G U h)
  have low : 3*rough G U z ≤ T := by
    unfold rough
    rw [mul_sum]
    refine sum_le_sum ?_
    intro x _
    unfold tax74
    split <;> omega
  have high : 9*rough G U z ≤ T+12 := by
    have tax (u : ℕ) : 9*u ≤ tax74 u + 6 := by unfold tax74; split <;> omega
    have m := sum_le_sum (s := N G z ∩ U) (fun x _ => tax (bareCore G U x))
    rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,ht] at m
    exact m
  have amount := two_total74 (bareCore G U a) (bareCore G U b) (rough G U z)
    (fee74 G U z a) (fee74 G U z b) T (by omega) (Nat.le_add_right _ _)
    (Nat.le_add_right _ _) (fee aa) (fee bb) low high
  have pay : (∑ u ∈ received G U z, fee74 G U z u) = fee74 G U z a + fee74 G U z b := by
    rw [eq,pair,sum_pair ab]
  unfold T at amount
  omega

end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.pair74
