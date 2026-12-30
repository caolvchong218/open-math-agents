import High14BranchTwin
import High14BranchMany

namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow (bareCore spill cross rough)
open E151Next.Outside.Joint
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

private lemma positive_rate (b : ℕ) (p : 1 ≤ b) : 14 ≤ rate b := by
  unfold rate
  have h := Nat.div_mul_le_self 36 (b+1)
  have q : 36 / (b+1) ≤ 18 := by nlinarith
  omega

/-- When the exterior degree is twelve, two active sources through
distinct labels must both have a bare edge. With a shared label,
four units are forced at the sources and the two labels combined. -/
theorem one (D : Frontier14.Data G U) (hm : U.card ≤ 25)
    {z : Fin n} (hz : z ∉ U) (hd : (N G z).card = 12) :
    48*(received G U z).card + 24*(N G z ∩ U).card ≤
      120 + 48*spill G U z + 120*cross G U z + 48*(contacts G U z - cross G U z) +
        fees G U z + 12*(∑ h ∈ N G z ∩ U, (4*bareCore G U h-5)) +
        8 * ((N G z ∩ U).filter fun h => bareCore G U h = 1).card := by
  by_cases many : 3 ≤ (N G z ∩ U).card
  · have := many14 G D hm hz hd many
    omega
  have hi := active_one G D hd
  have rel : (received G U z).card ≤ (active G U z).card := card_le_card (filter_subset _ _)
  by_contra! bad
  have ht : (N G z ∩ U).card = 2 := by omega
  have ha : (active G U z).card = 2 := by omega
  have p : cross G U z = 0 := by omega
  have e : spill G U z = 0 := by omega
  obtain ⟨a,b,ab,pair⟩ := card_eq_two.mp ha
  have aa : a ∈ active G U z := by simp [pair]
  have bb : b ∈ active G U z := by simp [pair]
  have cash : fees G U z = rate (bareCore G U a) + rate (bareCore G U b) := by
    unfold fees
    rw [pair,sum_pair ab]
  have small (x : Fin n) (hx : x ∈ N G z ∩ U) : bareCore G U x ≤ 1 := by
    have h := single_le_sum (f := fun x => 4*bareCore G U x-5) (fun _ _ => Nat.zero_le _) hx
    omega
  have same : rough G U z = ((N G z ∩ U).filter fun h => bareCore G U h = 1).card := by
    unfold rough
    rw [card_filter]
    apply sum_congr rfl
    intro x hx
    have := small x hx
    split <;> omega
  have rl : rough G U z ≤ 2 := same.le.trans ((card_filter_le _ _).trans ht.le)
  rcases Pair.paired G D hz hd ht p aa bb ab with base|wide
  · have := positive_rate _ base.1
    have := positive_rate _ base.2
    omega
  have kick (v : ℕ) : 3 ≤ v → 23 ≤ rate v := by
    intro hv
    unfold rate
    have h := Nat.div_mul_le_self 36 (v+1)
    have q : 36 / (v+1) ≤ 9 := by nlinarith
    omega
  have top (v : ℕ) : 4 ≤ v → 25 ≤ rate v := by
    intro hv
    unfold rate
    have h := Nat.div_mul_le_self 36 (v+1)
    have q : 36 / (v+1) ≤ 7 := by nlinarith
    omega
  have ap := positive_rate (bareCore G U a)
  have bp := positive_rate (bareCore G U b)
  have ak := kick (bareCore G U a)
  have bk := kick (bareCore G U b)
  have atp := top (bareCore G U a)
  have btp := top (bareCore G U b)
  omega

end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.one
