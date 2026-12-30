import High13OutsideJoint

namespace E151Next.Outside.Joint
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside.Counting
open scoped Classical

private lemma quad (t : ℕ) : 2*t ≤ Q t + 5 ∧
    4*t ≤ Q t + 10 ∧ (t ≠ 2 → t ≤ Q t + 1) := by
  rcases le_or_gt t 6 with h|h
  · interval_cases t <;> decide
  have q := Q_eq t
  have : 4*t ≤ Q t := by nlinarith
  omega

lemma joint_point {t δ s e m r : ℕ}
    (raw : s ≤ (δ+1)*t)
    (zero : δ = 0 → s = 0)
    (one : δ = 1 → s ≤ 2)
    (two : δ = 2 → s ≤ 4)
    (three : δ = 3 → 2 ≤ t → s ≤ 3*t)
    (full : δ = 0 → m = 0 → 9*t ≤ e+12+2*r)
    (critical : δ = 1 → t = 2 → s = 2 → m = 0 → r = 0 → 1 ≤ e) :
    4*t + 2*s ≤ e + m + Q t + 3*(δ*t) + (if 0 < m then 4 else 0) + r + 5 := by
  obtain ⟨a,b,c⟩ := quad t
  rw [Nat.add_mul,one_mul] at raw
  by_cases h : δ = 0
  · have := zero h
    rw [h,zero_mul]
    by_cases hm : m = 0
    · have := full h hm
      split <;> omega
    split <;> omega
  by_cases h1 : δ = 1
  · have := one h1
    rw [h1,one_mul] at raw ⊢
    by_cases t2 : t = 2
    · by_cases s2 : s = 2
      · by_cases m0 : m = 0
        · by_cases r0 : r = 0
          · have := critical h1 t2 s2 m0 r0
            omega
          omega
        omega
      omega
    have := c t2
    omega
  by_cases h2 : δ = 2
  · have := two h2
    rw [h2] at raw ⊢
    omega
  by_cases h3 : δ = 3
  · have := three h3
    rw [h3] at raw ⊢
    omega
  have lo := Nat.mul_le_mul_right t (show 4 ≤ δ by omega)
  omega

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

/-- The two support orders are both impossible. The input inequalities
are the flow budget, the number of removed single rows, and the two
special column facts at exterior degrees nine and eleven. -/
theorem impossible
    (hn : n = 62) (bad : ¬ G.cliqueTransversalNumber ≤ n - 13)
    (diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w)
    (deg : ∀ u, (N G u).card ≤ 12) (K : CoreData G U)
    (size : U.card = 20 ∨ U.card = 21)
    (flow : 2*(∑ z ∈ Uᶜ, (12-(N G z).card)*(N G z ∩ U).card) +
        7*(hub G U).card + 3*((hub G U).filter (fun u => (N G u).card < 12)).card +
        5*((Uᶜ).filter (fun z => 0 < contacts G U z)).card ≤
        4*U.card + ∑ z ∈ Uᶜ, singlesAt G U U z)
    (loss : (∑ z ∈ Uᶜ, singlesAt G U U z) ≤
      (∑ z ∈ Uᶜ, singlesAt G U (U \ hub G U) z) +
      ∑ x ∈ hub G U, (N G x ∩ U).card*(13-(N G x).card))
    (three : ∀ z ∉ U, (N G z).card = 9 → 2 ≤ (N G z ∩ U).card →
        singlesAt G U (U \ hub G U) z ≤ 3*(N G z ∩ U).card)
    (critical : ∀ z ∉ U, (N G z).card = 11 → (N G z ∩ U).card = 2 →
      singlesAt G U (U \ hub G U) z = 2 → contacts G U z = 0 →
      reserve G U z = 0 → 1 ≤ over G U z) :
    False := by
  have no (u : Fin n) (hu : u ∈ U \ hub G U) (v : Fin n) (hv : v ∈ U) :
      ¬ Bare G u v := by
    obtain ⟨um,miss⟩ := mem_sdiff.mp hu
    intro br
    exact miss (mem_filter.mpr ⟨um,v,mem_inter.mpr ⟨(memN G).mpr br.1,hv⟩,br⟩)
  have point (z : Fin n) (hz : z ∈ Uᶜ) :
      4*(N G z ∩ U).card + 2*singlesAt G U (U \ hub G U) z ≤
      over G U z + contacts G U z + Q (N G z ∩ U).card +
        3*((12-(N G z).card)*(N G z ∩ U).card) +
        (if 0 < contacts G U z then 4 else 0) + reserve G U z + 5 := by
    have zo := mem_compl.mp hz
    have dz := deg z
    apply joint_point
    · rw [show 12 - (N G z).card + 1 = 13 - (N G z).card by omega]
      exact Labels.singles_cap_raw G bad U (U \ hub G U) z
    · intro d
      exact Labels.singles_zero_local G bad zo sdiff_subset
        (fun u hu v hv => no u hu v (mem_inter.mp hv).2) (by omega)
    · intro d
      exact (Labels.singles_one G bad zo sdiff_subset no (by omega)).1
    · intro d
      exact Labels.singles_two G bad zo sdiff_subset no (by omega)
    · intro d
      exact three z zo (by omega)
    · intro d
      exact full_column G bad K zo (by omega)
    intro d
    exact critical z zo (by omega)
  have cols := sum_le_sum point
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul] at cols
  have walk := joint_budget G hn bad diam deg K size
  have p := small_shortfall G hn bad diam deg K size
  have h := hub_small G deg K
  have cut := cut_eq G deg K
  have pay := payment_all G deg K
  have count : (Uᶜ).card = 62-U.card := by rw [card_compl,Fintype.card_fin]; omega
  omega

end E151Next.Outside.Joint

#print axioms E151Next.Outside.Joint.impossible
