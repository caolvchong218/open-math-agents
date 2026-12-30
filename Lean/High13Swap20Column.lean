import High13OutsideRatio
import High13Drop
import High13SwapGlobal
import High13Swap61GlobalPlus

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}



set_option maxHeartbeats 2000000 in
private lemma numeric20 {d t s e m p r q b : ℕ} (hi : d ≤ 12) (lo : 6 ≤ d)
    (raw : s ≤ (13-d)*t) (walk : 10*t+s ≤ e+m+40)
    (rate : r = 8*(12-d) - (if d = 7 then 4 else 0))
    (mixed : p ≤ m) (clean : p = 0 → m = 0)
    (pay : 11 ≤ d → (if d = 12 then 16 else 12)*p ≤ q)
    (full : d = 12 → s = 0 ∧ 9*t ≤ 12 + b + 9*p + e)
    (one : d = 11 → s ≤ 2 ∧ (2 ≤ t → s = 2 → m = 0 → 2 ≤ e+b))
    (two : d = 10 → s ≤ 4) (three : d = 9 → 2 ≤ t → s ≤ 3*t) :
    8*s + 20*t ≤ 24 + 8*e + 4*m + 4*Q t + 4*((12-d)*t) + r*t + q + 4*b := by
  subst r
  have quad := Q_eq t
  have lin : 4*t ≤ Q t + 10 := by
    rcases le_or_gt t 5 with h|h
    · interval_cases t <;> decide
    nlinarith
  by_cases fd : d = 12
  · obtain ⟨a,z⟩ := full fd
    have c := pay (by omega)
    subst d
    norm_num at c ⊢
    by_cases sm : t ≤ 4
    · interval_cases t <;> norm_num [Q] <;> omega
    omega
  by_cases od : d = 11
  · obtain ⟨a,z⟩ := one od
    have c := pay (by omega)
    subst d
    norm_num at c ⊢
    by_cases sm : t ≤ 4
    · interval_cases t <;> norm_num [Q] <;> omega
    omega
  have low : d ≤ 10 := by omega
  by_cases sm : t ≤ 3
  · interval_cases d <;> interval_cases t <;> norm_num [Q] at raw ⊢ <;> omega
  interval_cases d <;> norm_num at raw ⊢ <;> omega

lemma column20 (D : Data G U) (hn : n = 61) (hm : U.card = 20)
    {z : Fin n} (hz : z ∉ U) :
    8 * singlesAt G U (U \ hub G U) z + 20 * (N G z ∩ U).card ≤
      24 + 8 * spill G U z + 4 * contacts G U z + 4 * Q (N G z ∩ U).card +
      4 * ((12 - (N G z).card) * (N G z ∩ U).card) +
      rate61 G z * (N G z ∩ U).card + tariffPlus G U z + 4 * rough G U z := by
  let V := U \ hub G U
  have clear : ∀ u ∈ V, ∀ v ∈ U, ¬ Bare G u v := no_bare_left G U
  have label (u : Fin n) (hu : u ∈ V) (v : Fin n) (hv : v ∈ N G z ∩ U) :
      ¬ Bare G u v := clear u hu v (mem_inter.mp hv).2
  have low : 6 ≤ (N G z).card := by
    have hb : 2*n + (N G z).card ^ 2 + linkSum G z + excess G z + (∑ x ∈ N G z, (12 - (N G x).card)) ≤
        2 + 26 * (N G z).card := budget G (h := 13) D.cover D.diam D.degree z
    by_contra! small
    generalize (N G z).card = d at small hb
    interval_cases d <;> omega
  apply numeric20 (p := cross G U z) (Nat.le_of_lt_succ (D.degree z)) low
  · exact singles_cap_raw G D.fail U V z
  · have sub : singlesAt G U V z ≤ singlesAt G U U z := by
      apply sum_le_sum
      intro h _
      apply card_le_card
      intro x hx
      obtain ⟨xm,xe⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp xm).1).1,
        (mem_sdiff.mp xm).2⟩,xe⟩
    have walk := Next.walk_strength G D.diam D.core hz
    change 10*_ + _ + _ + _ ≤ spill G U z + _ + _ at walk
    unfold V at sub
    omega
  · rfl
  · unfold cross contacts
    rw [card_filter]
    apply sum_le_sum
    intro x hx
    split
    · next nb =>
        apply card_pos.mpr
        by_contra none
        apply nb
        refine ⟨(memN G).mp (mem_inter.mp hx).1,?_⟩
        intro y zy xy
        exact none ⟨y,mem_filter.mpr ⟨(memN G).mpr xy,zy⟩⟩
    exact Nat.zero_le _
  · exact Next.mixed_zero G
  · intro high
    unfold tariffPlus
    rw [if_pos high]
    exact Nat.le_add_right _ _
  · intro hd
    exact ⟨singles_zero_local G D.fail hz sdiff_subset label hd,
      Global.full_bound G D.fail D.core hz hd⟩
  · intro hd
    refine ⟨(singles_one G D.fail hz sdiff_subset clear hd).1,?_⟩
    intro ht hs m
    exact SevenColumns.critical_two G D.fail hz sdiff_subset clear
      (fun _ hx => inner_eight G D.core hx) hd ht hs m
  · exact fun hd => singles_two G D.fail hz sdiff_subset clear hd
  exact fun hd ht => singles_three_local G D.fail hz sdiff_subset
    (fun _ a _ b => clear _ a _ (mem_sdiff.mp b).1) label hd ht

end E151Next.NearFlow
#print axioms E151Next.NearFlow.column20
