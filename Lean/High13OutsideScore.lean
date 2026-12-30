import High13OutsideLower
import High13OutsidePair

namespace E151Next.Outside.Twenty
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside.Counting E151Next.Outside.Joint E151Next.Outside.Labels
open E151Next.Outside.Global
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z : Fin n}

private lemma free_size4 (D : NearFlow.Data G U) (hd : (N G z).card = 11) :
    2*(sites G U z ∩ freeSet G z).card ≤ 6 + spill G U z := by
  let F := sites G U z ∩ freeSet G z
  have bound : (∑ u ∈ F, (4 - c G z u)) ≤ 6 :=
    (sum_le_sum_of_subset inter_subset_right).trans (free_loss G (d := 11) D.fail D.diam hd)
  have e : (∑ u ∈ F, (c G u z - 2)) ≤ spill G U z :=
    sum_le_sum_of_subset (inter_subset_left.trans sdiff_subset)
  have range := sum_le_sum (s := F) (f := fun _ => (2 : ℕ))
    (g := fun u => (4 - c G z u) + (c G u z - 2)) (fun u _ => by rw [cc G u z]; omega)
  rw [sum_const,smul_eq_mul,sum_add_distrib,Nat.mul_comm _ 2] at range
  exact range.trans (add_le_add bound e)


private lemma pool_pressure (D : NearFlow.Data G U) (hz : z ∉ U) (hd : (N G z).card = 11)
    (clear : ∀ u ∈ U, ∀ v ∈ U, ¬ Bare G u v)
    (zero : reserve G U z = 0)
    :
    10*(N G z ∩ U).card ≤ 28 + 10*cross G U z + 2*spill G U z ∧
    (0 < singlesAt G U U z → 10*(N G z ∩ U).card ≤ 26 + 10*cross G U z + spill G U z) := by
  have rev := Outside.live_bound G (d := 12) D.fail (U := sites G U z)
    (fun h => hz (site_core G h)) (S := columns G U z) sdiff_subset (discardable G U z)
  have eq : sites G U z \ N G z = sites G U z := by
    ext a
    exact mem_sdiff.trans ⟨fun h => h.1,fun h => ⟨h,site_out G h⟩⟩
  rw [eq,hd] at rev
  have sc := columns_card G U z
  have cost := card_sdiff_add_card_inter (sites G U z) (freeSet G z)
  have h := Global.pressure G (z := z) D.core
    (allowance := 2*(columns G U z).card + 2*(sites G U z ∩ freeSet G z).card) (by omega)
  have lc : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card :=
    labels_card G U z
  have inc : (sites G U z ∩ freeSet G z).card ≤ (freeSet G z).card := card_le_card inter_subset_right
  unfold over at h
  have free := free_size4 G D hd
  unfold spill at free ⊢
  refine ⟨by omega,?_⟩
  intro pos
  have poolEq : (pool G U U z).card = singlesAt G U U z := pool_card G U U z
  obtain ⟨x,hx⟩ := card_pos.mp (poolEq.symm ▸ pos : 0 < (pool G U U z).card)
  obtain ⟨h,ht,hs⟩ := mem_biUnion.mp hx
  have free := slot_free G hz (Subset.refl _) clear ht hs
  have sp := free_sperner G (d := 11) D.fail hd free
  have c1 : c G z x = 1 := by unfold c; rw [(mem_filter.mp hs).2,card_singleton]
  rw [c1] at sp
  have size : (freeSet G z).card ≤ 2 := by simpa using sp
  omega


private lemma quad20 (t : ℕ) (many : 5 ≤ t) : 9*t ≤ 23 + 2*Q t := by
  have h := Q_eq t
  nlinarith

set_option maxHeartbeats 2200000 in
private lemma ratio {d t s e m p r q : ℕ} (hi : d ≤ 12) (lo : 6 ≤ d)
    (raw : s ≤ (13-d)*t) (walk : 10*t+s ≤ e+m+42)
    (rate : r = 8*(12-d) - (if d = 7 then 4 else 0))
    (mixed : p ≤ m) (clean : p = 0 → m = 0)
    (pay : 11 ≤ d → (if d = 12 then 16 else 12)*p ≤ q)
    (full : d = 12 → s = 0 ∧ 9*t ≤ 12 + 9*p + e)
    (one : d = 11 → s ≤ 2 ∧ (2 ≤ t → s = 2 → m = 0 → 2 ≤ e))
    (pressure : d = 11 → 10*t ≤ 28 + 10*p + 2*e ∧ (0 < s → 10*t ≤ 26 + 10*p + e))
    (two : d = 10 → s ≤ 4 ∧ (t = 2 → p ≤ 1 → e = 0 → s ≤ 3))
    (three : d = 9 → 2 ≤ t → s ≤ 3*t)
    (extra : 2 ≤ t → p ≤ 1 → e = 0 → d ≠ 12 ∧ (d = 11 → s ≤ 1))
    (five : d = 11 → t = 2 → s = 1 → e = 0 → m = 0 → False) :
    6*s + 21*t ≤ 23 + 6*e + 2*m + 2*Q t + 2*((12-d)*t) + r*t + q := by
  have large := quad20 t
  subst r
  by_cases h : d = 12
  · obtain ⟨a,b⟩ := full h
    have c := pay (by omega)
    subst d
    clear hi lo raw walk full one pay two three pressure five clean
    norm_num at c ⊢
    by_cases t' : t ≤ 4
    · interval_cases t <;> norm_num [Q] <;> omega
    omega
  by_cases h : d = 11
  · obtain ⟨a,b⟩ := one h
    obtain ⟨r1,r2⟩ := pressure h
    have c := pay (by omega)
    subst d
    have addfive : t = 2 → s = 1 → 1 ≤ e + m := by
      intro ht hs
      by_contra! low
      exact five rfl ht hs (by omega) (by omega)
    clear hi lo raw walk full one pay two three pressure five
    norm_num at c ⊢
    by_cases t' : t ≤ 4
    · interval_cases t <;> norm_num [Q] <;> omega
    omega
  by_cases h : d = 10
  · obtain ⟨a,b⟩ := two h
    subst d
    clear hi lo full one pay two three pressure five extra clean
    norm_num at raw ⊢
    by_cases t' : t ≤ 4
    · interval_cases t <;> norm_num [Q] <;> omega
    omega
  by_cases h : d = 9
  · have a := three h
    subst d
    clear hi lo full one pay two three pressure five extra clean
    norm_num at raw ⊢
    by_cases t' : t ≤ 4
    · interval_cases t <;> norm_num [Q] <;> omega
    omega
  have lowD : d ≤ 8 := by omega
  clear full one pay two three pressure five extra clean
  by_cases t' : t ≤ 4
  · interval_cases d <;> interval_cases t <;> norm_num [Q] at raw ⊢ <;> omega
  interval_cases d <;> norm_num at raw ⊢ <;> omega

theorem column (D : NearFlow.Data G U) (hn : n = 61) (sz : U.card ≤ 21)
    (common : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∃ w ∈ U, G.Adj u w ∧ G.Adj v w)
    (hz : z ∉ U)
    (five : (N G z).card = 11 → (N G z ∩ U).card = 2 → (pool G U U z).card = 1 →
      spill G U z = 0 → contacts G U z = 0 → False) :
    6*singlesAt G U U z + 21*(N G z ∩ U).card ≤
      23 + 6*spill G U z + 2*contacts G U z + 2*Q (N G z ∩ U).card +
      2*((12-(N G z).card)*(N G z ∩ U).card) +
      rate61 G z*(N G z ∩ U).card + tariffPlus G U z := by
  have clear (u : Fin n) (hu : u ∈ U) (v : Fin n) (hv : v ∈ U) : ¬ Bare G u v := by
    intro b
    obtain ⟨x,_,ux,vx⟩ := common u hu v hv b.1.ne
    exact b.2 x ux vx
  have label (u : Fin n) (hu : u ∈ U) (v : Fin n) (hv : v ∈ N G z ∩ U) :
      ¬ Bare G u v := clear u hu v (mem_inter.mp hv).2
  have zero : reserve G U z = 0 := by
    apply sum_eq_zero
    intro x hx
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact clear x (mem_inter.mp hx).2 y (mem_inter.mp (mem_filter.mp hy).1).2 (mem_filter.mp hy).2
  have low : 6 ≤ (N G z).card := by
    have hb : 2*n + (N G z).card ^ 2 + linkSum G z + excess G z + (∑ x ∈ N G z, (12 - (N G x).card)) ≤
        2 + 26 * (N G z).card := budget G (h := 13) D.cover D.diam D.degree z
    by_contra! small
    generalize (N G z).card = d at small hb
    interval_cases d <;> omega
  have poolEq : (pool G U U z).card = singlesAt G U U z := pool_card G U U z
  apply ratio (p := cross G U z) (Nat.le_of_lt_succ (D.degree z)) low
  · exact singles_cap_raw G D.fail U U z
  · have walk := Next.walk_strength G D.diam D.core hz
    change 10*_ + _ + _ + _ ≤ spill G U z + _ + _ at walk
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
    refine ⟨singles_zero_local G D.fail hz (Subset.refl _) label hd,?_⟩
    have h := Global.full_bound G D.fail D.core hz hd
    rw [zero] at h
    rw [add_zero] at h
    exact h
  · intro hd
    refine ⟨(singles_one G D.fail hz (Subset.refl _) clear hd).1,?_⟩
    intro ht hs hm
    have h := SevenColumns.critical_two G D.fail hz (Subset.refl _) clear
      (fun _ hx => inner_eight G D.core hx) hd ht hs hm
    rw [zero,add_zero] at h
    exact h
  · exact fun hd => pool_pressure G D hz hd clear zero
  · intro hd
    refine ⟨singles_two G D.fail hz (Subset.refl _) clear hd,?_⟩
    intro ht p e
    rw [← poolEq]
    exact Labels.Twenty.two_limit G D hz common hd ht p e
  · intro hd ht
    exact singles_three_local G D.fail hz (Subset.refl _) clear label hd ht
  · intro ht p e
    rw [← poolEq]
    exact Labels.Twenty.pair_pressure G D hz common ht p e
  rw [← poolEq]
  exact five

/-- The combined walk and flow estimates force a single row for
an exterior two-label vertex of degree eleven without a third walk. -/
theorem forced_column (D : NearFlow.Data G U)
    (lower : 24 * U.card ≤ ∑ u ∈ U, linkSum G u) (hn : n = 61) (sz : 20 ≤ U.card ∧ U.card ≤ 21)
    (common : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∃ w ∈ U, G.Adj u w ∧ G.Adj v w) :
    ∃ z ∉ U, (N G z).card = 11 ∧ (N G z ∩ U).card = 2 ∧
      (pool G U U z).card = 1 ∧ spill G U z = 0 ∧ contacts G U z = 0 := by
  by_contra! none
  have deg (x : Fin n) := Nat.le_of_lt_succ (D.degree x)
  have walk := Next.total G D.fail D.diam deg D.core
  have cut := cut_eq G deg D.core
  have cost := budget_plus G D lower hn
  have inc : (∑ z ∈ Uᶜ, (active G U z).card) ≤ ∑ z ∈ Uᶜ, singlesAt G U U z := by
    apply sum_le_sum
    intro z _
    have subs : active G U z ⊆ pool G U U z := by
      intro u hu
      obtain ⟨um,h,ht,_,e⟩ := active_in G hu
      exact mem_biUnion.mpr ⟨h,ht,mem_filter.mpr ⟨um,e⟩⟩
    exact (card_le_card subs).trans_eq (pool_card G U U z)
  have outside : (Uᶜ).card + U.card = 61 := by rw [card_compl,Fintype.card_fin]; omega
  have eq := sum_le_sum (s := Uᶜ) (fun z hz => column G D hn sz.2 common
    (mem_compl.mp hz) (none z (mem_compl.mp hz)))
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at eq
  unfold over at walk
  unfold spill at eq cost
  rcases (show U.card = 20 ∨ U.card = 21 by omega) with size|size
  · have q : (Uᶜ).card = 41 := by omega
    rw [q,size] at walk
    omega
  have q : (Uᶜ).card = 40 := by omega
  rw [q,size] at walk
  omega

end E151Next.Outside.Twenty
#print axioms E151Next.Outside.Twenty.forced_column
