import High13OutsideHazard
import High13OutsideAlpha

namespace E151Next.Outside.Nineteen
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside.Counting E151Next.Outside.Joint E151Next.Outside.Labels
open E151Next.Outside.Global
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z : Fin n}

private lemma pool_pressure (D : NearFlow.Data G U) (hz : z ∉ U) (hd : (N G z).card = 11)
    (clear : ∀ u ∈ U, ∀ v ∈ U, ¬ Bare G u v)
    (zero : reserve G U z = 0)
    (pos : 0 < singlesAt G U U z) :
    10*(N G z ∩ U).card ≤ 26 + 10*cross G U z + spill G U z := by
  have poolEq : (pool G U U z).card = singlesAt G U U z := pool_card G U U z
  obtain ⟨x,hx⟩ := card_pos.mp (poolEq.symm ▸ pos : 0 < (pool G U U z).card)
  obtain ⟨h,ht,hs⟩ := mem_biUnion.mp hx
  have free := slot_free G hz (Subset.refl _) clear ht hs
  have sp := free_sperner G (d := 11) D.fail hd free
  have c1 : c G z x = 1 := by unfold c; rw [(mem_filter.mp hs).2,card_singleton]
  rw [c1] at sp
  have size : (freeSet G z).card ≤ 2 := by simpa using sp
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
  unfold spill
  omega

private lemma quad19 (t : ℕ) : 2*t ≤ Q t + 4 ∧ (5 ≤ t → 3*t ≤ Q t + 4) ∧
    (t = 3 → Q t = 2) ∧ (t = 4 → Q t = 6) := by
  have eq := Q_eq t
  rcases le_or_gt t 5 with h|h
  · interval_cases t <;> decide
  refine ⟨by nlinarith,fun _ => by nlinarith,by omega,by omega⟩

set_option maxHeartbeats 2000000 in
private lemma ratio {d t s e m p r q : ℕ} (hi : d ≤ 12) (lo : 6 ≤ d)
    (raw : s ≤ (13-d)*t) (walk : 10*t+s ≤ e+m+38)
    (rate : r = 8*(12-d) - (if d = 7 then 4 else 0))
    (mixed : p ≤ m) (clean : p = 0 → m = 0)
    (pay : 11 ≤ d → (if d = 12 then 16 else 12)*p ≤ q)
    (full : d = 12 → s = 0 ∧ 9*t ≤ 12 + 9*p + e)
    (one : d = 11 → s ≤ 2 ∧ (2 ≤ t → s = 2 → m = 0 → 2 ≤ e))
    (pressure : d = 11 → 0 < s → 10*t ≤ 26 + 10*p + e)
    (two : d = 10 → s ≤ 4 ∧ (t = 2 → p = 0 → e = 0 → s ≤ 3))
    (three : d = 9 → 2 ≤ t → s ≤ 3*t)
    (low : d ≤ 8 → t = 2 → s ≤ 2*(12-d) + e + m ∨ 1 ≤ e ∨ (d = 6 ∧ s ≤ 13)) :
    12*s + 28*t ≤ 36 + 12*e + 8*m + 8*Q t + 8*((12-d)*t) + r*t + q ∧
    ((d = 11 → t = 2 → s = 1 → e = 0 → m = 0 → False) →
     20*s + 56*t ≤ 68 + 20*e + 12*m + 12*Q t + 12*((12-d)*t) + 2*(r*t) + 2*q) := by
  obtain ⟨sq,lg,t3,t4⟩ := quad19 t
  subst r
  by_cases h : d = 12
  · obtain ⟨a,b⟩ := full h
    have c := pay (by omega)
    subst d
    norm_num at c ⊢
    by_cases t' : t ≤ 4
    · interval_cases t <;> norm_num [Q] <;> omega
    omega
  by_cases h : d = 11
  · obtain ⟨a,b⟩ := one h
    have c := pay (by omega)
    subst d
    norm_num at c pressure ⊢
    by_cases t' : t ≤ 4
    · interval_cases t <;> norm_num [Q] <;> omega
    omega
  by_cases h : d = 10
  · obtain ⟨a,b⟩ := two h
    subst d
    norm_num at raw ⊢
    by_cases t' : t ≤ 4
    · interval_cases t <;> norm_num [Q] <;> omega
    omega
  by_cases h : d = 9
  · have a := three h
    subst d
    norm_num at raw ⊢
    by_cases t' : t ≤ 4
    · interval_cases t <;> norm_num [Q] <;> omega
    omega
  have a := low (by omega)
  have lowD : d ≤ 8 := by omega
  by_cases t' : t ≤ 4
  · interval_cases d <;> interval_cases t <;> norm_num [Q] at a raw ⊢ <;> omega
  interval_cases d <;> norm_num at a raw ⊢ <;> omega

private lemma twin_column (D : NearFlow.Data G U) (hn : n = 61) (sz : U.card = 19)
    (common : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∃ w ∈ U, G.Adj u w ∧ G.Adj v w)
    (hz : z ∉ U) :
    12*singlesAt G U U z + 28*(N G z ∩ U).card ≤
      36 + 12*spill G U z + 8*contacts G U z + 8*Q (N G z ∩ U).card +
      8*((12-(N G z).card)*(N G z ∩ U).card) +
      rate61 G z*(N G z ∩ U).card + tariffPlus G U z ∧
    (((N G z).card = 11 → (N G z ∩ U).card = 2 → singlesAt G U U z = 1 →
       spill G U z = 0 → contacts G U z = 0 → False) →
      20*singlesAt G U U z + 56*(N G z ∩ U).card ≤
      68 + 20*spill G U z + 12*contacts G U z + 12*Q (N G z ∩ U).card +
      12*((12-(N G z).card)*(N G z ∩ U).card) +
      2*(rate61 G z*(N G z ∩ U).card) + 2*tariffPlus G U z) := by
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
    exact Labels.Nineteen.two_limit G D hz common hd ht p e
  · intro hd ht
    exact singles_three_local G D.fail hz (Subset.refl _) clear label hd ht
  intro hi ht
  rw [← poolEq]
  by_cases no : ¬ Hazard G U z
  · exact (low_column G D hn common hz low hi ht no).imp_right Or.inr
  obtain ⟨h,k,v,w,_,_,_,_,_,_,e,_⟩ := not_not.mp no
  exact Or.inr (Or.inl e.ge)

/-- Two different ratios of the same walk and flow bounds. First
all the core vertices are regular; then a two-label, one-single
column must remain. -/
theorem tight_column (D : NearFlow.Data G U)
    (lower : 24 * U.card ≤ ∑ u ∈ U, linkSum G u) (hn : n = 61) (sz : U.card = 19)
    (common : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∃ w ∈ U, G.Adj u w ∧ G.Adj v w) :
    (∀ u ∈ U, (N G u ∩ U).card = 8) ∧
    ∃ z ∉ U, (N G z).card = 11 ∧ (N G z ∩ U).card = 2 ∧
      (pool G U U z).card = 1 ∧ spill G U z = 0 ∧ contacts G U z = 0 := by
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
  have outside : (Uᶜ).card = 42 := by rw [card_compl,Fintype.card_fin]; omega
  rw [outside,sz] at walk
  have twin (z : Fin n) (hz : z ∈ Uᶜ) := twin_column G D hn sz common (mem_compl.mp hz)
  have first := sum_le_sum (s := Uᶜ) (fun z hz => (twin z hz).1)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at first
  unfold over at walk
  unfold spill at first cost
  have zero : (∑ x ∈ U, outsideShort G U x) = 0 := by omega
  constructor
  · intro u hu
    have short : outsideShort G U u ≤ ∑ x ∈ U, outsideShort G U x :=
      single_le_sum (f := outsideShort G U) (fun _ _ => Nat.zero_le _) hu
    have a := outside_four G deg D.core hu
    have b := split_degree G U u
    have c := inner_eight G D.core hu
    have d := deg u
    omega
  by_contra! none
  have second := sum_le_sum (s := Uᶜ) (fun z hz => (twin z hz).2
    (fun hd ht hs e m => none z (mem_compl.mp hz) hd ht ((pool_card G U U z).trans hs) e m))
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at second
  unfold spill at second
  omega

end E151Next.Outside.Nineteen
#print axioms E151Next.Outside.Nineteen.tight_column
