import High13OutsideNineteen
import High13Swap61GlobalPlus
import High13SevenBridge
import High13SwapThree

namespace E151Next.Outside.Nineteen
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside.Counting E151Next.Outside.Joint E151Next.Outside.Labels
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z h k v : Fin n}

/-- The only possible obstruction to adding the common point v to
a saturated group is an extra neighbour outside the two labels. -/
private lemma extra_crossing (D : Data G U) (hk : h ≠ k) (pair : N G z ∩ U = {h,k})
    (hs : (slot G U z h).card = 13 - (N G z).card)
    (vu : v ∈ U) (hv : G.Adj h v) (kv : G.Adj k v) (clean : ¬ Bare G v k) :
    ∃ w ∈ N G z \ U, G.Adj v w ∧
      (contacts G U z + spill G U z ≤ 1 →
       contacts G U z = 0 ∧ spill G U z = 1 ∧ Bare G v w ∧
       (N G z).filter (G.Adj v) = {h,k,w}) := by
  have ht : h ∈ N G z ∩ U := by rw [pair]; simp
  have kt : k ∈ N G z ∩ U := by rw [pair]; simp
  have vn : v ∉ N G z := by
    intro vn
    have mem := mem_inter.mpr ⟨vn,vu⟩
    rw [pair,mem_insert,mem_singleton] at mem
    exact mem.elim (fun e => hv.ne e.symm) (fun e => kv.ne e.symm)
  let A := insert v (slot G U z h)
  let B := (N G z).erase h
  have vo : v ∉ slot G U z h := fun e =>
    hk (slot_own G e (mem_inter.mp kt).1 kv.symm).symm
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx xb
    rcases mem_insert.mp hx with rfl|xs
    · exact vn (mem_of_mem_erase xb)
    exact (mem_sdiff.mp (mem_filter.mp xs).1).2 (mem_of_mem_erase xb)
  have big : 13 ≤ (A ∪ B).card := by
    rw [card_union_of_disjoint dis]
    unfold A B
    rw [card_insert_of_notMem vo,card_erase_of_mem (mem_inter.mp ht).1]
    have pos := card_pos.mpr (show (N G z).Nonempty from ⟨h,(mem_inter.mp ht).1⟩)
    omega
  obtain ⟨q,hq,inc⟩ := large_set G (d := 12) D.fail _ big
  have left : A ⊆ N G h := insert_subset ((memN G).mpr hv)
    (fun _ hx => (memN G).mpr (slot_adj G hx).symm)
  have right : B ⊆ N G z := erase_subset _ _
  obtain ⟨a,aq,nza⟩ := escapes_neighbor G z q hq
  obtain ⟨b,bq,nhb⟩ := escapes_neighbor G h q hq
  have aa := (mem_union.mp (inc aq)).resolve_right (fun e => nza ((memN G).mp (right e)))
  have bb := (mem_union.mp (inc bq)).resolve_left (fun e => nhb ((memN G).mp (left e)))
  have only {x : Fin n} (xq : x ∈ q) (xa : x ∈ A) : x = v := by
    rcases mem_insert.mp xa with e|xs
    · exact e
    have xb : x ≠ b := fun e => Finset.disjoint_left.mp dis xa (e.symm ▸ bb)
    exact ((mem_erase.mp bb).1 (slot_own G xs (right bb) (hq.1.1 xq bq xb))).elim
  have vq : v ∈ q := only aq aa ▸ aq
  have row {x : Fin n} (xq : x ∈ q) (xv : x ≠ v) : x ∈ B :=
    (mem_union.mp (inc xq)).resolve_left (fun xa => xv (only xq xa))
  have wk : ∃ w ∈ q, w ≠ v ∧ w ≠ k := by
    by_cases bk : b = k
    · exact extra_vertex G hq vq (bk ▸ bq) kv.ne.symm clean
    exact ⟨b,bq,fun e => vn (e ▸ right bb),bk⟩
  obtain ⟨w,wq,wv,wk⟩ := wk
  have wb := row wq wv
  have wh := (mem_erase.mp wb).1
  have wu : w ∉ U := by
    intro e
    have m := mem_inter.mpr ⟨right wb,e⟩
    rw [pair,mem_insert,mem_singleton] at m
    exact (m.resolve_left wh) |> wk
  have vw := hq.1.1 vq wq wv.symm
  refine ⟨w,mem_sdiff.mpr ⟨right wb,wu⟩,vw,?_⟩
  intro small
  have cand : ({h,k,w} : Finset (Fin n)) ⊆ (N G z).filter (G.Adj v) :=
    insert_subset (mem_filter.mpr ⟨(mem_inter.mp ht).1,hv.symm⟩)
      (insert_subset (mem_filter.mpr ⟨(mem_inter.mp kt).1,kv.symm⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨right wb,vw⟩)))
  have prof : ({h,k,w} : Finset (Fin n)).card = 3 := by simp [hk,wh.symm,wk.symm]
  have low := card_le_card cand
  rw [prof] at low
  have up : c G v z - 2 ≤ spill G U z := single_le_sum (f := fun u => c G u z - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨vu,vn⟩)
  rw [cc G v z] at up
  unfold c at up
  have trace := (eq_of_subset_of_card_le cand (by omega)).symm
  refine ⟨by omega,by omega,?_,trace⟩
  by_contra nb
  obtain ⟨x,xq,xv,xw⟩ := extra_vertex G hq vq wq wv.symm nb
  have xb := row xq xv
  have xm := mem_filter.mpr ⟨right xb,hq.1.1 vq xq xv.symm⟩
  rw [trace,mem_insert,mem_insert,mem_singleton] at xm
  have xk := (xm.resolve_left (mem_erase.mp xb).1).resolve_right xw
  have cost : c G k z ≤ contacts G U z := single_le_sum (f := fun u => c G u z)
    (fun _ _ => Nat.zero_le _) kt
  have kw : G.Adj k w := xk ▸ hq.1.1 xq wq xw
  have pos : 0 < c G k z :=
    card_pos.mpr ⟨w,mem_filter.mpr ⟨(memN G).mpr kw,(memN G).mp (right wb)⟩⟩
  omega

def Hazard (U : Finset (Fin n)) (z : Fin n) : Prop :=
  ∃ h k v w, ((N G z).card = 7 ∨ (N G z).card = 8) ∧ h ≠ k ∧ N G z ∩ U = {h,k} ∧
    (slot G U z h).card = 13 - (N G z).card ∧ (slot G U z k).card = 13 - (N G z).card ∧
    contacts G U z = 0 ∧ spill G U z = 1 ∧ v ∈ U ∧ G.Adj h v ∧ G.Adj k v ∧
    w ∈ N G z \ U ∧ Bare G v w ∧ (N G z).filter (G.Adj v) = {h,k,w}

theorem low_column (D : Data G U) (hn : n = 61)
    (common : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∃ w ∈ U, G.Adj u w ∧ G.Adj v w)
    (hz : z ∉ U) (lo : 6 ≤ (N G z).card) (hi : (N G z).card ≤ 8)
    (ht : (N G z ∩ U).card = 2) (no : ¬ Hazard G U z) :
    (pool G U U z).card ≤ 2*(12-(N G z).card) + spill G U z + contacts G U z ∨
      ((N G z).card = 6 ∧ (pool G U U z).card ≤ 13) := by
  by_contra! bad
  obtain ⟨h,k,hk,pair⟩ := card_eq_two.mp ht
  have hh : h ∈ N G z ∩ U := by rw [pair]; simp
  have kk : k ∈ N G z ∩ U := by rw [pair]; simp
  obtain ⟨v,vu,hv,kv⟩ := common h (mem_inter.mp hh).2 k (mem_inter.mp kk).2 hk
  have clean (x : Fin n) (xu : x ∈ U) (xv : G.Adj x v) : ¬ Bare G v x := by
    intro br
    obtain ⟨a,_,va,xa⟩ := common v vu x xu xv.ne.symm
    exact br.2 a va xa
  have le1 := slot_cap G (V := U) D.fail (mem_inter.mp hh).1
  have le2 := slot_cap G (V := U) D.fail (mem_inter.mp kk).1
  have eq : (pool G U U z).card = (slot G U z h).card + (slot G U z k).card := by
    rw [pool_card,pair,sum_pair hk]
    rfl
  have hb : 2*n + (N G z).card ^ 2 + linkSum G z + excess G z + (∑ x ∈ N G z, (12 - (N G x).card)) ≤
      2 + 26 * (N G z).card := budget G (h := 13) D.cover D.diam D.degree z
  have zero : (N G z).card = 6 → spill G U z = 0 := by
    intro six
    have sub : U \ N G z ⊆ outer G z := by
      intro u hu
      obtain ⟨uu,un⟩ := mem_sdiff.mp hu
      exact mem_filter.mpr ⟨mem_univ _,fun e => hz (e ▸ uu),fun e => un ((memN G).mpr e)⟩
    have cmp : spill G U z ≤ excess G z := by
      refine le_trans ?_ (sum_le_sum_of_subset (f := fun u => c G z u - 2) sub)
      exact sum_le_sum fun u _ => by rw [cc G z u]
    rw [six] at hb
    omega
  have go (a b : Fin n) (at' : a ∈ N G z ∩ U) (bt : b ∈ N G z ∩ U)
      (ne : a ≠ b) (pr : N G z ∩ U = {a,b}) (av : G.Adj a v) (bv : G.Adj b v)
      (big : (slot G U z a).card = 13 - (N G z).card)
      (sum : (pool G U U z).card = (slot G U z a).card + (slot G U z b).card)
      (maxA : (slot G U z a).card ≤ 13-(N G z).card)
      (maxB : (slot G U z b).card ≤ 13-(N G z).card) : False := by
    obtain ⟨w,wo,_,more⟩ := extra_crossing G D ne pr big vu av bv (clean b (mem_inter.mp bt).2 bv)
    obtain ⟨m,e,br,tr⟩ := more (by omega)
    exact no ⟨a,b,v,w,by omega,ne,pr,big,by omega,m,e,vu,av,bv,wo,br,tr⟩
  by_cases first : (slot G U z h).card = 13-(N G z).card
  · exact go h k hh kk hk pair hv kv first eq le1 le2
  exact go k h kk hh hk.symm (by rw [pair,pair_comm]) kv hv (by omega)
    (eq.trans (Nat.add_comm _ _)) le2 le1

end E151Next.Outside.Nineteen
#print axioms E151Next.Outside.Nineteen.low_column

namespace E151Next.Outside.Nineteen
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside.Counting E151Next.Outside.Joint E151Next.Outside.Labels
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z : Fin n}

private lemma quad (t : ℕ) : 2*t ≤ Q t + 4 ∧ (5 ≤ t → 3*t ≤ Q t + 4) ∧
    (t = 3 → Q t = 2) ∧ (t = 4 → Q t = 6) := by
  have eq := Q_eq t
  rcases le_or_gt t 5 with h|h
  · interval_cases t <;> decide
  refine ⟨by nlinarith,fun _ => by nlinarith,by omega,by omega⟩

set_option maxHeartbeats 1000000 in
private lemma column_cost {d t s e m p r q : ℕ} (hi : d ≤ 12) (lo : 6 ≤ d)
    (raw : s ≤ (13-d)*t) (walk : 10*t+s ≤ e+m+38)
    (rate : r = 8*(12-d) - (if d = 7 then 4 else 0))
    (mixed : p ≤ m) (clean : p = 0 → m = 0)
    (pay : 11 ≤ d → (if d = 12 then 16 else 12)*p ≤ q)
    (full : d = 12 → s = 0 ∧ 9*t ≤ 12 + 9*p + e)
    (one : d = 11 → s ≤ 2 ∧ (2 ≤ t → s = 2 → m = 0 → 2 ≤ e))
    (two : d = 10 → s ≤ 4 ∧ (t = 2 → p = 0 → e = 0 → s ≤ 3))
    (three : d = 9 → 2 ≤ t → s ≤ 3*t)
    (low : d ≤ 8 → t = 2 → s ≤ 2*(12-d) + e + m ∨ (d = 6 ∧ s ≤ 13)) :
    16*s + 36*t ≤ 48 + 16*e + 12*m + 12*Q t + 12*((12-d)*t) + r*t + q := by
  obtain ⟨sq,lg,t3,t4⟩ := quad t
  subst r
  by_cases h : d = 12
  · obtain ⟨a,b⟩ := full h
    have c := pay (by omega)
    subst d
    norm_num at c ⊢
    by_cases t' : t ≤ 2
    · omega
    by_cases t'' : t = 3
    · omega
    omega
  by_cases h : d = 11
  · obtain ⟨a,b⟩ := one h
    have c := pay (by omega)
    subst d
    norm_num at c ⊢
    omega
  by_cases h : d = 10
  · obtain ⟨a,b⟩ := two h
    subst d
    norm_num at raw ⊢
    omega
  by_cases h : d = 9
  · have a := three h
    subst d
    norm_num at raw ⊢
    omega
  have a := low (by omega)
  have lowD : d ≤ 8 := by omega
  interval_cases d <;> norm_num at a raw ⊢ <;> omega

private lemma count_column (D : NearFlow.Data G U) (hn : n = 61) (sz : U.card = 19)
    (common : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∃ w ∈ U, G.Adj u w ∧ G.Adj v w)
    (hz : z ∉ U) (no : ¬ Hazard G U z) :
    16*singlesAt G U U z + 36*(N G z ∩ U).card ≤
      48 + 16*spill G U z + 12*contacts G U z + 12*Q (N G z ∩ U).card +
      12*((12-(N G z).card)*(N G z ∩ U).card) +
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
  apply column_cost (p := cross G U z) (Nat.le_of_lt_succ (D.degree z)) low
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
  · intro hd
    refine ⟨singles_two G D.fail hz (Subset.refl _) clear hd,?_⟩
    intro ht p e
    rw [← poolEq]
    exact Labels.Nineteen.two_limit G D hz common hd ht p e
  · intro hd ht
    exact singles_three_local G D.fail hz (Subset.refl _) clear label hd ht
  intro hi ht
  rw [← poolEq]
  exact low_column G D hn common hz low hi ht no

/-- Every nineteen-point support has a saturated pair of columns
with exactly one third witness at their common core neighbour. -/
theorem hazard_exists (D : NearFlow.Data G U)
    (lower : 24 * U.card ≤ ∑ u ∈ U, linkSum G u) (hn : n = 61) (sz : U.card = 19)
    (common : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∃ w ∈ U, G.Adj u w ∧ G.Adj v w) :
    ∃ z ∉ U, Hazard G U z := by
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
  have combined := sum_le_sum (s := Uᶜ) (fun z hz =>
    count_column G D hn sz common (mem_compl.mp hz) (none z (mem_compl.mp hz)))
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at combined
  have outside : (Uᶜ).card = 42 := by rw [card_compl,Fintype.card_fin]; omega
  rw [outside,sz] at walk
  unfold over at walk
  unfold spill at combined cost
  omega

end E151Next.Outside.Nineteen
#print axioms E151Next.Outside.Nineteen.hazard_exists
