import High14Upper74Fees

namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

open E151Next.Outside.Labels E151Next.Outside.Global E151Next.Outside.Joint

variable {z h k : Fin n}

lemma recv_sub_near : received G U z ⊆ NearFlow.active G U z := by
  intro x hx
  obtain ⟨xm,deg,w⟩ := mem_filter.mp (received_sub G U z hx)
  exact mem_filter.mpr ⟨xm,by omega,w⟩

private lemma no_core_bare74 {x y : Fin n} (zero : NearFlow.bareCore G U x = 0) (hy : y ∈ U) :
    ¬ Bare G x y := by
  intro b
  have hp : 0 < NearFlow.bareCore G U x :=
    card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr b.1,hy⟩,b⟩⟩
  omega

/-- If one fibre has size four, at most two vertices in any other
fibre can have zero internal bare degree. -/
private lemma fibre_clean74 (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 10)
    (hh : h ∈ N G z ∩ U) (kk : k ∈ N G z ∩ U) (hk : h ≠ k)
    (full : (slot G (received G U z) z h).card = 4) :
    ((slot G (received G U z) z k).filter (fun u => NearFlow.bareCore G U u = 0)).card ≤ 2 := by
  let A := received G U z
  let B := slot G A z h
  let C := (slot G A z k).filter (fun u => NearFlow.bareCore G U u = 0)
  let V := B ∪ C
  have va : V ⊆ A := by
    intro x hx
    rcases mem_union.mp hx with hb|hc
    · exact (mem_sdiff.mp (mem_filter.mp hb).1).1
    exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hc).1).1).1
  have vu : V ⊆ U := va.trans ((recv_sub_near G).trans (NearFlow.active_sub G))
  have no : ∀ x ∈ V, ∀ y ∈ V, ¬ Bare G x y := by
    intro x xv y yv b
    rcases mem_union.mp xv with xb|xc
    · rcases mem_union.mp yv with yb|yc
      · exact b.2 h (slot_adj G xb) (slot_adj G yb)
      exact no_core_bare74 G (mem_filter.mp yc).2 (vu xv) (bare_reverse G b)
    exact no_core_bare74 G (mem_filter.mp xc).2 (vu yv) b
  have data : Three14 G U V z := ⟨D.fail,hz,vu,no,fun _ m => NearFlow.active_clean G (recv_sub_near G (va m)),hd⟩
  have fs : B ⊆ slot G V z h := by
    intro x xb
    obtain ⟨xm,e⟩ := mem_filter.mp xb
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ xb,(mem_sdiff.mp xm).2⟩,e⟩
  have ge := card_le_card fs
  have le := slot_cap14 G (V := V) D.fail (mem_inter.mp hh).1
  change B.card = 4 at full
  have eq : (slot G V z h).card = 4 := by omega
  have cs : C ⊆ slot G V z k := by
    intro x xc
    obtain ⟨xm,e⟩ := mem_filter.mp (mem_filter.mp xc).1
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_right _ xc,(mem_sdiff.mp xm).2⟩,e⟩
  exact (card_le_card cs).trans (four_three14 G data hh kk hk eq)

private lemma fibre_cost74 (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 10)
    (hh : h ∈ N G z ∩ U) (kk : k ∈ N G z ∩ U) (hk : h ≠ k)
    (full : (slot G (received G U z) z h).card = 4) :
    12 * (slot G (received G U z) z k).card ≤
      36 + ∑ u ∈ slot G (received G U z) z k, fee74 G U z u := by
  let S := slot G (received G U z) z k
  let C := S.filter (fun u => NearFlow.bareCore G U u = 0)
  have sm : C.card ≤ 2 := fibre_clean74 G D hz hd hh kk hk full
  have le : S.card ≤ 14 - (N G z).card := slot_cap14 G D.fail (mem_inter.mp kk).1
  have pay : (∑ _u ∈ S \ C, (6 : ℕ)) ≤ ∑ u ∈ S, fee74 G U z u := by
    calc
      _ ≤ ∑ u ∈ S \ C, fee74 G U z u := by
        apply sum_le_sum
        intro u hu
        have nz : NearFlow.bareCore G U u ≠ 0 := fun eq =>
          (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,eq⟩)
        unfold fee74 rate74
        split_ifs <;> omega
      _ ≤ _ := sum_le_sum_of_subset sdiff_subset
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset (show C ⊆ S from filter_subset _ _)] at pay
  change 12 * S.card ≤ 36 + ∑ u ∈ S, fee74 G U z u
  omega

theorem three74 (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 10) :
    12 * (received G U z).card ≤ 36 * (N G z ∩ U).card + 12 +
      ∑ u ∈ received G U z, fee74 G U z u := by
  let T := N G z ∩ U
  let A := received G U z
  let F := slot G A z
  have poolEq : A = T.biUnion F := by
    apply Subset.antisymm (NearFlow.into_pool G (recv_sub_near G))
    intro u hu
    obtain ⟨k,_,uk⟩ := mem_biUnion.mp hu
    exact (mem_sdiff.mp (mem_filter.mp uk).1).1
  have apart : (T : Set (Fin n)).PairwiseDisjoint F := by
    intro h _ k _ hk
    exact slots_apart G A z hk
  have cost : (∑ k ∈ T, 12 * (F k).card) ≤
      36 * T.card + 12 + ∑ k ∈ T, ∑ u ∈ F k, fee74 G U z u := by
    by_cases ex : ∃ h ∈ T, (F h).card = 4
    · obtain ⟨h,hh,full⟩ := ex
      have point (k : Fin n) (hk : k ∈ T.erase h) :
          12 * (F k).card ≤ 36 + ∑ u ∈ F k, fee74 G U z u :=
        fibre_cost74 G D hz hd hh (mem_of_mem_erase hk) (mem_erase.mp hk).1.symm full
      have tp : 0 < T.card := card_pos.mpr ⟨h,hh⟩
      have tot := sum_le_sum (s := T.erase h) point
      rw [sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem hh] at tot
      rw [← add_sum_erase T _ hh,← add_sum_erase T (fun k => ∑ u ∈ F k, fee74 G U z u) hh]
      omega
    push Not at ex
    have point (k : Fin n) (hk : k ∈ T) : 12 * (F k).card ≤ 36 := by
      have ub : (F k).card ≤ 14 - (N G z).card := slot_cap14 G D.fail (mem_inter.mp hk).1
      have ne := ex k hk
      omega
    have tot := sum_le_sum (s := T) point
    rw [sum_const,smul_eq_mul] at tot
    omega
  change 12 * A.card ≤ 36 * T.card + 12 + ∑ u ∈ A, fee74 G U z u
  rw [poolEq,card_biUnion apart,sum_biUnion apart,mul_sum]
  exact cost



lemma full74 (D : Frontier14.Data G U) (hz : z ∉ U) (hd : (N G z).card = 13) :
    12 * (received G U z).card + 42 * (N G z ∩ U).card ≤ 48 + weight74 G U z := by
  have empty := active_empty G D hd
  have sub := card_le_card (received_sub G U z)
  have rev := Outside.full_bound G (d := 13) D.fail (U := sites G U z)
    (fun h => hz (site_core G h)) hd (S := columns G U z) sdiff_subset (discardable G U z)
  have eq : sites G U z \ N G z = sites G U z := by
    ext x
    exact mem_sdiff.trans ⟨fun h => h.1,fun h => ⟨h,site_out G h⟩⟩
  rw [eq] at rev
  have h := NearFlow.active_pressure G D.core rev
  have lc := labels_card G U z
  change (bareLabels G U z).card + NearFlow.cross G U z = _ at lc
  have sc := columns_card G U z
  have pay (v : Fin n) (_ : v ∈ bareLabels G U z) :
      12*bareCore G U v ≤ 12 + tax74 (bareCore G U v) := by
    unfold tax74
    split <;> omega
  have b := sum_le_sum pay
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at b
  have le := sum_le_sum_of_subset (f := fun x => tax74 (bareCore G U x))
    (show bareLabels G U z ⊆ N G z ∩ U from filter_subset _ _)
  unfold weight74 extra74
  by_cases two : 2 ≤ (bareLabels G U z).card <;> omega

lemma two74 (D : Frontier14.Data G U) (hd : (N G z).card = 11) :
    12 * (received G U z).card + 42 * (N G z ∩ U).card ≤ 48 + weight74 G U z := by
  have h := greedy74 G D hd
  have a := (card_le_card (received_sub G U z)).trans (active_cap G D z)
  unfold weight74 extra74
  rw [hd] at a ⊢
  omega

lemma large_labels74 (D : Frontier14.Data G U) (hz : z ∉ U) (hm : U.card ≤ 44) :
    10 * (N G z ∩ U).card + (received G U z).card ≤ spill G U z + contacts G U z + 88 := by
  have bound := Outside.Next.walk_strength G D.diam D.core hz
  have inc : received G U z ⊆ pool G U U z := by
    intro u hu
    obtain ⟨xm,h,ht,_,e⟩ := active_in G (received_sub G U z hu)
    exact mem_biUnion.mpr ⟨h,ht,mem_filter.mpr ⟨xm,e⟩⟩
  have cap : (received G U z).card ≤ singlesAt G U U z :=
    (card_le_card inc).trans_eq (pool_card G U U z)
  unfold over at bound
  unfold spill
  omega

lemma weak74 (D : Frontier14.Data G U) (hz : z ∉ U)
    (one : (N G z).card = 12 →
      12 * (received G U z).card + 6 * (N G z ∩ U).card ≤ 36 + extra74 G U z) :
    12 * (received G U z).card + 30 * (N G z ∩ U).card ≤ 36 + weight74 G U z := by
  have h := D.degree z
  have cap := (card_le_card (received_sub G U z)).trans (active_cap G D z)
  have zero : (N G z ∩ U).card = 0 → (received G U z).card = 0 := by
    intro e
    rw [e,mul_zero] at cap
    omega
  by_cases full : (N G z).card = 13
  · have f := full74 G D hz full
    by_cases t : (N G z ∩ U).card = 0 <;> omega
  by_cases near : (N G z).card = 12
  · have a := one near
    unfold weight74
    rw [near]
    omega
  by_cases two : (N G z).card = 11
  · have b := two74 G D two
    by_cases t : (N G z ∩ U).card = 0 <;> omega
  by_cases three : (N G z).card = 10
  · have c := three74 G D hz three
    unfold weight74 extra74
    rw [three]
    omega
  have gap : 14 - (N G z).card = (13 - (N G z).card) + 1 := by omega
  rw [gap,Nat.add_mul,one_mul,Nat.mul_comm (13 - (N G z).card)] at cap
  have m := Nat.mul_le_mul_left (N G z ∩ U).card
    (show 4 ≤ 13 - (N G z).card by omega)
  unfold weight74
  omega

lemma col74 (D : Frontier14.Data G U) (hz : z ∉ U) (hm : U.card ≤ 44)
    (one : (N G z).card = 12 →
      12 * (received G U z).card + 18 * (N G z ∩ U).card ≤ 48 + extra74 G U z) :
    12 * (received G U z).card + 42 * (N G z ∩ U).card ≤ 48 + weight74 G U z := by
  have h := D.degree z
  have cap := (card_le_card (received_sub G U z)).trans (active_cap G D z)
  have walk := large_labels74 G D hz hm
  by_cases full : (N G z).card = 13
  · exact full74 G D hz full
  by_cases near : (N G z).card = 12
  · have e := one near
    unfold weight74
    rw [near]
    omega
  by_cases two : (N G z).card = 11
  · exact two74 G D two
  by_cases three : (N G z).card = 10
  · have c := three74 G D hz three
    unfold weight74 extra74
    rw [three]
    by_cases small : (N G z ∩ U).card ≤ 6 <;> omega
  have gap : 14 - (N G z).card = (13 - (N G z).card) + 1 := by omega
  rw [gap,Nat.add_mul,one_mul,Nat.mul_comm (13 - (N G z).card)] at cap
  have m := Nat.mul_le_mul_left (N G z ∩ U).card
    (show 4 ≤ 13 - (N G z).card by omega)
  unfold weight74 extra74
  by_cases small : (N G z ∩ U).card ≤ 8 <;> omega

end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.weak74
#print axioms E151Next.Frontier14.Slope.col74
