import High14LowerFull

namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.Outside.Counting E151Next.Outside.Joint
open E151Next.Outside.Labels E151Next.Outside.Global
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z : Fin n}

private lemma free_size4 (D : Frontier14.Data G U) (hd : (N G z).card = 12) :
    2*(sites G U z ∩ freeSet G z).card ≤ 6 + NearFlow.spill G U z := by
  let F := sites G U z ∩ freeSet G z
  have bound : (∑ u ∈ F, (4 - c G z u)) ≤ 6 :=
    (sum_le_sum_of_subset inter_subset_right).trans (free_loss G (d := 12) D.fail D.diam hd)
  have e : (∑ u ∈ F, (c G u z - 2)) ≤ NearFlow.spill G U z :=
    sum_le_sum_of_subset (inter_subset_left.trans sdiff_subset)
  have range := sum_le_sum (s := F) (f := fun _ => (2 : ℕ))
    (g := fun u => (4 - c G z u) + (c G u z - 2)) (fun u _ => by rw [cc G u z]; omega)
  rw [sum_const,smul_eq_mul,sum_add_distrib,Nat.mul_comm _ 2] at range
  exact range.trans (add_le_add bound e)


private lemma free_two (D : Frontier14.Data G U) (hd : (N G z).card = 12)
    (nonempty : 0 < (active G U z).card) : (freeSet G z).card ≤ 2 := by
  obtain ⟨x,hx⟩ := card_pos.mp nonempty
  obtain ⟨_,h,_,_,e⟩ := active_in G hx
  have hc : c G z x = 1 := by unfold c; rw [e,card_singleton]
  have bound := free_sperner G (d := 12) D.fail hd (free G hx)
  rw [hc] at bound
  simpa using bound

/-- Two active rows exhaust the free rows at degree twelve. If t ≥ 2
and a bare label exists, a common neighbour of two labels supplies a
different free row unless some row already has at least three paths. -/
private lemma one_excess (D : Frontier14.Data G U) (J : Joined G U)
    (hz : z ∉ U) (hd : (N G z).card = 12)
    (ht : 2 ≤ (N G z ∩ U).card) (many : (active G U z).card = 2)
    (bare : NearFlow.cross G U z < (N G z ∩ U).card) :
    1 ≤ NearFlow.spill G U z := by
  have lc : (bareLabels G U z).card + NearFlow.cross G U z = (N G z ∩ U).card :=
    labels_card G U z
  obtain ⟨h,hm⟩ := card_pos.mp (show 0 < (bareLabels G U z).card by omega)
  obtain ⟨hh,bh⟩ := mem_filter.mp hm
  obtain ⟨k,ke⟩ := card_pos.mp (show 0 < ((N G z ∩ U).erase h).card by
    rw [card_erase_of_mem hh]; omega)
  obtain ⟨kh,kt⟩ := mem_erase.mp ke
  obtain ⟨b,bu,hb,kb⟩ := J h (mem_inter.mp hh).2 k (mem_inter.mp kt).2 kh.symm
  have bn : b ∉ N G z := fun m => bh.2 b ((memN G).mp m) hb
  by_contra! small
  have bound : c G b z - 2 ≤ NearFlow.spill G U z :=
    single_le_sum (f := fun x => c G x z - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨bu,bn⟩)
  rw [cc G b z] at bound
  obtain ⟨bf,be⟩ := pair_free G J hz hh kt kh.symm bh bu hb kb (by omega)
  have eq : active G U z = freeSet G z :=
    eq_of_subset_of_card_le (free G) (by rw [many]; exact free_two G D hd (by omega))
  rw [← eq] at bf
  obtain ⟨_,a,_,_,e⟩ := active_in G bf
  simp [c,e] at be

private lemma pressure12 (D : Frontier14.Data G U) (J : Joined G U)
    (hz : z ∉ U) (hd : (N G z).card = 12) :
    10*(N G z ∩ U).card ≤ 30 + 10*NearFlow.cross G U z + 2*NearFlow.spill G U z ∧
    (0 < (active G U z).card →
      10*(N G z ∩ U).card ≤ 28 + 10*NearFlow.cross G U z + NearFlow.spill G U z) := by
  have rev := Outside.live_bound G (d := 13) D.fail (U := sites G U z)
    (fun h => hz (site_core G h)) (S := columns G U z) sdiff_subset (discardable G U z)
  have eq : sites G U z \ N G z = sites G U z := by
    ext a
    exact mem_sdiff.trans ⟨fun h => h.1,fun h => ⟨h,site_out G h⟩⟩
  rw [eq,hd] at rev
  have sc := columns_card G U z
  have size := card_sdiff_add_card_inter (sites G U z) (freeSet G z)
  have h := Global.pressure G (z := z) D.core
    (allowance := 2*(columns G U z).card + 2*(sites G U z ∩ freeSet G z).card) (by omega)
  have lc : (bareLabels G U z).card + NearFlow.cross G U z = (N G z ∩ U).card :=
    labels_card G U z
  have inc : (sites G U z ∩ freeSet G z).card ≤ (freeSet G z).card := card_le_card inter_subset_right
  rw [joined_reserve G J] at h
  unfold over at h
  have f := free_size4 G D hd
  unfold NearFlow.spill at f ⊢
  refine ⟨by omega,?_⟩
  intro pos
  have := free_two G D hd pos
  omega

private lemma pressure13 (D : Frontier14.Data G U) (J : Joined G U)
    (hz : z ∉ U) (hd : (N G z).card = 13) :
    9*(N G z ∩ U).card ≤ 13 + 9*NearFlow.cross G U z + NearFlow.spill G U z := by
  have rev := Outside.full_bound G (d := 13) D.fail (U := sites G U z)
    (fun h => hz (site_core G h)) hd (S := columns G U z) sdiff_subset (discardable G U z)
  have eq : sites G U z \ N G z = sites G U z := by
    ext x
    exact mem_sdiff.trans ⟨fun h => h.1,fun h => ⟨h,site_out G h⟩⟩
  rw [eq] at rev
  have h := Global.pressure G D.core rev
  have lc : (bareLabels G U z).card + NearFlow.cross G U z = (N G z ∩ U).card :=
    labels_card G U z
  have sc := columns_card G U z
  rw [joined_reserve G J] at h
  unfold over at h
  unfold NearFlow.spill
  omega

private lemma budget12 {t s e p m : ℕ}
    (walk : 10*t ≤ 40+e+m) (cap : s ≤ 2)
    (pr : 10*t ≤ 30+10*p+2*e)
    (live : 0 < s → 10*t ≤ 28+10*p+e)
    (exc : 2 ≤ t → s = 2 → p < t → 1 ≤ e) :
    48*s+144*t ≤ 144+96*t+48*e+120*p+48*(m-p) := by
  by_cases many : 5 ≤ t
  · omega
  by_cases pos : 0 < s
  · specialize live pos
    by_cases bad : 2 ≤ t ∧ s = 2 ∧ p < t
    · have := exc bad.1 bad.2.1 bad.2.2
      by_cases lo : t ≤ 2 <;> by_cases few : p = 0 <;> by_cases med : t = 3 <;> omega
    by_cases lo : t ≤ 2 <;> by_cases few : p = 0 <;> by_cases med : t = 3 <;> omega
  omega

private lemma budget13 {t e p m : ℕ}
    (walk : 10*t ≤ 40+e+m) (pr : 9*t ≤ 13+9*p+e)
    (exc : p < t → t ≤ 1+2*e) :
    144*t ≤ 144+48*e+120*p+48*(m-p) := by
  by_cases many : 6 ≤ t
  · omega
  by_cases small : p < t
  · specialize exc small
    omega
  omega

/-- The two high degrees admit an extra half unit per excess label. -/
lemma high20 (D : Frontier14.Data G U) (J : Joined G U) (hz : z ∉ U)
    (walk : 10*(N G z ∩ U).card ≤ 40 + NearFlow.spill G U z + contacts G U z)
    (hd : 12 ≤ (N G z).card) :
    48*(received G U z).card + 144*(N G z ∩ U).card ≤ 144+cost G U z := by
  have sub := card_le_card (received_sub G U z)
  have le := D.degree z
  unfold cost
  rcases (show (N G z).card = 12 ∨ (N G z).card = 13 by omega) with h|h
  · obtain ⟨a,b⟩ := pressure12 G D J hz h
    have := budget12 walk (active_one G D h) a b (one_excess G D J hz h)
    rw [h]
    omega
  have emp := active_empty G D h
  have := budget13 walk (pressure13 G D J hz h) (full_excess G D J hz h)
  omega

end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.high20
