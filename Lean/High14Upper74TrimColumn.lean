import High14Upper74TrimEleven
import High14Upper74Column24
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Labels E151Next.Outside.Global E151Next.Outside.Joint
namespace Trim
open BarePaths
variable {z h k : Fin n}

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
      40 + ∑ u ∈ slot G (received G U z) z k, feeTrim G U z u := by
  let S := slot G (received G U z) z k
  let C := S.filter (fun u => NearFlow.bareCore G U u = 0)
  have sm : C.card ≤ 2 := fibre_clean74 G D hz hd hh kk hk full
  have le : S.card ≤ 14 - (N G z).card := slot_cap14 G D.fail (mem_inter.mp kk).1
  have pay : (∑ _u ∈ S \ C, (4 : ℕ)) ≤ ∑ u ∈ S, feeTrim G U z u := by
    calc
      _ ≤ ∑ u ∈ S \ C, feeTrim G U z u := by
        apply sum_le_sum
        intro u hu
        have nz : NearFlow.bareCore G U u ≠ 0 := fun eq =>
          (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,eq⟩)
        unfold feeTrim
        split_ifs <;> omega
      _ ≤ _ := sum_le_sum_of_subset sdiff_subset
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset (show C ⊆ S from filter_subset _ _)] at pay
  change 12 * S.card ≤ 40 + ∑ u ∈ S, feeTrim G U z u
  omega

theorem ten_trim (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 10)
    (ht : (N G z ∩ U).card ≤ 3) :
    12 * (received G U z).card ≤ 36 * (N G z ∩ U).card + 12 +
      ∑ u ∈ received G U z, feeTrim G U z u := by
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
      36 * T.card + 12 + ∑ k ∈ T, ∑ u ∈ F k, feeTrim G U z u := by
    by_cases ex : ∃ h ∈ T, (F h).card = 4
    · obtain ⟨h,hh,full⟩ := ex

      by_cases another : ∃ j ∈ T.erase h, (F j).card = 4
      · obtain ⟨j,hj,ej⟩ := another
        have point (k : Fin n) (hk : k ∈ T) :
            12 * (F k).card ≤ 40 + ∑ u ∈ F k, feeTrim G U z u := by
          by_cases ne : k = h
          · subst k
            exact fibre_cost74 G D hz hd (mem_of_mem_erase hj) hh (mem_erase.mp hj).1 ej
          exact fibre_cost74 G D hz hd hh hk (Ne.symm ne) full
        have tot := sum_le_sum point
        rw [sum_add_distrib,sum_const,smul_eq_mul] at tot
        change T.card ≤ 3 at ht
        omega
      push Not at another
      have point (k : Fin n) (hk : k ∈ T.erase h) : 12 * (F k).card ≤ 36 := by
        have ub : (F k).card ≤ 14 - (N G z).card :=
          slot_cap14 G D.fail (mem_inter.mp (mem_of_mem_erase hk)).1
        have ne := another k hk
        omega
      have tp : 0 < T.card := card_pos.mpr ⟨h,hh⟩
      have tot := sum_le_sum (s := T.erase h) point
      rw [sum_const,smul_eq_mul,card_erase_of_mem hh] at tot
      rw [← add_sum_erase T _ hh]
      omega
    push Not at ex
    have point (k : Fin n) (hk : k ∈ T) : 12 * (F k).card ≤ 36 := by
      have ub : (F k).card ≤ 14 - (N G z).card := slot_cap14 G D.fail (mem_inter.mp hk).1
      have ne := ex k hk
      omega
    have tot := sum_le_sum (s := T) point
    rw [sum_const,smul_eq_mul] at tot
    omega
  change 12 * A.card ≤ 36 * T.card + 12 + ∑ u ∈ A, feeTrim G U z u
  rw [poolEq,card_biUnion apart,sum_biUnion apart,mul_sum]
  exact cost



lemma full (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card ≤ 24)
    (hz : z ∉ U) (hd : (N G z).card = 13) :
    12 * (received G U z).card + 60 * (N G z ∩ U).card ≤ 84 + weightTrim G U z := by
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
  have pay (v : Fin n) (hv : v ∈ bareLabels G U z) :
      12*bareCore G U v ≤ 12 + taxTrim (bareCore G U v) := by
    have vu := (mem_inter.mp (mem_filter.mp hv).1).2
    have high := ten G D hn (by omega) vu
    have k := D.core.eight v vu
    have b := bare_gap G U v
    have e := gap_card G U v
    unfold taxTrim
    split_ifs <;> omega
  have b := sum_le_sum pay
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at b
  have le := sum_le_sum_of_subset (f := fun x => taxTrim (bareCore G U x))
    (show bareLabels G U z ⊆ N G z ∩ U from filter_subset _ _)
  unfold weightTrim extraTrim
  by_cases two : 2 ≤ (bareLabels G U z).card <;> omega


lemma low (D : Frontier14.Data G U) (hz : z ∉ U) (hm : U.card ≤ 24)
    (hd : (N G z).card ≤ 11) :
    12 * (received G U z).card + 60 * (N G z ∩ U).card ≤ 84 + weightTrim G U z := by
  have cap := (card_le_card (received_sub G U z)).trans (active_cap G D z)
  have w := Retain.walk24 G D hz hm
  unfold weightTrim extraTrim
  by_cases hi : (N G z).card = 11
  · have e := eleven G D hz hi
    rw [hi]
    by_cases four : (N G z ∩ U).card = 4
    · have p := Retain.pressure G D z
      rw [four,hi] at p
      omega
    by_cases sm : (N G z ∩ U).card ≤ 3 <;> omega
  by_cases mid : (N G z).card = 10
  · rw [mid]
    by_cases sm : (N G z ∩ U).card ≤ 3
    · have e := ten_trim G D hz mid sm
      omega
    omega
  have gap : 14 - (N G z).card = (13 - (N G z).card) + 1 := by omega
  rw [gap,Nat.add_mul,one_mul,Nat.mul_comm (13 - (N G z).card)] at cap
  have m := Nat.mul_le_mul_left (N G z ∩ U).card
    (show 4 ≤ 13 - (N G z).card by omega)
  by_cases sm : (N G z ∩ U).card ≤ 3 <;> omega

theorem column (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card ≤ 24)
    (hz : z ∉ U)
    (aux : (N G z).card = 12 → 12*(received G U z).card +
      36 * (N G z ∩ U).card ≤ 84 + extraTrim G U z) :
    12 * (received G U z).card + 60 * (N G z ∩ U).card ≤ 84 + weightTrim G U z := by
  have h := D.degree z
  by_cases a : (N G z).card = 13
  · exact full G D hn hm hz a
  by_cases b : (N G z).card = 12
  · have t := aux b
    unfold weightTrim
    rw [b]
    omega
  exact low G D hz hm (by omega)

end Trim
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.Trim.column
