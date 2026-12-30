import High13Swap20Column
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



lemma short20 (D : Data G U) (hn : n = 61) (hm : U.card = 20) :
    18 * (∑ u ∈ U, outsideShort G U u) + (∑ u ∈ U, squareCost G U u) ≤ 122 := by
  have deg (x : Fin n) := Nat.le_of_lt_succ (D.degree x)
  have walk := Next.total G D.fail D.diam deg D.core
  have cut := cut_eq G deg D.core
  have s := sum_le_sum (s := Uᶜ) (fun z _ => singles_cap_raw G D.fail U U z)
  have a (z : Fin n) (_hz : z ∈ Uᶜ) :
      (13 - (N G z).card) * (N G z ∩ U).card =
      (12 - (N G z).card) * (N G z ∩ U).card + (N G z ∩ U).card := by
    rw [show 13 - (N G z).card = 12 - (N G z).card + 1 by have := deg z; omega,
      Nat.add_mul,one_mul]
  rw [sum_congr rfl a,sum_add_distrib] at s
  change (∑ z ∈ Uᶜ, singlesAt G U U z) ≤ (∑ z ∈ Uᶜ,(12 - (N G z).card) * (N G z ∩ U).card) + (∑ z ∈ Uᶜ,(N G z ∩ U).card) at s
  have ext : (Uᶜ).card = 41 := by rw [card_compl,Fintype.card_fin]; omega
  rw [ext,hm] at walk
  omega

private lemma short_share20 (D : Data G U) (hn : n = 61) (hm : U.card = 20)
    (four : 4 ≤ ∑ u ∈ U, ((links G U u).card - 8)) :
    4 ≤ (∑ u ∈ U, outsideShort G U u) ∧
    8 * (∑ x ∈ hub G U, (N G x ∩ U).card * (13 - (N G x).card)) +
      4 * (∑ z ∈ Uᶜ, rough G U z) + 192 ≤
      60 * (∑ u ∈ U, outsideShort G U u) + 2 * (∑ u ∈ U, squareCost G U u) := by
  let H := hub G U
  have sub : H ⊆ U := filter_subset _ _
  have pos (x : Fin n) (hx : x ∈ H) : 1 ≤ bareCore G U x := by
    obtain ⟨_,y,m,b⟩ := mem_filter.mp hx
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨m,b⟩⟩
  have step (x : Fin n) (hx : x ∈ U) :
      (links G U x).card - 8 + (12 - (N G x).card) + bareCore G U x ≤ outsideShort G U x := by
    have := D.degree x
    have := D.core.eight x hx
    have := gap_card G U x
    have := split_degree G U x
    have := bare_gap G U x
    unfold outsideShort
    omega
  have count := sum_le_sum (s := U) step
  simp only [sum_add_distrib] at count
  have hc : H.card ≤ ∑ x ∈ U, bareCore G U x := by
    have r := sum_le_sum (s := H) pos
    rw [sum_const,smul_eq_mul,mul_one] at r
    exact r.trans (sum_le_sum_of_subset sub)
  have rev : (∑ z ∈ Uᶜ, rough G U z) =
      ∑ x ∈ H, (N G x ∩ Uᶜ).card * bareCore G U x := by
    rw [rough_sum]
    symm
    apply sum_subset sub
    intro x hx out
    have zero : bareCore G U x = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact out (mem_filter.mpr ⟨hx,y,mem_filter.mp hy⟩)
    rw [zero,mul_zero]
  have cap := short20 G D hn hm
  refine ⟨by omega,?_⟩
  rw [rev]
  change 8 * (∑ x ∈ H, _) + _ + _ ≤ _
  rcases H.eq_empty_or_nonempty with he|⟨w,wh⟩
  · rw [he,sum_empty,sum_empty]
    omega
  have tw : 1 < H.card := by
    obtain ⟨_w,y,ym,by'⟩ := mem_filter.mp wh
    have yh : y ∈ H := mem_filter.mpr ⟨(mem_inter.mp ym).2,w,
      mem_inter.mpr ⟨(memN G).mpr by'.1.symm,sub wh⟩,bare_reverse G by'⟩
    exact one_lt_card_iff.mpr ⟨w,y,wh,yh,by'.1.ne⟩
  have sz : H.card = 2 := by omega
  have line (x : Fin n) (hx : x ∈ H) :
      8 * ((N G x ∩ U).card * (13 - (N G x).card)) +
      4 * ((N G x ∩ Uᶜ).card * bareCore G U x) ≤ 84 + 2 * squareCost G U x := by
    have bad : 12 - (N G x).card ≤ ∑ y ∈ U, (12 - (N G y).card) :=
      single_le_sum (f := fun y => 12 - (N G y).card) (fun _ _ => Nat.zero_le _) (sub hx)
    have d := D.degree x
    have hd : (N G x).card = 12 := by omega
    have incl : (N G x ∩ U).filter (Bare G x) ⊆ H.erase x := by
      intro y hy
      obtain ⟨m,b⟩ := mem_filter.mp hy
      exact mem_erase.mpr ⟨b.1.ne.symm,mem_filter.mpr ⟨(mem_inter.mp m).2,x,
        mem_inter.mpr ⟨(memN G).mpr b.1.symm,sub hx⟩,bare_reverse G b⟩⟩
    have le : bareCore G U x ≤ 1 := (card_le_card incl).trans (by rw [card_erase_of_mem hx,sz])
    have be : bareCore G U x = 1 := le_antisymm le (pos x hx)
    have a := split_degree G U x
    have h := inner_eight G D.core (sub hx)
    rw [hd,be]
    have r : (N G x ∩ Uᶜ).card ≤ 4 := by omega
    unfold squareCost outsideShort
    interval_cases (N G x ∩ Uᶜ).card <;> omega
  have total := sum_le_sum (s := H) line
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at total
  have sq := sum_le_sum_of_subset (f := squareCost G U) sub
  omega

set_option maxHeartbeats 1800000 in
theorem no_heavy20 (D : Data G U) (hn : n = 61) (hm : U.card = 20)
    (lower : 24 * U.card ≤ ∑ u ∈ U, linkSum G u)
    {u v : Fin n} (hu : u ∈ U) (hv : v ∈ U) (ne : u ≠ v)
    (su : 10 ≤ (links G U u).card) (sv : 10 ≤ (links G U v).card) : False := by
  have four : 4 ≤ ∑ x ∈ U, ((links G U x).card - 8) := by
    have sub : ({u,v} : Finset (Fin n)) ⊆ U := insert_subset hu (singleton_subset_iff.mpr hv)
    have step := sum_le_sum_of_subset (f := fun x => (links G U x).card - 8) sub
    rw [sum_pair ne] at step
    omega
  have positive : 0 < ∑ x ∈ U, squareCost G U x := by
    have a := D.degree u
    have b := split_degree G U u
    have c := gap_card G U u
    have pos : 2 ≤ outsideShort G U u := by unfold outsideShort; omega
    refine lt_of_lt_of_le ?_ (single_le_sum (f := squareCost G U) (fun _ _ => Nat.zero_le _) hu)
    exact Nat.mul_pos (by omega : 0 < outsideShort G U u) (by omega : 0 < outsideShort G U u - 1)
  obtain ⟨_,share⟩ := short_share20 G D hn hm four
  have deg (x : Fin n) := Nat.le_of_lt_succ (D.degree x)
  have walk := Next.total G D.fail D.diam deg D.core
  have cut := cut_eq G deg D.core
  have cost := budget_plus G D lower hn
  have inc : (∑ z ∈ Uᶜ, (active G U z).card) ≤ ∑ z ∈ Uᶜ, singlesAt G U U z := by
    apply sum_le_sum
    intro z _
    have subs : active G U z ⊆ pool G U U z := by
      intro a ha
      obtain ⟨am,h,ht,_,e⟩ := active_in G ha
      exact mem_biUnion.mpr ⟨h,ht,mem_filter.mpr ⟨am,e⟩⟩
    exact (card_le_card subs).trans_eq (pool_card G U U z)
  have outside : (Uᶜ).card = 41 := by rw [card_compl,Fintype.card_fin]; omega
  rw [outside,hm] at walk
  have cols := sum_le_sum (s := Uᶜ) (fun _ hz => column20 G D hn hm (mem_compl.mp hz))
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at cols
  have drop : (∑ z ∈ Uᶜ, singlesAt G U U z) ≤
      (∑ z ∈ Uᶜ, singlesAt G U (U \ hub G U) z) +
        ∑ x ∈ hub G U, (N G x ∩ U).card * (13 - (N G x).card) :=
    loss_bound G D.fail U (hub G U)
  unfold over at walk
  unfold spill at cost cols
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.no_heavy20
