import High14LowerWeightFour
import High14LowerProfile
namespace E151Next.Frontier14.Slope.Patch.Narrow
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.Outside.Counting E151Next.Outside.Joint
open E151Next.Outside.Labels E151Next.Outside.Global
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z : Fin n}


open E151Next.NearFlow (bareCore cross spill rough)



private lemma six_more (D : Frontier14.Data G U) (hz : z ∉ U)
    (hd : (N G z).card = 11) (ht : (N G z ∩ U).card = 2) (size : (active G U z).card = 6) :
    6 ≤ duty G U z := by
  let A := active G U z
  have all (x : Fin n) (hx : x ∈ A) : 1 ≤ bareCore G U x := by
    obtain ⟨xm,h,hh,_,ax⟩ := Slope.active_in G hx
    obtain ⟨k,km⟩ := card_pos.mp (show 0 < ((N G z ∩ U).erase h).card by
      rw [card_erase_of_mem hh,ht]; decide)
    obtain ⟨kh,kk⟩ := mem_erase.mp km
    have pair : N G z ∩ U = {k,h} := by
      symm
      exact eq_of_subset_of_card_le (insert_subset kk (singleton_subset_iff.mpr hh))
        (by rw [ht,card_pair kh])
    have sub : A ⊆ slot G A z k ∪ slot G A z h := by
      intro y ym
      obtain ⟨yu,j,jt,_,eq⟩ := Slope.active_in G ym
      have m : y ∈ slot G A z j := mem_filter.mpr ⟨mem_sdiff.mpr ⟨ym,(mem_sdiff.mp yu).2⟩,eq⟩
      rw [pair,mem_insert,mem_singleton] at jt
      exact mem_union.mpr (jt.elim (fun e => .inl (e ▸ m)) (fun e => .inr (e ▸ m)))
    have l := (card_le_card sub).trans (card_union_le _ _)
    have hh' := slot_cap14 G D.fail (V := A) (mem_inter.mp hh).1
    have kk' := slot_cap14 G D.fail (V := A) (mem_inter.mp kk).1
    have six : A.card = 6 := size
    obtain ⟨y,ym,br⟩ := Thin.not_three_plus_one G D hz hd kk hh kh (by
      change (slot G A z k).card = 3; omega)
      (show x ∈ slot G A z h from mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,(mem_sdiff.mp xm).2⟩,ax⟩)
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_inter.mpr
      ⟨(memN G).mpr br.1,active_sub G (mem_sdiff.mp (mem_filter.mp ym).1).1⟩,br⟩⟩
  have h := sum_le_sum (s := A) (f := fun _ => (1:ℕ)) (g := bareCore G U) all
  simpa [A,size,duty] using h

private lemma pressureFull (D : Frontier14.Data G U)
    (hz : z ∉ U) (hd : (N G z).card = 13) :
    9*(N G z ∩ U).card ≤ 13 + 9*NearFlow.cross G U z + NearFlow.spill G U z + rough G U z := by
  have rev := Outside.full_bound G (d := 13) D.fail (U := sites G U z)
    (fun h => hz (site_core G h)) hd (S := columns G U z) sdiff_subset (discardable G U z)
  have eq : sites G U z \ N G z = sites G U z := by
    ext x
    exact mem_sdiff.trans ⟨fun h => h.1,fun h => ⟨h,site_out G h⟩⟩
  rw [eq] at rev
  have h := NearFlow.active_pressure G D.core rev
  have lc : (bareLabels G U z).card + NearFlow.cross G U z = (N G z ∩ U).card :=
    labels_card G U z
  have sc := columns_card G U z
  have sub := sum_le_sum_of_subset (f := bareCore G U)
    (show bareLabels G U z ⊆ N G z ∩ U from filter_subset _ _)
  unfold rough
  omega

private lemma contactsCovered (U : Finset (Fin n)) (z : Fin n) : cross G U z ≤ contacts G U z := by
  let B := (N G z ∩ U).filter (fun x => ¬ Bare G z x)
  have bound (x : Fin n) (hx : x ∈ B) : 1 ≤ c G x z := by
    obtain ⟨xu,no⟩ := mem_filter.mp hx
    have zx := (memN G).mp (mem_inter.mp xu).1
    by_contra! e
    apply no
    refine ⟨zx,?_⟩
    intro y zy xy
    exact Nat.not_le_of_lt e (card_pos.mpr ⟨y,mem_filter.mpr ⟨(memN G).mpr xy,zy⟩⟩)
  have le := sum_le_sum (s := B) (f := fun _ => (1:ℕ)) bound
  rw [sum_const,smul_eq_mul,mul_one] at le
  exact le.trans (sum_le_sum_of_subset (filter_subset _ _))




theorem slender (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 21)
    (W : NearFlow.Witness22 G U) (hz : z ∉ U) :
    32*(N G z ∩ U).card + 4*rough G U z + 10*(active G U z).card ≤
      36 + 16*((13-(N G z).card)*(N G z ∩ U).card) + 10*spill G U z +
      10*contacts G U z + 21*cross G U z + 4*Q (N G z ∩ U).card +
      6*duty G U z + 5*(sideCost G U z * rough G U z) +
      3*(∑ u ∈ U, toll G U u z) := by
  have inc : active G U z ⊆ pool G U U z := by
    intro x hx
    obtain ⟨m,h,hh,_,sl⟩ := Slope.active_in G hx
    exact mem_biUnion.mpr ⟨h,hh,mem_filter.mpr ⟨m,sl⟩⟩
  have walk : 10*(N G z ∩ U).card + (active G U z).card ≤
      spill G U z + contacts G U z + 42 := by
    have h := Outside.Next.walk_strength G D.diam D.core hz
    have le : (active G U z).card ≤ singlesAt G U U z :=
      (card_le_card inc).trans_eq (pool_card G U U z)
    unfold spill
    unfold over at h
    omega
  have r : rough G U z ≤ (N G z ∩ U).card := by
    have h := sum_le_sum (s := N G z ∩ U) (f := bareCore G U)
      (g := fun _ => (1:ℕ)) fun _ hx => match_cap G D hn hm.le (mem_inter.mp hx).2
    simpa [rough] using h
  have bs : duty G U z ≤ (active G U z).card := by
    have ub := sum_le_sum (s := active G U z) (f := bareCore G U) (g := fun _ => (1:ℕ))
      (fun _ h => match_cap G D hn hm.le (active_sub G h))
    simpa [duty] using ub
  apply evaluateFour (q := Q (N G z ∩ U).card) (t := (N G z ∩ U).card)
    (fun h => by rw [h]; decide) (fun h => by rw [h]; decide)
    (fun h => by rw [h]; decide) (fun h => by rw [h]; decide) (Nat.le_of_lt_succ (D.degree z)) (active_cap G D z) walk
    (contactsCovered G U z) bs r rfl _ _ _ (ten G D hz)
  · intro hd
    exact ⟨active_empty G D hd,pressureFull G D hz hd⟩
  · intro hd
    refine ⟨active_one G D hd,?_,?_,?_⟩
    case refine_2 =>
      intro ht p
      have old := charge_all G D hn hm.le hz
      have pair_le (e : spill G U z = 0) : ((active G U z).card = 1 →
          1 ≤ duty G U z + rough G U z ∨ 3 ≤ ∑ u ∈ U, toll G U u z) ∧
          ((active G U z).card = 2 → 3 ≤ duty G U z + rough G U z) := by
        have m0 : contacts G U z = 0 := by
          apply sum_eq_zero
          intro x xm
          have br : Bare G z x := by
            by_contra no
            have pos : 0 < cross G U z := card_pos.mpr ⟨x,mem_filter.mpr ⟨xm,no⟩⟩
            omega
          apply card_eq_zero.mpr
          exact eq_empty_iff_forall_notMem.mpr fun y m =>
            br.2 y (mem_filter.mp m).2 ((memN G).mp (mem_filter.mp m).1)
        have low : 3*(active G U z).card ≤ 2*(duty G U z + rough G U z) + demand G U z := by
          unfold sideCost at old
          rw [hd,ht,e,p,m0] at old
          norm_num [Q] at old
          omega
        unfold demand at low
        split at low
        next cond =>
          by_cases zer : duty G U z + rough G U z = 0
          · have hs := cond.2.2.1
            obtain ⟨a,am⟩ := card_pos.mp (show 0 < (active G U z).card by omega)
            have a0 : bareCore G U a ≤ duty G U z := single_le_sum (f := bareCore G U)
              (fun _ _ => Nat.zero_le _) am
            obtain ⟨_,h,_,_,ax⟩ := active_in G am
            obtain ⟨b,bm,large,rep⟩ := Trellis.expand G D hz hd ht e p am ax
              (by omega) (by omega) (fun _ u => match_cap G D hn hm.le u) W
            have fee : toll G U b z ≤ ∑ u ∈ U, toll G U u z :=
              single_le_sum (f := fun u => toll G U u z) (fun _ _ => Nat.zero_le _) bm
            unfold toll at fee
            rw [if_pos large] at fee
            change 3*repeats G (N G b ∩ U) z ≤ ∑ u ∈ U, toll G U u z at fee
            omega
    
          have := cond.2.2.1
          by_cases high : 2 ≤ duty G U z + rough G U z
          · omega
          -- A single paid endpoint already covers the weighted estimate.
          omega
        omega
      refine ⟨pair_le,?_⟩
      intro s
      obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp s
      have aa : a ∈ active G U z := by simp [eq]
      have bb : b ∈ active G U z := by simp [eq]
      have h := Pair.paired G D hz hd ht p aa bb ab
      unfold duty
      rw [eq,sum_insert (by simp [ab]),sum_singleton]
      omega
    all_goals
      have width := Width.width_bound G hz
      have low := sum_le_sum (s := bareLabels G U z) (f := fun _ => (8:ℕ))
        (g := fun h => (links G U h).card)
        fun h hh => D.core.eight h (mem_inter.mp (mem_filter.mp hh).1).2
      rw [sum_const,smul_eq_mul] at low
      have lc : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card := labels_card G U z
    · have f := free_rows74 G D hd
      omega
    intro pos
    obtain ⟨x,hx⟩ := card_pos.mp pos
    obtain ⟨_,h,_,_,e⟩ := active_in G hx
    have hc : c G z x = 1 := by unfold c; rw [e,card_singleton]
    have bound := free_sperner G (d := 12) D.fail hd (free G hx)
    rw [hc] at bound
    have f : (freeSet G z).card ≤ 2 := by simpa using bound
    have sub : (sites G U z ∩ freeSet G z).card ≤ (freeSet G z).card :=
      card_le_card inter_subset_right
    omega

  · intro hd
    exact ⟨eleven G D hz hd,thin G D hz hd,five G D hz hd,six_more G D hz hd⟩
end E151Next.Frontier14.Slope.Patch.Narrow
#print axioms E151Next.Frontier14.Slope.Patch.Narrow.slender
