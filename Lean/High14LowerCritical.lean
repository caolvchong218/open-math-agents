import High14LowerDeposit
import High14BranchDoubled
namespace E151Next.Frontier14.Slope.Patch
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.Outside.Counting E151Next.Outside.Joint
open E151Next.Outside.Labels E151Next.Outside.Global
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z : Fin n}


open E151Next.NearFlow (bareCore cross spill rough)


set_option maxHeartbeats 1200000 in
private lemma ratio {d t s e m p b r a f : ℕ}
    (hi : d ≤ 13) (raw : s ≤ (14-d)*t) (walk : 10*t+s ≤ e+m+42) (mix : p ≤ m)
    (small : r ≤ t) (paid : (13-d+(t-1))*r = a)
    (full : d=13 → s=0 ∧ 9*t ≤ 13+9*p+e+r)
    (near : d=12 → s ≤ 2 ∧ 18*t+2*s ≤ 50+16*p+3*e ∧
      (t=2 → p=0 → (e=0 → 3*s≤2*(b+r)+f) ∧ (s=2 → 2 ≤ b+r ∨ 4 ≤ b+r+2*e)) ∧ (0<s → 9*t+s ≤ 24+8*p+e))
    (two : d=11 → 2*s ≤ 8+b ∧ (p=0 → e=0 → b=0 → r=0 → s ≤ 3) ∧ (t=2 → s=5 → 3 ≤ b))
    (three : d=10 → (t=2 ∨ t=3) → 2*s ≤ 2*(2*t+2)+b) :
    3*s + 11*t ≤ 12 + 5*((13-d)*t) + 3*e + 3*m + 7*p + Q t + (2*b+a) + f := by
  by_cases big : 7 ≤ t
  · omega
  have q3 : t=3 → Q t=2 := by rintro rfl; decide
  have q4 : t=4 → Q t=6 := by rintro rfl; decide
  have q5 : t=5 → Q t=12 := by rintro rfl; decide
  have q6 : t=6 → Q t=20 := by rintro rfl; decide
  by_cases d4 : 4 ≤ 13-d
  · have l := Nat.mul_le_mul_right t d4
    rw [show 14-d = 13-d + 1 by omega,Nat.add_mul,one_mul] at raw
    by_cases other : 5 ≤ 13-d
    · have := Nat.mul_le_mul_right t other
      by_cases sm : t ≤ 2 <;> omega
    by_cases sm : t ≤ 2 <;> omega
  rcases (show d=10 ∨ d=11 ∨ d=12 ∨ d=13 by omega) with hd|hd|hd|hd
  · specialize three hd
    rw [hd] at raw ⊢
    by_cases middle : t=2 ∨ t=3
    · specialize three middle
      omega
    omega
  · obtain ⟨cap,loss,five⟩ := two hd
    have A : 2*r ≤ a := by rw [← paid]; exact Nat.mul_le_mul_right _ (by omega)
    rw [hd] at raw ⊢
    by_cases ex : p=0 ∧ e=0 ∧ b=0 ∧ r=0
    · have := loss ex.1 ex.2.1 ex.2.2.1 ex.2.2.2
      omega
    by_cases m5 : t=2 ∧ s=5
    · have := five m5.1 m5.2
      omega
    by_cases small4 : s ≤ 4 <;> omega
  · obtain ⟨cap,pr,pair,few⟩ := near hd
    rw [hd] at raw ⊢
    by_cases hit : t=2 ∧ p=0
    · have A : 2*r ≤ a := by rw [← paid]; exact Nat.mul_le_mul_right _ (by omega)
      obtain ⟨lo,hi'⟩ := pair hit.1 hit.2
      by_cases ow : s=2
      · have := hi' ow; omega
      omega
    by_cases extra : p=0 <;> by_cases pos : 0<s
    · specialize few pos; omega
    · omega
    · specialize few pos;omega
    omega
  · obtain ⟨zero,pr⟩ := full hd
    rw [hd]
    by_cases top : t ≤ 1
    · omega
    have A : r ≤ a := by rw [← paid]; exact Nat.le_mul_of_pos_left r (by omega)
    by_cases enough : t ≤ p+1 <;> omega

private lemma pressure13 (D : Frontier14.Data G U)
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

private lemma contactsJoined (U : Finset (Fin n)) (z : Fin n) : cross G U z ≤ contacts G U z := by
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



noncomputable def demand (U : Finset (Fin n)) (z : Fin n) :=
  if (N G z).card = 12 ∧ (N G z ∩ U).card = 2 ∧ (active G U z).card = 1 ∧
      cross G U z = 0 ∧ spill G U z = 0 then 3 - 2*(duty G U z + rough G U z)
  else 0

lemma charge_all (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card ≤ 21)
    (hz : z ∉ U) :
    3*(active G U z).card + 11*(N G z ∩ U).card ≤
      12 + 5*((13-(N G z).card)*(N G z ∩ U).card) + 3*spill G U z +
        3*contacts G U z + 7*cross G U z + Q (N G z ∩ U).card +
        (2*duty G U z + sideCost G U z * rough G U z) + demand G U z := by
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
      (g := fun _ => (1:ℕ)) fun _ hx => match_cap G D hn hm (mem_inter.mp hx).2
    simpa [rough] using h
  apply ratio (Nat.le_of_lt_succ (D.degree z)) (active_cap G D z) walk
    (contactsJoined G U z) r rfl _ _ _ (ten G D hz)
  · intro hd
    exact ⟨active_empty G D hd,pressure13 G D hz hd⟩
  · intro hd
    refine ⟨active_one G D hd,?_,?_,?_⟩
    case refine_2 =>
      intro ht p
      have pair_le (e : spill G U z = 0) : 3 * (active G U z).card ≤
          2*(duty G U z + rough G U z) + demand G U z := by
        have lo := active_one G D hd
        by_cases pos : (active G U z).card = 2
        · obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp pos
          have aa : a ∈ active G U z := by simp [eq]
          have bb : b ∈ active G U z := by simp [eq]
          obtain ⟨_,i,im,_,ax⟩ := Slope.active_in G aa
          obtain ⟨_,j,jm,_,bx⟩ := Slope.active_in G bb
          have cap := fun (u : Fin n) (hu : u∈U) => match_cap G D hn hm hu
          have force := (Doubled.force G D hz hd ht p e aa bb ab ax bx cap).1
          have f := Pair.paired G D hz hd ht p aa bb ab
          have ri : bareCore G U i ≤ rough G U z :=
            single_le_sum (f := bareCore G U) (fun _ _ => Nat.zero_le _) im
          have rj : bareCore G U j ≤ rough G U z :=
            single_le_sum (f := bareCore G U) (fun _ _ => Nat.zero_le _) jm
          unfold duty
          rw [eq,sum_pair ab,card_pair ab]
          omega
        by_cases one : (active G U z).card = 1
        · unfold demand
          rw [if_pos ⟨hd,ht,one,p,e⟩]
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
    exact ⟨eleven G D hz hd,thin G D hz hd,five G D hz hd⟩


theorem critical_total (D : Frontier14.Data G U) (hn : n = 74)
    (hm : U.card = 21)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) :
    4 ≤ ∑ z ∈ Uᶜ, demand G U z := by
  have budget := covered_cash G D hn hm lower point
  have walk := walk14 G D
  have cut := cut_short14 G D
  have size : (Uᶜ).card + U.card = 74 := by simp [hn]
  have loss := shadow_fine G D
  have inc := sum_le_sum (s := Uᶜ) (fun z _ => card_le_card (received_sub G U z))
  have cols := sum_le_sum (s := Uᶜ) (fun z hz =>
    charge_all G D hn hm.le (mem_compl.mp hz))
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at cols budget
  rw [hm] at walk
  omega



theorem critical_many (D : Frontier14.Data G U) (hn : n = 74)
    (hm : U.card = 21)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) :
    2 ≤ ((Uᶜ).filter fun z => (N G z).card = 12 ∧ (N G z ∩ U).card = 2 ∧
      (active G U z).card = 1 ∧ cross G U z = 0 ∧ spill G U z = 0 ∧
      duty G U z + rough G U z ≤ 1).card := by
  have tot := critical_total G D hn hm lower point
  let crit (z : Fin n) := (N G z).card = 12 ∧ (N G z ∩ U).card = 2 ∧
      (active G U z).card = 1 ∧ cross G U z = 0 ∧ spill G U z = 0 ∧
      duty G U z + rough G U z ≤ 1
  have each (z : Fin n) (hz : z ∈ Uᶜ) : demand G U z ≤ if crit z then 3 else 0 := by
    unfold demand crit
    split_ifs <;> omega
  have bd := sum_le_sum each
  rw [← sum_filter,sum_const,smul_eq_mul] at bd
  have lim := tot.trans bd
  have force2 (m : ℕ) (h : 4 ≤ m * 3) : 2 ≤ m := by omega
  exact force2 _ lim

end E151Next.Frontier14.Slope.Patch
#print axioms E151Next.Frontier14.Slope.Patch.critical_total
#print axioms E151Next.Frontier14.Slope.Patch.critical_many
