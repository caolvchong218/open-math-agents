import High14LowerFour
import High14LowerSharp
import High14LowerWalk
import High14BranchJoined

namespace E151Next.Frontier14.Slope.Clean
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.Outside.Counting E151Next.Outside.Joint
open E151Next.Outside.Labels E151Next.Outside.Global
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z : Fin n}


open E151Next.NearFlow (bareCore cross spill rough)

/- The sum of the two-step path budget and the doubled degree budget.
A gain of eleven per additional core neighbour leaves a gap of four
when the core has size twenty and the graph has order seventy-four. -/
set_option maxHeartbeats 1000000 in
private lemma ratio {d t s e m p : ℕ}
    (hi : d ≤ 13) (raw : s ≤ (14-d)*t) (walk : 10*t+s ≤ e+m+40) (mix : p ≤ m)
    (full : d=13 → s=0 ∧ 9*t ≤ 13+9*p+e ∧ (p<t → t ≤ 1+2*e))
    (near : d=12 → s ≤ 2 ∧ 10*t ≤ 30+10*p+2*e ∧ (0<s → 10*t ≤ 28+10*p+e) ∧
      (t=2 → p=0 → s ≤ e))
    (two : d=11 → s ≤ 4 ∧ (p=0 → e=0 → s ≤ 3))
    (three : d=10 → (t=2 ∨ t=3) → s ≤ 2*t+2+e+m)
    (high : 12 ≤ d → t=3 → 36*s+252 ≤ 180*(13-d)+36*e+36*m+60*p+24) :
    3*s + 11*t ≤ 12 + 5*((13-d)*t) + 3*e + 3*m + 5*p + Q t := by
  by_cases big : 6 ≤ t
  · omega
  by_cases d4 : 4 ≤ 13-d
  · have l := Nat.mul_le_mul_right t d4
    rw [show 14-d = 13-d + 1 by omega,Nat.add_mul,one_mul] at raw
    by_cases sm : t ≤ 2 <;> omega
  have q3 : t=3 → Q t=2 := by rintro rfl; decide
  have q4 : t=4 → Q t=6 := by rintro rfl; decide
  have q5 : t=5 → Q t=12 := by rintro rfl; decide
  rcases (show d=10 ∨ d=11 ∨ d=12 ∨ d=13 by omega) with hd|hd|hd|hd
  · specialize three hd
    rw [hd] at raw ⊢
    by_cases middle : t=2 ∨ t=3
    · specialize three middle
      omega
    omega
  · obtain ⟨cap,loss⟩ := two hd
    rw [hd] at raw ⊢
    by_cases ex : p=0 ∧ e=0
    · have := loss ex.1 ex.2
      omega
    omega
  · obtain ⟨cap,pr,live,pair⟩ := near hd
    rw [hd] at high raw ⊢
    specialize high (by decide)
    by_cases pos : 0<s
    · specialize live pos
      by_cases hit : t=2 ∧ p=0
      · have := pair hit.1 hit.2
        omega
      omega
    omega
  · obtain ⟨zero,pr,strict⟩ := full hd
    rw [hd] at high ⊢
    specialize high (by decide)
    by_cases ge : t ≤ p
    · omega
    specialize strict (by omega)
    by_cases wide : 3 ≤ t
    · omega
    by_cases none : p=0 <;> omega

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


lemma raw_eq (D : Frontier14.Data G U) (J : Joined G U)
    (small : (∑ x ∈ U, short14 G U x) ≤ 2) (z : Fin n) :
    singlesAt G U U z = (active G U z).card := by
  have all_deg (u : Fin n) (hu : u ∈ U) : 11 ≤ (N G u).card := by
    have l := inner_eight G D.core hu
    have r := outside_five G (fun v => Nat.le_of_lt_succ (D.degree v)) D.core hu
    have sp := split_degree G U u
    have : short14 G U u ≤ ∑ x ∈ U, short14 G U x :=
      single_le_sum (f := short14 G U) (fun _ _ => Nat.zero_le _) hu
    omega
  have eq : pool G U U z = active G U z := by
    ext u
    constructor
    · intro um
      obtain ⟨h,ht,us⟩ := mem_biUnion.mp um
      obtain ⟨un,e⟩ := mem_filter.mp us
      have uU := (mem_sdiff.mp un).1
      have hU := (mem_inter.mp ht).2
      have uh := slot_adj G us
      obtain ⟨w,wu,uw,hw⟩ := J u uU h hU uh.ne
      have hl : h ∈ links G U u := mem_filter.mpr
        ⟨mem_filter.mpr ⟨hU,uh⟩,w,mem_filter.mpr ⟨wu,uw⟩,hw⟩
      exact mem_filter.mpr ⟨un,all_deg u uU,h,hl,e⟩
    · intro hx
      obtain ⟨um,h,hh,_,eq⟩ := Slope.active_in G hx
      exact mem_biUnion.mpr ⟨h,hh,mem_filter.mpr ⟨um,eq⟩⟩
  exact (pool_card G U U z).symm.trans (congrArg card eq)

lemma ratio_column (D : Frontier14.Data G U) (J : Joined G U) (hm : U.card = 20)
    (small : (∑ x ∈ U, short14 G U x) ≤ 2) (hz : z ∉ U)
    (three : (N G z).card = 10 → ((N G z ∩ U).card = 2 ∨ (N G z ∩ U).card = 3) →
      (active G U z).card ≤ 2*(N G z ∩ U).card + 2 + spill G U z + contacts G U z) :
    3*(active G U z).card + 11*(N G z ∩ U).card ≤
      12 + 5*((13-(N G z).card)*(N G z ∩ U).card) + 3*spill G U z +
        3*contacts G U z + 5*cross G U z + Q (N G z ∩ U).card := by
  have walk : 10*(N G z ∩ U).card + (active G U z).card ≤
      spill G U z + contacts G U z + 40 := by
    have h := Outside.Next.walk_strength G D.diam D.core hz
    rw [raw_eq G D J small z] at h
    unfold spill
    unfold over at h
    omega
  apply ratio (Nat.le_of_lt_succ (D.degree z)) (active_cap G D z) walk
    (contactsJoined G U z) _ _ _ three (joined_three G D J hm hz)
  · intro hd
    have emp := active_empty G D hd
    exact ⟨by omega,pressure13 G D J hz hd,full_excess G D J hz hd⟩
  · intro hd
    obtain ⟨a,b⟩ := pressure12 G D J hz hd
    exact ⟨active_one G D hd,a,b,live G D J hz hd⟩
  · intro hd
    have fzero : fees G U z = 0 := by
      apply sum_eq_zero
      intro u hu
      rw [joined_zero G J (active_sub G hu)]
      decide
    have w := Slope.weighted G D hd
    exact ⟨by omega,four_loss G D J hz hd⟩

end E151Next.Frontier14.Slope.Clean
#print axioms E151Next.Frontier14.Slope.Clean.ratio_column
