import High14LowerClear
import High14Upper74Three
namespace E151Next.Frontier14.Slope.Clear
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.Outside.Counting E151Next.Outside.Joint
open E151Next.Outside.Labels E151Next.Outside.Global
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z : Fin n}


open E151Next.NearFlow (bareCore cross spill rough)


/- Work simultaneously with the supports of sizes twenty-one and
twenty-two. The row estimate is sharp at one or two core neighbours. -/
set_option maxHeartbeats 1200000 in
private lemma ratio {d t s e m p : ℕ}
    (hi : d ≤ 13) (raw : s ≤ (14-d)*t) (walk : 10*t+s ≤ e+m+44) (mix : p ≤ m)
    (nine : d=9 → t=3 → 10*t+s ≤ e+m+43)
    (full : d=13 → s=0 ∧ 9*t ≤ 13+9*p+e)
    (near : d=12 → s ≤ 2 ∧ 18*t+2*s ≤ 50+16*p+3*e ∧
      (t=2 → p=0 → s ≤ e) ∧ (0<s → 9*t+s ≤ 24+8*p+e))
    (two : d=11 → s ≤ 4 ∧ (p=0 → e=0 → s ≤ 3))
    (three : d=10 → (t=2 ∨ t=3) → s ≤ 2*t+2) :
    3*s + 11*t ≤ 12 + 5*((13-d)*t) + 3*e + 3*m + 7*p + Q t := by
  by_cases big : 7 ≤ t
  · omega
  have q3 : t=3 → Q t=2 := by rintro rfl; decide
  have q4 : t=4 → Q t=6 := by rintro rfl; decide
  have q5 : t=5 → Q t=12 := by rintro rfl; decide
  have q6 : t=6 → Q t=20 := by rintro rfl; decide
  by_cases d4 : 4 ≤ 13-d
  · have l := Nat.mul_le_mul_right t d4
    rw [show 14-d = 13-d + 1 by omega,Nat.add_mul,one_mul] at raw
    by_cases exact9 : d=9 ∧ t=3
    · have := nine exact9.1 exact9.2
      omega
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
  · obtain ⟨cap,loss⟩ := two hd
    rw [hd] at raw ⊢
    by_cases ex : p=0 ∧ e=0
    · have := loss ex.1 ex.2
      omega
    omega
  · obtain ⟨cap,pr,pair,few⟩ := near hd
    rw [hd] at raw ⊢
    by_cases hit : t=2 ∧ p=0
    · have := pair hit.1 hit.2
      omega
    by_cases extra : p=0 <;> by_cases pos : 0<s
    · specialize few pos; omega
    · omega
    · specialize few pos;omega
    omega
  · obtain ⟨zero,pr⟩ := full hd
    rw [hd]
    by_cases enough : t ≤ p+1 <;> omega

private lemma pressure13 (D : Frontier14.Data G U) (J : Clear G U)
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
  rw [reserve_zero G J] at h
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



open TwoFibre

private lemma three_clear (D : Frontier14.Data G U) (J : Clear G U) (hz : z ∉ U)
    (hd : (N G z).card = 10) (ht : (N G z ∩ U).card = 2 ∨ (N G z ∩ U).card = 3) :
    (active G U z).card ≤ 2 * (N G z ∩ U).card + 2 := by
  let T := N G z ∩ U
  let A := active G U z
  let F := slot G A z
  have sub : A ⊆ U := active_sub G
  have data : Three14 G U A z :=
    ⟨D.fail,hz,sub,fun x hx y hy => J x (sub hx) y (sub hy),
      fun x hx y hy => J x (sub hx) y (mem_inter.mp hy).2,hd⟩
  have poolEq : A = T.biUnion F := by
    apply Subset.antisymm
    · intro u hu
      obtain ⟨um,h,ht,_,eq⟩ := active_in G hu
      exact mem_biUnion.mpr ⟨h,ht,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,(mem_sdiff.mp um).2⟩,eq⟩⟩
    intro u hu
    obtain ⟨k,_,uk⟩ := mem_biUnion.mp hu
    exact (mem_sdiff.mp (mem_filter.mp uk).1).1
  have apart : (T : Set (Fin n)).PairwiseDisjoint F :=
    fun _ _ _ _ hk => slots_apart G A z hk
  change A.card ≤ 2 * T.card + 2
  rw [poolEq,card_biUnion apart]
  by_cases ex : ∃ h ∈ T, (F h).card = 4
  · obtain ⟨h,hh,full⟩ := ex
    have tot := sum_le_sum (s := T.erase h) (f := fun k => (F k).card)
      (g := fun _ => 2) (fun k hk => four_three14 G data hh (mem_of_mem_erase hk)
        (mem_erase.mp hk).1.symm full)
    have tp := card_pos.mpr (show T.Nonempty from ⟨h,hh⟩)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hh] at tot
    rw [← add_sum_erase T _ hh]
    omega
  push Not at ex
  have small (k : Fin n) (hk : k ∈ T) : (F k).card ≤ 3 := by
    have le : (F k).card ≤ 14 - (N G z).card := slot_cap14 G D.fail (mem_inter.mp hk).1
    have ne := ex k hk
    omega
  rcases ht with two|three
  · have tot := sum_le_sum small
    rw [sum_const,smul_eq_mul] at tot
    change T.card = 2 at two
    omega
  change T.card = 3 at three
  by_contra! big
  have all (k : Fin n) (hk : k ∈ T) : (F k).card = 3 := by
    have tot := sum_le_sum (s := T.erase k) (f := fun i => (F i).card)
      (g := fun _ => 3) (fun i hi => small i (mem_of_mem_erase hi))
    rw [sum_const,smul_eq_mul,card_erase_of_mem hk] at tot
    rw [← add_sum_erase T _ hk] at big
    have := small k hk
    omega
  have split (h : Fin n) (hh : h ∈ T) (k : Fin n) (kk : k ∈ T) (hk : h ≠ k) :
      Complete G (F h) ↔ ¬ Complete G (F k) :=
    ⟨fun a b => two_complete G data hh kk hk (Subset.refl _) (Subset.refl _) (all h hh) (all k kk) a b,
      fun b => Classical.byContradiction fun a => two_incomplete G data hh kk hk (Subset.refl _) (Subset.refl _) a b⟩
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := card_eq_three.mp three
  have ha : a ∈ T := by simp [eq]
  have hb : b ∈ T := by simp [eq]
  have hc : c ∈ T := by simp [eq]
  have h1 := split a ha b hb ab
  have h2 := split a ha c hc ac
  have h3 := split b hb c hc bc
  tauto


theorem charge21 (D : Frontier14.Data G U) (J : Clear G U) (hm : U.card ≤ 22)
    (hz : z ∉ U) :
    3*(active G U z).card + 11*(N G z ∩ U).card ≤
      12 + 5*((13-(N G z).card)*(N G z ∩ U).card) + 3*spill G U z +
        3*contacts G U z + 7*cross G U z + Q (N G z ∩ U).card := by
  have inc : active G U z ⊆ pool G U U z := by
    intro x hx
    obtain ⟨m,h,hh,_,sl⟩ := Slope.active_in G hx
    exact mem_biUnion.mpr ⟨h,hh,mem_filter.mpr ⟨m,sl⟩⟩
  have walk : 10*(N G z ∩ U).card + (active G U z).card ≤
      spill G U z + contacts G U z + 44 := by
    have h := Outside.Next.walk_strength G D.diam D.core hz
    have le : (active G U z).card ≤ singlesAt G U U z :=
      (card_le_card inc).trans_eq (pool_card G U U z)
    unfold spill
    unfold over at h
    omega
  have nine (dd : (N G z).card = 9) (tt : (N G z ∩ U).card = 3) :
      10*(N G z ∩ U).card + (active G U z).card ≤
        spill G U z + contacts G U z + 43 := by
    have h := Outside.Next.walk_strength G D.diam D.core hz
    have le : (active G U z).card ≤ singlesAt G U U z :=
      (card_le_card inc).trans_eq (pool_card G U U z)
    have pos : 1 ≤ ∑ w ∈ N G z ∩ Uᶜ, (N G w ∩ U).card := by
      by_contra! low
      obtain ⟨v,vt⟩ := card_pos.mp (show 0 < (N G z ∩ U).card by omega)
      have sub : Disjoint (N G v ∩ U) (N G z ∩ Uᶜ) := Finset.disjoint_left.mpr
        fun _ a b => mem_compl.mp (mem_inter.mp b).2 (mem_inter.mp a).2
      have sz : 14 ≤ (N G v ∩ U ∪ N G z ∩ Uᶜ).card := by
        rw [card_union_of_disjoint sub]
        have := inner_eight G D.core (mem_inter.mp vt).2
        have := split_degree G U z
        omega
      obtain ⟨q,hq,sq⟩ := large_set G (d := 13) D.fail _ sz
      apply join G (neighbourhood G inter_subset_left) (neighbourhood G inter_subset_left)
        _ q hq sq
      intro x hx w hw xw
      have inc : (N G w ∩ U).card ≤ ∑ y ∈ N G z ∩ Uᶜ, (N G y ∩ U).card :=
        single_le_sum (f := fun y => (N G y ∩ U).card) (fun _ _ => Nat.zero_le _) hw
      have := card_pos.mpr (show (N G w ∩ U).Nonempty from
        ⟨x,mem_inter.mpr ⟨(memN G).mpr xw.symm,(mem_inter.mp hx).2⟩⟩)
      omega
    unfold spill
    unfold over at h
    omega
  apply ratio (Nat.le_of_lt_succ (D.degree z)) (active_cap G D z) walk
    (contactsJoined G U z) nine _ _ _ (three_clear G D J hz)
  · intro hd
    exact ⟨active_empty G D hd,pressure13 G D J hz hd⟩
  · intro hd
    refine ⟨active_one G D hd,?_,live21 G D J hz hd,?_⟩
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
    have fzero : fees G U z = 0 := by
      apply sum_eq_zero
      intro u hu
      rw [zero G J (active_sub G hu)]
      decide
    have w := Slope.weighted G D hd
    refine ⟨by omega,?_⟩
    intro cp sp
    exact (card_le_card inc).trans (Thin.thin_four G D hz hd (Subset.refl U) J
      (fun _ m => J _ (mem_inter.mp m).2) cp sp)

end E151Next.Frontier14.Slope.Clear
#print axioms E151Next.Frontier14.Slope.Clear.charge21
