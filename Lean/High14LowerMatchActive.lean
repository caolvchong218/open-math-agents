import High14LowerMatchPay
import High14LowerThin
namespace E151Next.Frontier14.Slope.Patch
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.Outside.Labels
open E151Next.NearFlow (bareCore rough spill cross)
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U S : Finset (Fin n)} {z : Fin n}

private theorem bare_greedy_price (price : ℕ → ℕ) (budget : ℕ) 
    (charge : ∀ b : ℕ, (b+1)*(price b) ≤ budget) (U : Finset (Fin n)) (k : ℕ) (sub : S ⊆ U)
    (limit : ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, ¬ Bare G x y) → T.card ≤ k) :
    (∑ x ∈ S, (price (bareCore G U x))) ≤ budget * k := by
  induction k generalizing S with
  | zero =>
    rcases S.eq_empty_or_nonempty with e|⟨x,hx⟩
    · simp [e]
    have h := limit {x} (singleton_subset_iff.mpr hx) (by
      intro u hu v hv b
      exact b.1.ne ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm))
    simp at h
  | succ k ih =>
    rcases S.eq_empty_or_nonempty with e|ne
    · simp [e]
    obtain ⟨x,hx,hi⟩ := exists_max_image S (fun x => price (bareCore G U x)) ne
    let R := insert x (S.filter (Bare G x))
    have xr : x ∈ R := mem_insert_self _ _
    have rs : R ⊆ S := insert_subset hx (filter_subset _ _)
    have sz : R.card ≤ bareCore G U x + 1 := by
      refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_le_card ?_) _)
      intro y hy
      obtain ⟨ys,b⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr b.1,sub ys⟩,b⟩
    have total : (∑ y ∈ R, (price (bareCore G U y))) ≤ budget := by
      calc
        _ ≤ ∑ _y ∈ R, (price (bareCore G U x)) := sum_le_sum (fun y hy => hi y (rs hy))
        _ = R.card * (price (bareCore G U x)) := by rw [sum_const,smul_eq_mul]
        _ ≤ _ := (Nat.mul_le_mul_right _ sz).trans (charge (bareCore G U x))
    have smaller : (∑ y ∈ S \ R, (price (bareCore G U y))) ≤ budget*k := by
      apply ih (sdiff_subset.trans sub)
      intro T ts ind
      have xn : x ∉ T := fun h => (mem_sdiff.mp (ts h)).2 xr
      have no {y : Fin n} (hy : y ∈ T) : ¬ Bare G x y := by
        intro br
        obtain ⟨ys,yr⟩ := mem_sdiff.mp (ts hy)
        exact yr (mem_insert_of_mem (mem_filter.mpr ⟨ys,br⟩))
      have h := limit (insert x T) (insert_subset hx (ts.trans sdiff_subset)) (by
        intro u hu v hv b
        rcases mem_insert.mp hu with rfl|ut <;> rcases mem_insert.mp hv with rfl|vt
        · exact b.1.ne rfl
        · exact no vt b
        · exact no ut (bare_reverse G b)
        exact ind u ut v vt b)
      rw [card_insert_of_notMem xn] at h
      omega
    have eq := sum_sdiff (f := fun y => price (bareCore G U y)) rs
    rw [Nat.mul_succ]
    omega




private lemma adjusted (k : ℕ)
    (lim : ∀ T ⊆ active G U z, (∀ x ∈ T, ∀ y ∈ T, ¬ Bare G x y) → T.card ≤ k) :
    2*(active G U z).card ≤ 2*k + duty G U z := by
  have close (b : ℕ) : (b+1)*(2-b) ≤ 2 := by
    by_cases sm : b ≤ 1
    · interval_cases b <;> decide
    rw [show 2-b=0 by omega,mul_zero]
    omega
  have w := bare_greedy_price G (fun b => 2-b) 2 close U k (active_sub G) lim
  have h := sum_le_sum (s := active G U z) (f := fun _ => (2 : ℕ))
    (g := fun x => (2 - bareCore G U x) + bareCore G U x) (fun x _ => by omega)
  rw [sum_const,smul_eq_mul,sum_add_distrib] at h
  unfold duty
  omega

lemma eleven (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 11) :
    2*(active G U z).card ≤ 8 + duty G U z := by
  apply adjusted G 4
  intro T ts ind
  have b := card_le_card (into_pool G ts)
  rw [pool_card] at b
  exact b.trans (singles_two_local14 G D.fail hz (ts.trans (active_sub G)) ind
      (fun _ h => active_clean G (ts h)) hd)

private lemma clean_sum (h : ∑ x ∈ S, bareCore G U x = 0) :
    ∀ x ∈ S, ∀ y ∈ U, ¬ Bare G x y := by
  intro x hx y hy br
  have a : 0 < bareCore G U x :=
    card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr br.1,hy⟩,br⟩⟩
  have b := single_le_sum (f := bareCore G U) (fun _ _ => Nat.zero_le _) hx
  omega

lemma thin (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 11)
    (p : cross G U z = 0) (e : spill G U z = 0)
    (a : duty G U z = 0) (r : rough G U z = 0) :
    (active G U z).card ≤ 3 := by
  exact (card_le_card (into_pool G (Subset.refl _))).trans
    (Thin.thin_four G D hz hd (active_sub G) (clean_sum G a) (clean_sum G r) p e)

private lemma triple (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 11)
    {h k : Fin n} (hh : h ∈ N G z ∩ U) (kk : k ∈ N G z ∩ U) (hk : h ≠ k)
    (hs : (slot G (active G U z) z h).card = 3)
    (ks : 2 ≤ (slot G (active G U z) z k).card) : 3 ≤ duty G U z := by
  obtain ⟨b,c,bk,ck,bc⟩ := one_lt_card_iff.mp ks
  obtain ⟨a,ah,ba⟩ := Thin.not_three_plus_one G D hz hd hh kk hk hs bk
  obtain ⟨w,wh,cw⟩ := Thin.not_three_plus_one G D hz hd hh kk hk hs ck
  have mem {x i : Fin n} (hx : x ∈ slot G (active G U z) z i) : x ∈ active G U z :=
    (mem_sdiff.mp (mem_filter.mp hx).1).1
  have inc : ({a,b,c} : Finset (Fin n)) ⊆ active G U z :=
    insert_subset (mem ah) (insert_subset (mem bk) (singleton_subset_iff.mpr (mem ck)))
  have pos {x y : Fin n} (hy : y ∈ active G U z) (br : Bare G x y) : 1 ≤ bareCore G U x :=
    card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr br.1,active_sub G hy⟩,br⟩⟩
  have ap := pos (mem bk) (bare_reverse G ba)
  have bp := pos (mem ah) ba
  have cp := pos (mem wh) cw
  have ac : a ≠ c := fun eq => Finset.disjoint_left.mp (slots_apart G (active G U z) z hk) ah (eq.symm ▸ ck)
  have ab := ba.1.ne.symm
  have cnt := sum_le_sum_of_subset (f := bareCore G U) inc
  rw [sum_insert (by simp [ab,ac]),sum_insert (by simp [bc]),sum_singleton] at cnt
  unfold duty
  omega

lemma five (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 11)
    (ht : (N G z ∩ U).card = 2) (hs : (active G U z).card = 5) : 3 ≤ duty G U z := by
  obtain ⟨h,k,hk,e⟩ := card_eq_two.mp ht
  have hh : h ∈ N G z ∩ U := by simp [e]
  have kk : k ∈ N G z ∩ U := by simp [e]
  let F := slot G (active G U z) z
  have cap (x : Fin n) (hx : x ∈ N G z ∩ U) : (F x).card ≤ 3 := by
    have r : (F x).card ≤ 14-(N G z).card := slot_cap14 G D.fail (mem_inter.mp hx).1
    omega
  have sub : active G U z ⊆ (N G z ∩ U).biUnion F := into_pool G (Subset.refl _)
  rw [e,biUnion_insert,singleton_biUnion] at sub
  have tot := (card_le_card sub).trans (card_union_le _ _)
  have h1 := cap h hh
  have h2 := cap k kk
  by_cases h3 : (F h).card = 3
  · exact triple G D hz hd hh kk hk h3 (show 2 ≤ (F k).card by omega)
  exact triple G D hz hd kk hh hk.symm (show (F k).card = 3 by omega)
    (show 2 ≤ (F h).card by omega)

open TwoFibre

lemma ten (D : Frontier14.Data G U) (hz : z ∉ U)
    (hd : (N G z).card = 10) (ht : (N G z ∩ U).card = 2 ∨ (N G z ∩ U).card = 3) :
    2*(active G U z).card ≤ 2 * (2 * (N G z ∩ U).card + 2) + duty G U z := by
  apply adjusted G (2 * (N G z ∩ U).card + 2)
  intro A ts ind
  let T := N G z ∩ U
  let F := slot G A z
  have sub : A ⊆ U := ts.trans (active_sub G)
  have data : Three14 G U A z :=
    ⟨D.fail,hz,sub,ind,fun _ hx => active_clean G (ts hx),hd⟩
  have poolEq : A = T.biUnion F := by
    apply Subset.antisymm
    · intro u hu
      obtain ⟨um,h,ht,_,eq⟩ := active_in G (ts hu)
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



end E151Next.Frontier14.Slope.Patch
#print axioms E151Next.Frontier14.Slope.Patch.eleven
#print axioms E151Next.Frontier14.Slope.Patch.thin
#print axioms E151Next.Frontier14.Slope.Patch.five
#print axioms E151Next.Frontier14.Slope.Patch.ten
