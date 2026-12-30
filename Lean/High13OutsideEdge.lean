import High13OutsideSlope
import High13OutsideEight
import High13Swap61Defs

namespace E151Next.NearFlow
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.Outside.Counting E151Next.Outside.Global
open E151Next.Outside.Labels E151Next.Outside.JointColumns
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z : Fin n}

private lemma link_clean {h y : Fin n} (hy : y ∈ links G U h) : ¬ Bare G y h := by
  obtain ⟨v,hv,yv⟩ := (mem_filter.mp hy).2
  exact fun b => b.2 v yv (mem_filter.mp hv).2

/-- When the two free rows a,b have the same label h, an additional
row y with a bare h-edge cannot have a single other clean witness k.
Otherwise replacing h with a,b,y produces a safe set of size 13. -/
private lemma hidden (D : Data G U) (hd : (N G z).card = 11)
    {a b h k y : Fin n} (hn : h ∈ N G z) (kt : k ∈ N G z ∩ U) (hk : h ≠ k)
    (ax : a ∈ slot G U z h) (bx : b ∈ slot G U z h) (ab : a ≠ b)
    (out : ∀ v ∈ N G z ∩ U, Bare G z v)
    (yk : y ∈ links G U k) (cap : c G z y ≤ 2) : ¬ Bare G y h := by
  intro bare
  let R := (N G z).erase h
  let P : Finset (Fin n) := {a,b}
  have yu := links_core G U k yk
  have ky := (memN G).mp (links_sub G U k yk)
  have yn : y ∉ N G z := fun e => (out k kt).2 y ((memN G).mp e) ky
  have witness : (N G z).filter (G.Adj y) = {h,k} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨hn,bare.1⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_inter.mp kt).1,ky.symm⟩))) ?_
    simpa [hk,c] using cap
  have only {x : Fin n} (xr : x ∈ R) (yx : G.Adj y x) : x = k := by
    have hx := mem_filter.mpr ⟨mem_of_mem_erase xr,yx⟩
    rw [witness,mem_insert,mem_singleton] at hx
    exact hx.resolve_left (mem_erase.mp xr).1
  have bl : Block G U R {y} := by
    refine ⟨singleton_subset_iff.mpr yu,?_,?_,?_,?_,neighbourhood G (erase_subset _ _)⟩
    · intro u hu x hx br
      obtain rfl := mem_singleton.mp hu
      have eq := only (mem_inter.mp hx).1 br.1
      exact link_clean G yk (eq ▸ br)
    · intro x hx v hv xv
      exact (out x (mem_inter.mpr ⟨mem_of_mem_erase (mem_inter.mp hx).1,
        (mem_inter.mp hx).2⟩)).2 v ((memN G).mp (mem_of_mem_erase (mem_inter.mp hv).1)) xv
    · intro x hx v hv xv
      exact xv.ne ((mem_singleton.mp hx).trans (mem_singleton.mp hv).symm)
    intro x hx v hv xv
    obtain rfl := mem_singleton.mp hx
    exact (only hv xv).symm ▸ (mem_inter.mp kt).2
  have both {x : Fin n} (hx : x ∈ P) : x ∈ slot G U z h := by
    rcases mem_insert.mp hx with e|e
    · exact e.symm ▸ ax
    exact (mem_singleton.mp e).symm ▸ bx
  have safe : Safe G (P ∪ ({y} ∪ R)) := by
    apply Outside.join G (neighbourhood G (x := h)
      (fun _ hx => (memN G).mpr (slot_adj G (both hx)).symm)) (block_safe G bl)
    intro x hx v hv xv
    rcases mem_union.mp hv with e|r
    · obtain rfl := mem_singleton.mp e
      exact bare.2 x xv.symm (slot_adj G (both hx)).symm
    exact (mem_erase.mp r).1 (slot_own G (both hx) (mem_of_mem_erase r) xv)
  have dis : Disjoint P ({y} ∪ R) := by
    apply Finset.disjoint_left.mpr
    intro x hx v
    rcases mem_union.mp v with e|r
    · obtain rfl := mem_singleton.mp e
      exact hk (slot_own G (both hx) (mem_inter.mp kt).1 ky.symm).symm
    exact (mem_sdiff.mp (mem_filter.mp (both hx)).1).2 (mem_of_mem_erase r)
  have dj : Disjoint ({y} : Finset (Fin n)) R :=
    disjoint_singleton_left.mpr (fun e => yn (mem_of_mem_erase e))
  have big : 13 ≤ (P ∪ ({y} ∪ R)).card := by
    rw [card_union_of_disjoint dis,card_union_of_disjoint dj,card_singleton]
    simp [P,ab,R,card_erase_of_mem hn,hd]
  obtain ⟨q,hq,inc⟩ := large_set G (d := 12) D.fail _ big
  exact safe q hq inc

private lemma cheap_pair {A : Finset (Fin n)} (sz : A.card = 2)
    (cost : (∑ u ∈ A, alpha61 G U u) < 4) :
    ∃ a b, a ≠ b ∧ a ∈ A ∧ b ∈ A ∧ bareCore G U a ≤ 2 ∧ bareCore G U b = 0 := by
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp sz
  rw [eq,sum_pair ab] at cost
  unfold alpha61 at cost
  by_cases low : bareCore G U b = 0
  · exact ⟨a,b,ab,by simp [eq],by simp [eq],by split_ifs at cost <;> omega,low⟩
  refine ⟨b,a,ab.symm,by simp [eq],by simp [eq],?_⟩
  split_ifs at cost <;> constructor <;> omega

lemma critical_pair (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 11)
    (ht : (N G z ∩ U).card = 2) (ha : (active G U z).card = 2)
    (e : spill G U z = 0) (p : cross G U z = 0)
    (m : (∑ x ∈ N G z ∩ U, mass G U x) < 2)
    (cost : (∑ u ∈ active G U z, alpha61 G U u) < 4) : False := by
  have out (v : Fin n) (hv : v ∈ N G z ∩ U) : Bare G z v := by
    by_contra no
    have pos : 0 < cross G U z := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,no⟩⟩
    omega
  have cap (x : Fin n) (hx : x ∈ U \ N G z) : c G z x ≤ 2 := by
    have le : c G x z - 2 ≤ spill G U z := single_le_sum (f := fun u => c G u z - 2)
      (fun _ _ => Nat.zero_le _) hx
    rw [cc G x z] at le
    omega
  obtain ⟨a,b,ab,aa,ba,ac,bc⟩ := cheap_pair G ha cost
  have clean (y : Fin n) (hy : y ∈ U) : ¬ Bare G b y := by
    intro br
    have pos : 0 < bareCore G U b := card_pos.mpr
      ⟨y,mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr br.1,hy⟩,br⟩⟩
    omega
  obtain ⟨am,h,hh,_,ax⟩ := active_in G aa
  obtain ⟨bm,j,hj,_,bx⟩ := active_in G ba
  have aslot : a ∈ slot G U z h := mem_filter.mpr ⟨am,ax⟩
  have bslot : b ∈ slot G U z j := mem_filter.mpr ⟨bm,bx⟩
  have same : h = j := by
    have af := slot_free_local G hz (active_sub G) (fun _ h => active_clean G h) hh
      (mem_filter.mpr ⟨mem_sdiff.mpr ⟨aa,(mem_sdiff.mp am).2⟩,ax⟩)
    have bf := slot_free_local G hz (active_sub G) (fun _ h => active_clean G h) hj
      (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ba,(mem_sdiff.mp bm).2⟩,bx⟩)
    obtain ⟨q,hq,inc,aq,bq⟩ := free_clique G (d := 11) D.fail hd af bf ab
    obtain ⟨u,uq,ua,ub⟩ := extra_vertex G hq aq bq ab
      (fun br => clean a (mem_sdiff.mp am).1 (bare_reverse G br))
    have un := (mem_insert.mp ((mem_insert.mp (inc uq)).resolve_left ua)).resolve_left ub
    exact (slot_own G aslot un (hq.1.1 aq uq ua.symm)).symm.trans
      (slot_own G bslot un (hq.1.1 bq uq ub.symm))
  subst j
  have pos : 0 < ((N G z ∩ U).erase h).card := by rw [card_erase_of_mem hh]; omega
  obtain ⟨k,ke⟩ := card_pos.mp pos
  obtain ⟨kh,kt⟩ := mem_erase.mp ke
  have pair : N G z ∩ U = {h,k} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset hh (singleton_subset_iff.mpr kt)) ?_
    simp [kh.symm,ht]
  have ksmall : bareCore G U k ≤ 1 := by
    have lim := single_le_sum (f := mass G U) (fun _ _ => Nat.zero_le _) kt
    have lt := lim.trans_lt m
    unfold mass at lt
    split at lt <;> omega
  let W := U.filter (fun y => ∀ v ∈ N G z ∩ U, ¬ Bare G y v)
  have wu : W ⊆ U := filter_subset _ _
  have pairW : N G z ∩ W = N G z ∩ U := by
    refine Finset.Subset.antisymm (inter_subset_inter (Subset.refl _) wu) ?_
    intro x hx
    refine mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_filter.mpr ⟨(mem_inter.mp hx).2,?_⟩⟩
    intro v hv br
    exact (out x hx).2 v ((memN G).mp (mem_inter.mp hv).1) br.1
  have first : 7 ≤ (N G h ∩ W).card := by
    have sub : links G U h ⊆ (N G h ∩ W) ∪ ((N G k ∩ U).filter (Bare G k)) := by
      intro y hy
      have yu := links_core G U h hy
      by_cases br : Bare G y k
      · exact mem_union_right _ (mem_filter.mpr
          ⟨mem_inter.mpr ⟨(memN G).mpr br.1.symm,yu⟩,bare_reverse G br⟩)
      refine mem_union_left _ (mem_inter.mpr
        ⟨links_sub G U h hy,mem_filter.mpr ⟨yu,?_⟩⟩)
      intro v hv
      rw [pair,mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl
      · exact link_clean G hy
      exact br
    have le := (D.core.eight h (mem_inter.mp hh).2).trans
      ((card_le_card sub).trans (card_union_le _ _))
    unfold bareCore at ksmall
    omega
  have second : 8 ≤ (N G k ∩ W).card := by
    refine (D.core.eight k (mem_inter.mp kt).2).trans (card_le_card ?_)
    intro y hy
    have yu := links_core G U k hy
    have yn : y ∉ N G z := fun yn => (out k kt).2 y ((memN G).mp yn)
      ((memN G).mp (links_sub G U k hy))
    refine mem_inter.mpr ⟨links_sub G U k hy,mem_filter.mpr ⟨yu,?_⟩⟩
    intro v hv
    rw [pair,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact hidden G D hd (mem_inter.mp hh).1 kt kh.symm aslot bslot ab out hy
        (cap y (mem_sdiff.mpr ⟨yu,yn⟩))
    exact link_clean G hy
  refine EightColumns.Setup.impossible (G := G) (U := W) (z := z)
    (h := h) (k := k) (a := a) (b := b)
    ⟨D.fail,fun zw => hz (wu zw),?_,?_,fun y hy => clean y (wu hy),hd,pairW.trans pair,
      kh.symm,first,second,?_,?_,?_,ab,?_⟩
  · intro x hx y hy
    exact (mem_filter.mp hx).2 y (pairW ▸ hy)
  · exact (card_le_card (filter_subset_filter _ (inter_subset_inter (Subset.refl _) wu))).trans ac
  · intro v hv
    exact out v (pairW ▸ hv)
  · exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨(mem_sdiff.mp am).1,active_clean G aa⟩,(mem_sdiff.mp am).2⟩,ax⟩
  · exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨(mem_sdiff.mp bm).1,active_clean G ba⟩,(mem_sdiff.mp bm).2⟩,bx⟩
  intro x hx
  exact cap x (mem_sdiff.mpr ⟨wu (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩)

/-- The one-deficit column estimate with a charge for vertices
that have bare edges in the core. -/
theorem active_one61 (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 11) :
    4*(active G U z).card + 12*(N G z ∩ U).card ≤
      12 + 8*(N G z ∩ U).card + 4*spill G U z + 12*cross G U z +
      2*(∑ x ∈ N G z ∩ U, mass G U x) + (∑ u ∈ active G U z, alpha61 G U u) := by
  by_cases many : 3 ≤ (bareLabels G U z).card
  · exact (active_many61 G D hz hd many).trans (Nat.le_add_right _ _)
  have lc : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card :=
    labels_card G U z
  have hi := active_one G D hz hd
  by_contra! small
  exact critical_pair G D hz hd (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)

end E151Next.NearFlow
#print axioms E151Next.NearFlow.active_one61
