import High14BranchFork

namespace E151Next.Frontier14.Slope
open E151Next.NearFlow (bareCore spill cross)
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.Outside.Counting E151Next.Outside.Global
open E151Next.Outside.Joint
open scoped Classical

variable {n d : ℕ} (G : SimpleGraph (Fin n)) {U S : Finset (Fin n)} {z : Fin n}

open E151Next.Outside.JointColumns
open E151Next.Outside.Flexible14 (prize)
open E151Next.NearFlow.Press22 (spokes spokes_ind spokes_link)

open Slope26
namespace TwoHub
variable {a b : Fin n}


variable {h k : Fin n}

noncomputable def hits (U : Finset (Fin n)) (z a h k : Fin n) :=
  (liveRows G U z).filter (good G a h k)

lemma need7 (D : Frontier14.Data G U) (hz : z ∉ U) (hd : (N G z).card = 12)
    (ht : (N G z ∩ U).card = 3) (p : cross G U z = 0)
    (fr : (freed G U z).card = 2) (af : a ∈ freed G U z)
    (sep : ¬ G.Adj h k) (uniq : ∀ v ∈ N G z, G.Adj a v → v = h ∨ v = k) :
    11 ≤ (hits G U z a h k).card + rough26 G U z + spill G U z := by
  have rev := live_degree G D.fail (U := sites G U z)
    (fun m => hz (site_core G m)) (S := columns G U z) sdiff_subset (discardable G U z)
    hd (mem_inter.mp af).2 (site_out G (mem_inter.mp af).1) sep uniq
  have eq : sites G U z \ N G z = sites G U z := by
    ext x
    exact mem_sdiff.trans ⟨fun h => h.1,fun h => ⟨h,site_out G h⟩⟩
  rw [eq] at rev
  have sc := columns_card G U z
  have lc : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card := labels_card G U z
  have cost := card_sdiff_add_card_inter (sites G U z) (freeSet G z)
  unfold freed at fr
  have h := NearFlow.active_pressure G (z := z) D.core
    (allowance := (columns G U z).card + (hits G U z a h k).card + 4)
    (by unfold hits liveRows; omega)
  unfold rough26
  omega

lemma fill (D : Data G U) (hn : n = 74) (hm : U.card ≤ 24) (hz : z ∉ U)
    (hd : (N G z).card = 12) (ht : (N G z ∩ U).card = 3) (p : cross G U z = 0)
    (fr : (freed G U z).card = 2) (af : a ∈ freed G U z)
    (bf : b ∈ freed G U z) (ab : a ≠ b)
    (bill : rough26 G U z + spill G U z ≤ 4) (big : 2 ≤ (touched G U z a).card)
    (sep : ¬ G.Adj h k) (uniq : ∀ v ∈ N G z, G.Adj a v → v = h ∨ v = k) :
    ∀ x ∈ N G a ∩ U, x = h ∨ x = k ∨ x = b ∨ x ∈ hits G U z a h k := by
  obtain ⟨inc,ne⟩ := add_free G D hd af bf ab
  have sub : hits G U z a h k ⊆ N G a ∩ U := by
    intro x hx
    obtain ⟨xl,ax⟩ := mem_filter.mp hx
    exact mem_inter.mpr ⟨(memN G).mpr (adj G ax),site_core G (mem_sdiff.mp xl).1⟩
  have dis : Disjoint (hits G U z a h k) (insert b (touched G U z a)) := by
    apply Finset.disjoint_left.mpr
    intro x xs xi
    have m := mem_sdiff.mp (mem_filter.mp xs).1
    rcases mem_insert.mp xi with rfl|xr
    · exact m.2 (mem_inter.mp bf).2
    exact site_out G m.1 ((memN G).mpr (mem_filter.mp xr).2)
  have size := need7 G D hz hd ht p fr af sep uniq
  have lim := ten G D hn (by omega) (site_core G (mem_inter.mp af).1)
  have eq := eq_of_subset_of_card_le (union_subset sub inc) (by
    rw [card_union_of_disjoint dis,card_insert_of_notMem ne]; omega)
  intro x hx
  rw [← eq,mem_union,mem_insert] at hx
  rcases hx with win|rfl|aux
  · exact .inr (.inr (.inr win))
  · exact .inr (.inr (.inl rfl))
  obtain ⟨mem,zx⟩ := mem_filter.mp aux
  exact (uniq x ((memN G).mpr zx) ((memN G).mp (mem_inter.mp mem).1)).imp_right Or.inl

lemma unique_spill (e : spill G U z ≤ 1) {x y : Fin n}
    (xs : x ∈ sites G U z) (ys : y ∈ sites G U z)
    (cx : 3 ≤ c G z x) (cy : 3 ≤ c G z y) : x = y := by
  by_contra ne
  have sub : ({x,y} : Finset (Fin n)) ⊆ U \ N G z :=
    insert_subset (mem_sdiff.mp xs).1 (singleton_subset_iff.mpr (mem_sdiff.mp ys).1)
  have v : (∑ u ∈ ({x,y} : Finset (Fin n)), (c G u z - 2)) ≤ spill G U z :=
    sum_le_sum_of_subset sub
  rw [sum_pair ne,cc G x z,cc G y z] at v
  omega

private lemma kept (cover : ∀ w ∈ N G z, w ∉ S → Discardable G U z w)
    {u : Fin n} (hu : u ∈ U) {q : Finset (Fin n)}
    (hq : G.IsBigMaximalClique q) (sub : q ⊆ insert u (N G z)) :
    u ∈ q ∧ ∀ w ∈ q, w ≠ u → w ∈ S ∧ G.Adj u w := by
  have uq : u ∈ q := by
    obtain ⟨w,wq,nzw⟩ := escapes_neighbor G z q hq
    rcases mem_insert.mp (sub wq) with h|h
    · exact h ▸ wq
    exact (nzw ((memN G).mp h)).elim
  refine ⟨uq,?_⟩
  intro w wq wu
  have uw := hq.1.1 uq wq wu.symm
  refine ⟨?_,uw⟩
  by_contra no
  obtain ⟨bare,notBare⟩ := cover w ((mem_insert.mp (sub wq)).resolve_left wu) no
  apply notBare u hu
  refine ⟨uw,?_⟩
  intro x ux wx
  obtain ⟨a,aq,nxa⟩ := escapes_neighbor G x q hq
  have au : a ≠ u := by rintro rfl; exact nxa ux.symm
  have aw : a ≠ w := by rintro rfl; exact nxa wx.symm
  have za := (memN G).mp ((mem_insert.mp (sub aq)).resolve_left au)
  exact bare.2 a za (hq.1.1 wq aq aw.symm)

private lemma witness (cover : ∀ w ∈ N G z, w ∉ S → Discardable G U z w)
    {u : Fin n} (hu : u ∈ U) {q : Finset (Fin n)}
    (hq : G.IsBigMaximalClique q) (sub : q ⊆ insert u (N G z)) :
    ∃ w ∈ q, w ∈ S.filter (G.Adj u) := by
  obtain ⟨uq,active⟩ := kept G cover hu hq sub
  have ne : (q.erase u).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem uq]
    have := hq.2
    omega
  obtain ⟨w,hw⟩ := ne
  obtain ⟨wu,wq⟩ := mem_erase.mp hw
  exact ⟨w,wq,mem_filter.mpr (active w wq wu)⟩

private lemma live {u : Fin n} (hz : z ∉ U)
    (hu : u ∈ ((U \ N G z) \ freeSet G z)) :
    ∃ q, G.IsBigMaximalClique q ∧ q ⊆ insert u (N G z) := by
  obtain ⟨hs,nf⟩ := mem_sdiff.mp hu
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hs
  have ho : u ∈ outer G z := mem_filter.mpr
    ⟨mem_univ _,fun h => hz (h ▸ hu),
      fun adj => hn ((memN G).mpr adj)⟩
  exact not_not.mp (fun e => nf (mem_filter.mpr ⟨ho,e⟩))


lemma excess (hz : z ∉ U) {x : Fin n} (liveX : x ∈ liveRows G U z)
    (hh : h ∈ bareLabels G U z) (kk : k ∈ bareLabels G U z) (hk : h ≠ k)
    (hx : G.Adj h x) (kx : G.Adj k x) : 3 ≤ c G z x := by
  obtain ⟨xs,nf⟩ := mem_sdiff.mp liveX
  obtain ⟨q,hq,sq⟩ := live G (U := sites G U z) (z := z)
    (fun h => hz (site_core G h)) (u := x) (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨xs,site_out G xs⟩,nf⟩)
  obtain ⟨w,_,ww⟩ := witness G (discardable G U z) xs hq sq
  obtain ⟨wn,xw⟩ := mem_filter.mp ww
  have wh : w ≠ h := fun e => (mem_sdiff.mp wn).2 (e.symm ▸ hh)
  have wk : w ≠ k := fun e => (mem_sdiff.mp wn).2 (e.symm ▸ kk)
  have inc : ({w,h,k} : Finset (Fin n)) ⊆ (N G z).filter (G.Adj x) :=
    insert_subset (mem_filter.mpr ⟨(mem_sdiff.mp wn).1,xw⟩)
      (insert_subset (mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hh).1).1,hx.symm⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp kk).1).1,kx.symm⟩)))
  have v := card_le_card inc
  simpa [wh,wk,hk,c] using v

end TwoHub
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.TwoHub.excess
#print axioms E151Next.Frontier14.Slope.TwoHub.fill
