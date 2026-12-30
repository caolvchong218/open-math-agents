import High14BranchDegree
import High14BranchFlat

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
namespace Corners24
variable {T : Finset (Fin n)}

private lemma link_plus (U : Finset (Fin n)) (x : Fin n) :
    (links G U x).card + bareCore G U x ≤ (N G x ∩ U).card := by
  have dis : Disjoint (links G U x) ((N G x ∩ U).filter (Bare G x)) := by
    apply Finset.disjoint_left.mpr
    intro v vl vb
    obtain ⟨w,hw,vw⟩ := (mem_filter.mp vl).2
    exact (mem_filter.mp vb).2.2 w (mem_filter.mp hw).2 vw
  have sub : links G U x ⊆ N G x ∩ U :=
    fun _ h => mem_inter.mpr ⟨links_sub G U x h,links_core G U x h⟩
  have h := card_le_card (union_subset sub (filter_subset (Bare G x) _))
  rw [card_union_of_disjoint dis] at h
  exact h


private lemma kept (cover : ∀ w ∈ N G z, w ∉ S → Discardable G T z w)
    {u : Fin n} (hu : u ∈ T) {q : Finset (Fin n)}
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

private lemma witness (cover : ∀ w ∈ N G z, w ∉ S → Discardable G T z w)
    {u : Fin n} (hu : u ∈ T) {q : Finset (Fin n)}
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

private lemma live {u : Fin n} (hz : z ∉ T)
    (hu : u ∈ ((T \ N G z) \ freeSet G z)) :
    ∃ q, G.IsBigMaximalClique q ∧ q ⊆ insert u (N G z) := by
  obtain ⟨hs,nf⟩ := mem_sdiff.mp hu
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hs
  have ho : u ∈ outer G z := mem_filter.mpr
    ⟨mem_univ _,fun h => hz (h ▸ hu),
      fun adj => hn ((memN G).mpr adj)⟩
  exact not_not.mp (fun e => nf (mem_filter.mpr ⟨ho,e⟩))


theorem scarce (D : Frontier14.Data G U) (hz : z ∉ U)
    (ht : (N G z ∩ U).card = 3) (p : cross G U z = 0) :
    ((freed G U z).filter (fun x => ¬ relay G U z x)).card + 27 ≤
      U.card + (freed G U z).card + spill G U z := by
  let A := U \ N G z
  let C := bareLabels G U z
  let O := omitted G U z
  let S := columns G U z
  let B := ∑ x ∈ C, bareCore G U x
  have cn : C ⊆ N G z := (filter_subset _ _).trans inter_subset_left
  have ct : C ⊆ N G z ∩ U := filter_subset _ _
  have low (x : Fin n) (hx : x ∈ C) : (links G U x).card + bareCore G U x ≤ (A.filter (G.Adj x)).card := by
    refine (link_plus G U x).trans (card_le_card ?_)
    intro u hu
    obtain ⟨xu,uU⟩ := mem_inter.mp hu
    have ux := (memN G).mp xu
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨uU,fun h =>
      (mem_filter.mp hx).2.2 u ((memN G).mp h) ux⟩,ux⟩
  have lows := sum_le_sum (s := C) low
  rw [sum_add_distrib] at lows
  have sizeD : O.card ≤ B := card_biUnion_le
  have inc : (A ∩ O).card ≤ O.card := card_le_card inter_subset_right
  have size : (sites G U z).card + (A ∩ O).card = A.card :=
    card_sdiff_add_card_inter A O

  let F := freed G U z
  let L := liveRows G U z
  let Y := F.filter (fun x => ¬ relay G U z x)
  have fA : F ⊆ A := inter_subset_left.trans sdiff_subset
  have le : L ⊆ A := sdiff_subset.trans sdiff_subset
  have lc : C.card + cross G U z = (N G z ∩ U).card := labels_card G U z
  have charge (u : Fin n) (hu : u ∈ L) : 1 ≤ (S.filter (G.Adj u)).card := by
    obtain ⟨su,nf⟩ := mem_sdiff.mp hu
    obtain ⟨q,hq,sq⟩ := live G (T := sites G U z) (z := z) (fun m => hz (site_core G m)) (u := u)
      (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨su,site_out G su⟩,nf⟩)
    obtain ⟨w,_,hw⟩ := witness G (discardable G U z) su hq sq
    exact card_pos.mpr ⟨w,hw⟩
  have fee : L.card ≤ ∑ u ∈ A, if u ∈ L then (S.filter (G.Adj u)).card else 0 := by
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr le]
    simpa using sum_le_sum (s := L) charge
  have all (u : Fin n) (ua : u ∈ A) :
      (C.filter (G.Adj u)).card + (if u ∈ L then (S.filter (G.Adj u)).card else 0) +
        (if u ∈ Y then 1 else 0) ≤ 2 + (c G u z - 2) := by
    have sym := cc G u z
    have col : (C.filter (G.Adj u)).card + (S.filter (G.Adj u)).card = c G z u := by
      unfold c
      simp only [card_filter]
      rw [add_comm]
      exact sum_sdiff cn
    by_cases mem : u ∈ Y
    · obtain ⟨uf,miss⟩ := mem_filter.mp mem
      have out : u ∉ L := fun ul => (mem_sdiff.mp ul).2 (mem_inter.mp uf).2
      have bound : (C.filter (G.Adj u)).card ≤ 1 := by
        by_contra! big
        apply miss
        refine Nat.le_trans (show 2 ≤ (C.filter (G.Adj u)).card by omega) (card_le_card ?_)
        ·
          intro x hx
          obtain ⟨xc,ux⟩ := mem_filter.mp hx
          obtain ⟨zx,xu⟩ := mem_inter.mp (ct xc)
          exact mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr ux,xu⟩,(memN G).mp zx⟩
      rw [if_neg out,if_pos mem]
      omega
    rw [if_neg mem]
    split <;> omega
  have tot := sum_le_sum (s := A) all
  have yc : A.filter (fun u => u ∈ Y) = Y :=
    Finset.Subset.antisymm (fun _ h => (mem_filter.mp h).2)
      (fun _ h => mem_filter.mpr ⟨fA (mem_filter.mp h).1,h⟩)
  rw [sum_add_distrib,sum_add_distrib,←card_filter,yc,sum_add_distrib,sum_const,smul_eq_mul] at tot
  have turn : (∑ u ∈ A, (C.filter (G.Adj u)).card) =
      ∑ x ∈ C, (A.filter (G.Adj x)).card := by
    simp only [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro h _
    apply sum_congr rfl
    intro x _
    by_cases h₁ : G.Adj x h
    · rw [if_pos h₁,if_pos h₁.symm]
    rw [if_neg h₁,if_neg (fun e => h₁ e.symm)]
  rw [turn] at tot
  have low8 := sum_le_sum (s := C) (f := fun _ => (8 : ℕ))
    (g := fun x => (links G U x).card) (fun x hx => D.core.eight x (mem_inter.mp (ct hx)).2)
  rw [sum_const,smul_eq_mul] at low8
  have fl : L.card + F.card = (sites G U z).card := card_sdiff_add_card_inter _ _
  change (∑ x ∈ C, (links G U x).card) + B ≤ _ at lows
  have tot' : (∑ u ∈ A, (c G u z - 2)) = spill G U z := rfl
  have total : A.card + (N G z ∩ U).card = U.card := by
    rw [inter_comm]; exact card_sdiff_add_card_inter _ _
  change Y.card + 27 ≤ U.card + F.card + spill G U z
  omega

end Corners24
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.Corners24.scarce
