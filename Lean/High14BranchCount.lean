import High14BranchAdjacent
import High14BranchWidth
import High14Upper74Aid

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

namespace Slope26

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


noncomputable def freed (U : Finset (Fin n)) (z : Fin n) := sites G U z ∩ freeSet G z
noncomputable def liveRows (U : Finset (Fin n)) (z : Fin n) := sites G U z \ freeSet G z
noncomputable def rough26 (U : Finset (Fin n)) (z : Fin n) :=
  ∑ x ∈ bareLabels G U z, bareCore G U x

/-- A free vertex meeting fewer than two core labels loses at least one unit. -/
theorem count26 (D : Frontier14.Data G U) (hz : z ∉ U) (hd : (N G z).card = 12)
    (ht : (N G z ∩ U).card = 3) (e : spill G U z = 0) (p : cross G U z = 0) :
    ((freed G U z).filter (fun x => ¬ relay G U z x)).card + 6 ≤
      rough26 G U z + 2*(freed G U z).card := by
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
  have sc := columns_card G U z
  have cs : S.card = 9 := by unfold S; unfold C at lc; omega
  have check (w : Fin n) (hw : w ∈ N G z) (out : w ∉ S) : Discardable G L z w :=
    ⟨(discardable G U z w hw out).1,
      fun u hu => (discardable G U z w hw out).2 u (mem_sdiff.mp hu).1⟩
  have rev := Outside.live_bound G (d := 13) D.fail (U := L)
    (fun h => hz (mem_sdiff.mp (le h)).1) (S := S) sdiff_subset check
  have eq : (L \ N G z) \ freeSet G z = L := by
    ext x
    exact mem_sdiff.trans ⟨fun h => (mem_sdiff.mp h.1).1,
      fun h => ⟨mem_sdiff.mpr ⟨h,(mem_sdiff.mp (le h)).2⟩,(mem_sdiff.mp h).2⟩⟩
  rw [eq,cs,hd] at rev
  have fee : (∑ w ∈ S, (N G w ∩ L).card) ≤ ∑ u ∈ A, if u ∈ L then (S.filter (G.Adj u)).card else 0 := by
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr le]
    simp only [card_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro w _
    rw [←card_filter]
    apply card_le_card
    intro x hx
    obtain ⟨wx,xl⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨xl,((memN G).mp wx).symm⟩
  have all (u : Fin n) (ua : u ∈ A) :
      (C.filter (G.Adj u)).card + (if u ∈ L then (S.filter (G.Adj u)).card else 0) +
        (if u ∈ Y then 1 else 0) ≤ 2 := by
    have cap : c G z u ≤ 2 := by
      have lo : c G u z - 2 ≤ spill G U z :=
        single_le_sum (f := fun t => c G t z - 2) (fun _ _ => Nat.zero_le _) ua
      rw [cc G u z] at lo
      omega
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
  rw [sum_add_distrib,sum_add_distrib,←card_filter,yc,sum_const,smul_eq_mul] at tot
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
  change Y.card + 6 ≤ B + 2*F.card
  omega

end Slope26
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.Slope26.count26
