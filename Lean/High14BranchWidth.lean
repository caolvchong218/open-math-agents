import High14Upper74Empty
import High14BranchTight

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

namespace Width
variable {T : Finset (Fin n)}
/-- The retained neighbours of z include all the vertices of a maximal
clique newly created by inserting a core vertex u, except u itself. -/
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


lemma one_charge (hz : z ∉ U) :
    (sites G U z).card ≤
      (∑ w ∈ columns G U z, (N G w ∩ sites G U z).card) + (sites G U z ∩ freeSet G z).card := by
  let W := sites G U z
  let S := columns G U z
  let A := W \ freeSet G z
  have bound (u : Fin n) (hu : u ∈ A) : 1 ≤ (S.filter (G.Adj u)).card := by
    obtain ⟨su,nf⟩ := mem_sdiff.mp hu
    obtain ⟨q,hq,sq⟩ := live G (T := W) (z := z) (fun m => hz (site_core G m)) (u := u)
      (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨su,site_out G su⟩,nf⟩)
    obtain ⟨w,_,hw⟩ := witness G (discardable G U z) su hq sq
    exact card_pos.mpr ⟨w,hw⟩
  have total := sum_le_sum (s := A) bound
  rw [sum_const,smul_eq_mul,mul_one] at total
  have lim : (∑ u ∈ A, (S.filter (G.Adj u)).card) ≤ ∑ w ∈ S, (N G w ∩ W).card := by
    simp only [card_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro w _
    rw [←card_filter]
    apply card_le_card
    intro u hu
    obtain ⟨ua,uw⟩ := mem_filter.mp hu
    exact mem_inter.mpr ⟨(memN G).mpr uw.symm,(mem_sdiff.mp ua).1⟩
  rw [←card_sdiff_add_card_inter (sites G U z) (freeSet G z)]
  exact Nat.add_le_add_right (total.trans lim) _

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

/-- A bare label consumes at least eight core incidences. Every non-free
site consumes one further incidence outside the bare labels. -/
theorem width_bound (hz : z ∉ U) :
    (∑ h ∈ bareLabels G U z, (links G U h).card) +
      (active G U z).card + (N G z ∩ U).card ≤
        U.card + spill G U z + (sites G U z ∩ freeSet G z).card := by
  let A := U \ N G z
  let C := bareLabels G U z
  let D := omitted G U z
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
  have sizeD : D.card ≤ B := card_biUnion_le
  have inc : (A ∩ D).card ≤ D.card := card_le_card inter_subset_right
  have size : (sites G U z).card + (A ∩ D).card = A.card :=
    card_sdiff_add_card_inter A D
  have paths := csum G z A
  have split := sum_sdiff cn (f := fun w => (A.filter (G.Adj w)).card)
  have upper : (∑ w ∈ S, (N G w ∩ sites G U z).card) ≤
      ∑ w ∈ S, (A.filter (G.Adj w)).card := by
    apply sum_le_sum
    intro w _
    apply card_le_card
    intro u hu
    obtain ⟨wu,us⟩ := mem_inter.mp hu
    exact mem_filter.mpr ⟨(mem_sdiff.mp us).1,(memN G).mp wu⟩
  have rows : (∑ u ∈ A, c G z u) + (active G U z).card ≤ spill G U z + 2*A.card := by
    have h := sum_le_sum (s := A)
      (f := fun u => c G z u + if u ∈ active G U z then 1 else 0)
      (g := fun u => (c G u z - 2) + 2) (by
        intro u _
        split
        · next ua =>
            obtain ⟨_,x,_,_,e⟩ := active_in G ua
            have one : c G z u = 1 := by unfold c; rw [e,card_singleton]
            omega
        · rw [cc G z u]; omega)
    have eq : A.filter (fun u => u ∈ active G U z) = active G U z :=
      Finset.Subset.antisymm (fun _ h => (mem_filter.mp h).2)
        (fun _ h => mem_filter.mpr ⟨(active_in G h).1,h⟩)
    rw [sum_add_distrib,← card_filter,eq,sum_add_distrib,sum_const,smul_eq_mul,
      Nat.mul_comm _ 2] at h
    exact h
  have cost := one_charge G hz
  change (sites G U z).card ≤ (∑ w ∈ S, (N G w ∩ sites G U z).card) + _ at cost
  change (∑ w ∈ S, (A.filter (G.Adj w)).card) +
    (∑ x ∈ C, (A.filter (G.Adj x)).card) = _ at split
  change (∑ x ∈ C, (links G U x).card) + B ≤ _ at lows
  change (∑ h ∈ C, (links G U h).card) + _ + _ ≤ _
  have cs : A.card + (N G z ∩ U).card = U.card := by
    rw [inter_comm]; exact card_sdiff_add_card_inter _ _
  omega

theorem lower25 (D : Frontier14.Data G U) (hz : z ∉ U)
    (hd : (N G z).card = 12) (ht : (N G z ∩ U).card = 3)
    (small : extra74 G U z < 12) :
    25 + (active G U z).card +
      (∑ h ∈ bareLabels G U z, ((links G U h).card - 8)) ≤ U.card := by
  unfold extra74 at small
  have p : cross G U z = 0 := by omega
  have e : spill G U z = 0 := by omega
  have lc : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card := labels_card G U z
  have pay (h : ℕ) : 3*h ≤ tax74 h := by
    unfold tax74
    split <;> omega
  have b := sum_le_sum (s := bareLabels G U z) (fun x _ => pay (bareCore G U x))
  rw [← mul_sum] at b
  have q := sum_le_sum_of_subset (f := fun x => tax74 (bareCore G U x))
    (show bareLabels G U z ⊆ N G z ∩ U from filter_subset _ _)
  have smallF : (sites G U z ∩ freeSet G z).card ≤ 2 := by
    by_contra! big
    have := free_columns74 G D hz hd e big
    omega
  have tot := sum_le_sum (s := bareLabels G U z)
    (f := fun h => 8 + ((links G U h).card - 8))
    (g := fun h => (links G U h).card) (by
      intro h hh
      have := D.core.eight h (mem_inter.mp (mem_filter.mp hh).1).2
      omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at tot
  have := width_bound G hz
  omega

end Width
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.Width.lower25
