import High14Upper75Greedy
import High13OutsidePrune
import High13Swap23Defs

namespace E151Next.Frontier14.Slope
open E151Next.NearFlow (bareCore spill cross)
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.Outside.Counting E151Next.Outside.Global
open E151Next.Outside.Joint
open scoped Classical

variable {n d : ℕ} (G : SimpleGraph (Fin n)) {U S : Finset (Fin n)} {z : Fin n}

open E151Next.Outside.JointColumns
namespace Tight

private lemma inner_plus (K : CoreData G U) (x : Fin n) (hx : x ∈ U) :
    8 + bareCore G U x ≤ (N G x ∩ U).card := by
  have dis : Disjoint (links G U x) ((N G x ∩ U).filter (Bare G x)) := by
    apply Finset.disjoint_left.mpr
    intro v vl vb
    obtain ⟨w,hw,vw⟩ := (mem_filter.mp vl).2
    exact (mem_filter.mp vb).2.2 w (mem_filter.mp hw).2 vw
  have sub : links G U x ⊆ N G x ∩ U :=
    fun _ h => mem_inter.mpr ⟨links_sub G U x h,links_core G U x h⟩
  have h := card_le_card (union_subset sub (filter_subset (Bare G x) _))
  rw [card_union_of_disjoint dis] at h
  exact (Nat.add_le_add_right (K.eight x hx) _).trans h

private lemma bare_total (U C : Finset (Fin n)) {O : Finset (Fin n)} (os : O ⊆ U) :
    (∑ x ∈ O, (C.filter (Bare G x)).card) ≤ ∑ v ∈ C, bareCore G U v := by
  simp only [card_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro v _
  rw [← card_filter]
  apply card_le_card
  intro x hx
  obtain ⟨xo,br⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr br.1.symm,os xo⟩,bare_reverse G br⟩


private lemma bare_clean {x : Fin n} (hx : x ∈ sites G U z) :
    (bareLabels G U z).filter (Bare G x) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro h hg
  obtain ⟨hc,b⟩ := mem_filter.mp hg
  exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨h,hc,mem_filter.mpr
    ⟨mem_inter.mpr ⟨(memN G).mpr b.1.symm,site_core G hx⟩,bare_reverse G b⟩⟩)

private lemma row (hz : z ∉ U) {x : Fin n} (hx : x ∈ U \ N G z) :
    ((bareLabels G U z).filter (G.Adj x)).card + (if x ∈ active G U z then 1 else 0) ≤
      1 + ((bareLabels G U z).filter (Bare G x)).card +
      (if x ∈ sites G U z ∩ freeSet G z then 1 else 0) + (c G x z - 2) := by
  let C := bareLabels G U z
  have cs : C ⊆ N G z := (filter_subset _ _).trans inter_subset_left
  have le : (C.filter (G.Adj x)).card ≤ c G z x :=
    card_le_card (filter_subset_filter _ cs)
  rw [cc G x z]
  change (C.filter (G.Adj x)).card + _ ≤ 1 + (C.filter (Bare G x)).card + _ + _
  by_cases live : x ∈ active G U z
  · obtain ⟨m,h,ht,_,e⟩ := active_in G live
    have fr := Labels.slot_free_local G hz (active_sub G)
      (fun _ h => active_clean G h) ht
      (mem_filter.mpr ⟨mem_sdiff.mpr ⟨live,(mem_sdiff.mp m).2⟩,e⟩)
    have site : x ∈ sites G U z := by
      refine mem_sdiff.mpr ⟨hx,?_⟩
      intro xo
      obtain ⟨v,vc,xb⟩ := mem_biUnion.mp xo
      exact active_clean G live v (mem_filter.mp vc).1 (bare_reverse G (mem_filter.mp xb).2)
    have hc : c G z x = 1 := by unfold c; rw [e,card_singleton]
    rw [if_pos (mem_inter.mpr ⟨site,fr⟩),if_pos live]
    omega
  rw [if_neg live,add_zero]
  by_cases pos : 0 < (C.filter (Bare G x)).card
  · omega
  have clean (v : Fin n) (vc : v ∈ C) : ¬ Bare G x v :=
    fun b => pos (card_pos.mpr ⟨v,mem_filter.mpr ⟨vc,b⟩⟩)
  have site : x ∈ sites G U z := by
    refine mem_sdiff.mpr ⟨hx,?_⟩
    intro xo
    obtain ⟨v,vc,xb⟩ := mem_biUnion.mp xo
    exact clean v vc (bare_reverse G (mem_filter.mp xb).2)
  by_cases fr : x ∈ freeSet G z
  · rw [if_pos (mem_inter.mpr ⟨site,fr⟩)]
    omega
  have out : x ∈ outer G z := mem_filter.mpr ⟨mem_univ _,fun h => hz (h ▸ (mem_sdiff.mp hx).1),
    fun a => (mem_sdiff.mp hx).2 ((memN G).mpr a)⟩
  obtain ⟨q,hq,inc⟩ : ∃ q, G.IsBigMaximalClique q ∧ q ⊆ insert x (N G z) :=
    not_not.mp (fun no => fr (mem_filter.mpr ⟨out,no⟩))
  have xq : x ∈ q := by
    obtain ⟨w,wq,nzw⟩ := escapes_neighbor G z q hq
    have e := (mem_insert.mp (inc wq)).resolve_right (fun h => nzw ((memN G).mp h))
    exact e ▸ wq
  have posq : 0 < (q.erase x).card := by
    rw [card_erase_of_mem xq]
    have := hq.2
    omega
  obtain ⟨w,we⟩ := card_pos.mp posq
  obtain ⟨wx,wq⟩ := mem_erase.mp we
  have xw := hq.1.1 xq wq wx.symm
  have wc : w ∉ C := by
    intro hw
    apply clean w hw
    refine ⟨xw,?_⟩
    intro v xv wv
    obtain ⟨a,aq,nva⟩ := escapes_neighbor G v q hq
    have ax : a ≠ x := by rintro rfl; exact nva xv.symm
    have aw : a ≠ w := by rintro rfl; exact nva wv.symm
    have za := (memN G).mp ((mem_insert.mp (inc aq)).resolve_left ax)
    exact (mem_filter.mp hw).2.2 a za (hq.1.1 wq aq aw.symm)
  have big : (insert w (C.filter (G.Adj x))).card ≤ c G z x :=
    card_le_card (insert_subset (mem_filter.mpr ⟨(mem_insert.mp (inc wq)).resolve_left wx,xw⟩)
      (filter_subset_filter _ cs))
  rw [card_insert_of_notMem (fun h => wc (mem_filter.mp h).1)] at big
  omega

/-- Every live non-omitted core row needs at least one incidence
outside the bare labels. Tightness forces all other rows to see
only bare labels and at most one bare edge to those labels. -/
theorem rows (D : Frontier14.Data G U) (hz : z ∉ U) :
    8*(bareLabels G U z).card + (active G U z).card + (N G z ∩ U).card ≤
      U.card + (sites G U z ∩ freeSet G z).card + spill G U z ∧
    (8*(bareLabels G U z).card + (active G U z).card + (N G z ∩ U).card =
      U.card + (sites G U z ∩ freeSet G z).card + spill G U z →
      ∀ x ∈ U \ N G z, x ∉ active G U z →
        (x ∈ sites G U z ∩ freeSet G z ∨ 0 < ((bareLabels G U z).filter (Bare G x)).card) →
        (N G z).filter (G.Adj x) ⊆ bareLabels G U z ∧
        ((bareLabels G U z).filter (Bare G x)).card ≤ 1) := by
  let A := U \ N G z
  let C := bareLabels G U z
  let F := sites G U z ∩ freeSet G z
  let act := active G U z
  let b := fun x => (C.filter (Bare G x)).card
  let w := fun x => (C.filter (G.Adj x)).card
  let L := fun x => w x + if x ∈ act then 1 else 0
  let R := fun x => 1 + b x + (if x ∈ F then 1 else 0) + (c G x z - 2)
  have point : ∀ x ∈ A, L x ≤ R x := fun _ hx => row G hz hx
  have low (v : Fin n) (hv : v ∈ C) : 8 + bareCore G U v ≤ (A.filter (G.Adj v)).card := by
    refine (inner_plus G D.core v (mem_inter.mp (mem_filter.mp hv).1).2).trans
      (card_le_card ?_)
    intro u hu
    obtain ⟨vu,uU⟩ := mem_inter.mp hu
    have uv := (memN G).mp vu
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨uU,fun h =>
      (mem_filter.mp hv).2.2 u ((memN G).mp h) uv⟩,uv⟩
  have lows := sum_le_sum (s := C) low
  rw [sum_add_distrib,sum_const,smul_eq_mul] at lows
  have turn : (∑ v ∈ C, (A.filter (G.Adj v)).card) = ∑ x ∈ A, w x := by
    simp only [w,card_filter]
    rw [sum_comm]
    simp [G.adj_comm]
  rw [turn] at lows
  have bs : (∑ x ∈ A, b x) ≤ ∑ v ∈ C, bareCore G U v := bare_total G U C sdiff_subset
  have sizes : A.card + (N G z ∩ U).card = U.card := by
    rw [inter_comm]
    exact card_sdiff_add_card_inter U (N G z)
  have eqA : A.filter (fun x => x ∈ act) = act :=
    Finset.Subset.antisymm (fun _ h => (mem_filter.mp h).2)
      (fun _ h => mem_filter.mpr ⟨(active_in G h).1,h⟩)
  have eqF : A.filter (fun x => x ∈ F) = F :=
    Finset.Subset.antisymm (fun _ h => (mem_filter.mp h).2)
      (fun _ h => mem_filter.mpr ⟨(mem_sdiff.mp (mem_inter.mp h).1).1,h⟩)
  have left : (∑ x ∈ A, L x) = (∑ x ∈ A, w x) + act.card := by
    unfold L
    rw [sum_add_distrib,← card_filter,eqA]
  have right : (∑ x ∈ A, R x) = A.card + (∑ x ∈ A, b x) + F.card + spill G U z := by
    unfold R
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← card_filter,eqF,
      sum_const,smul_eq_mul,mul_one]
    rfl
  have add := sum_le_sum point
  change 8*C.card + act.card + _ ≤ U.card + F.card + _ ∧
    (8*C.card + act.card + _ = U.card + F.card + _ → _)
  refine ⟨by omega,?_⟩
  intro tight x hx na live
  have same : L x = R x := by
    by_contra neq
    have lt := sum_lt_sum point ⟨x,hx,lt_of_le_of_ne (point x hx) neq⟩
    omega
  change x ∉ act at na
  change x ∈ F ∨ 0 < b x at live
  have cs : C ⊆ N G z := (filter_subset _ _).trans inter_subset_left
  have le : w x ≤ c G z x := card_le_card (filter_subset_filter _ cs)
  unfold L R at same
  rw [if_neg na,cc G x z] at same
  have eq : w x = c G z x ∧ b x ≤ 1 := by
    by_cases xf : x ∈ F
    · rw [if_pos xf] at same
      omega
    have bp := live.resolve_left xf
    rw [if_neg xf] at same
    omega
  refine ⟨?_,eq.2⟩
  have ss : (C.filter (G.Adj x)) = (N G z).filter (G.Adj x) :=
    eq_of_subset_of_card_le (filter_subset_filter _ cs) eq.1.ge
  rw [← ss]
  exact filter_subset _ _


end Tight

private lemma pool_free22 (D : Frontier14.Data G U) (hz : z ∉ U) (hd : (N G z).card = 12)
    (one : (active G U z).Nonempty) : (freeSet G z).card ≤ 2 := by
  obtain ⟨u,hu⟩ := one
  obtain ⟨m,h,ht,_,e⟩ := active_in G hu
  have fr := Labels.slot_free_local G hz (active_sub G)
    (fun _ h => active_clean G h) ht
    (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,(mem_sdiff.mp m).2⟩,e⟩)
  have sp := free_sperner G (d := 12) D.fail hd fr
  have hc : c G z u = 1 := by unfold c; rw [e,card_singleton]
  rw [hc] at sp
  simpa using sp

private lemma free_size22 (D : Frontier14.Data G U) (hd : (N G z).card = 12) :
    2*(sites G U z ∩ freeSet G z).card ≤ 6 + spill G U z := by
  let F := sites G U z ∩ freeSet G z
  have bound : (∑ u ∈ F, (4 - c G z u)) ≤ 6 :=
    (sum_le_sum_of_subset inter_subset_right).trans (free_loss G (d := 12) D.fail D.diam hd)
  have e : (∑ u ∈ F, (c G u z - 2)) ≤ spill G U z :=
    sum_le_sum_of_subset (inter_subset_left.trans sdiff_subset)
  have range := sum_le_sum (s := F) (f := fun _ => (2 : ℕ))
    (g := fun u => (4 - c G z u) + (c G u z - 2)) (fun u _ => by rw [cc G u z]; omega)
  rw [sum_const,smul_eq_mul,sum_add_distrib,Nat.mul_comm _ 2] at range
  exact range.trans (add_le_add bound e)




theorem many14 (D : Frontier14.Data G U) (hm : U.card ≤ 25)
    {z : Fin n} (hz : z ∉ U) (hd : (N G z).card = 12)
    (big : 3 ≤ (N G z ∩ U).card) :
    48 * (received G U z).card + 24 * (N G z ∩ U).card ≤
       120 + 48 * spill G U z + 120 * cross G U z := by
  have lc : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card := labels_card G U z
  have row := (Tight.rows G D hz).1
  have hi := active_one G D hd
  have rel : (received G U z).card ≤ (active G U z).card := card_le_card (filter_subset _ _)
  by_cases empty : (active G U z).card = 0
  · have f := free_size22 G D hd
    omega
  have fr := (show (sites G U z ∩ freeSet G z).card ≤ (freeSet G z).card
    from card_le_card inter_subset_right).trans
      (pool_free22 G D hz hd (card_pos.mp (by omega)))
  by_cases few : (bareLabels G U z).card ≤ 2 <;> omega

end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.many14
