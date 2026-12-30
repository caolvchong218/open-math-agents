import High14BranchDegree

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



private lemma short_one (D : Frontier14.Data G U) {h : Fin n}
    (large : 9 ≤ (N G h ∩ U).card) : 1 ≤ short14 G U h := by
  have t := split_degree G U h
  have d := D.degree h
  unfold short14
  omega

private lemma core_paid (D : Frontier14.Data G U) (ht : (N G z ∩ U).card = 3)
    (p : cross G U z = 0) (small : extra74 G U z ≤ 9)
    (rich : rough26 G U z = 3) {h : Fin n} (hh : h ∈ N G z ∩ U) :
    1 ≤ short14 G U h := by
  have eq : bareLabels G U z = N G z ∩ U := by
    have l : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card := labels_card G U z
    exact eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have cap (x : Fin n) (hx : x ∈ N G z ∩ U) : bareCore G U x ≤ 1 := by
    have one : tax74 (bareCore G U x) ≤ ∑ y ∈ N G z ∩ U, tax74 (bareCore G U y) :=
      single_le_sum (f := fun y => tax74 (bareCore G U y)) (fun _ _ => Nat.zero_le _) hx
    unfold extra74 at small
    have le : tax74 (bareCore G U x) ≤ 9 := by omega
    unfold tax74 at le
    split at le <;> omega
  have tot := sum_le_sum (s := (N G z ∩ U).erase h)
    (f := bareCore G U) (g := fun _ => 1)
    (fun x hx => cap x (mem_of_mem_erase hx))
  rw [sum_const,smul_eq_mul,card_erase_of_mem hh,ht] at tot
  unfold rough26 at rich
  rw [eq,← sum_erase_add _ _ hh] at rich
  have high := D.core.eight h (mem_inter.mp hh).2
  have both : (links G U h).card + bareCore G U h ≤ (N G h ∩ U).card := by
    have dis : Disjoint (links G U h) ((N G h ∩ U).filter (Bare G h)) := by
      apply Finset.disjoint_left.mpr
      intro v vl vb
      obtain ⟨w,hw,vw⟩ := (mem_filter.mp vl).2
      exact (mem_filter.mp vb).2.2 w (mem_filter.mp hw).2 vw
    have sub : links G U h ⊆ N G h ∩ U :=
      fun _ t => mem_inter.mpr ⟨links_sub G U h t,links_core G U h t⟩
    have b := card_le_card (union_subset sub (filter_subset (Bare G h) _))
    rw [card_union_of_disjoint dis] at b
    exact b
  exact short_one G D (by omega)

theorem relief (D : Frontier14.Data G U) (_W : NearFlow.Witness22 G U)
    (_hm : U.card = 26) (hz : z ∉ U) (hd : (N G z).card = 12)
    (ht : (N G z ∩ U).card = 3) (_hs : (received G U z).card = 0) :
    (extra74 G U z ≤ 6 → 2 ≤ (U.filter fun x => relay G U z x ∧ 12 ≤ (N G x ∩ U).card).card) ∧
    (extra74 G U z ≤ 9 → ∃ x ∈ U, relay G U z x ∧
      (12 ≤ (N G x ∩ U).card ∨ liable G U x)) := by
  by_cases small : extra74 G U z ≤ 9
  swap
  · exact ⟨fun h => (small (by omega)).elim,fun h => (small h).elim⟩
  have both : cross G U z = 0 ∧ spill G U z = 0 := by unfold extra74 at small; omega
  obtain ⟨p,e⟩ := both
  have pay (h : ℕ) : 3*h ≤ tax74 h := by unfold tax74; split <;> omega
  have b := sum_le_sum (s := bareLabels G U z) (fun x _ => pay (bareCore G U x))
  rw [← mul_sum] at b
  have q := sum_le_sum_of_subset (f := fun x => tax74 (bareCore G U x))
    (show bareLabels G U z ⊆ N G z ∩ U from filter_subset _ _)
  have paid : 3*rough26 G U z ≤ extra74 G U z := by unfold rough26 extra74; omega
  have lc : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card := labels_card G U z
  have cap : (freed G U z).card ≤ 2 := by
    by_contra! big
    have f := free_columns74 G D hz hd e big
    unfold rough26 at paid
    omega
  have cnt := count26 G D hz hd ht e p
  have fr : (freed G U z).card = 2 := by omega
  have deg {u : Fin n} (uf : u ∈ freed G U z) := degree26 G D hz hd ht e p fr uf
  have partition : ((freed G U z).filter (relay G U z)).card +
      ((freed G U z).filter (fun x => ¬ relay G U z x)).card = (freed G U z).card :=
    card_filter_add_card_filter_not (relay G U z)
  have sub : (freed G U z).filter (relay G U z) ⊆ U :=
    fun _ m => site_core G (mem_inter.mp (mem_filter.mp m).1).1
  constructor
  · intro six
    have two : 2 ≤ ((freed G U z).filter (relay G U z)).card := by omega
    refine two.trans (card_le_card ?_)
    intro a ar
    obtain ⟨af,r⟩ := mem_filter.mp ar
    refine mem_filter.mpr ⟨sub ar,r,?_⟩
    have d := deg af
    change 2 ≤ (touched G U z a).card at r
    omega
  intro _
  obtain ⟨a,ar⟩ := card_pos.mp (show 0 < ((freed G U z).filter (relay G U z)).card by omega)
  obtain ⟨af,r⟩ := mem_filter.mp ar
  refine ⟨a,sub ar,r,?_⟩
  have d := deg af
  change 2 ≤ (touched G U z a).card at r
  by_cases high : 12 ≤ (N G a ∩ U).card
  · exact .inl high
  right
  refine ⟨by omega,?_⟩
  have rich : rough26 G U z = 3 := by omega
  obtain ⟨v,vf,av⟩ := distinct_two G fr af
  obtain ⟨inc,ne⟩ := add_free G D hd af vf av
  have low (h : Fin n) (hh : h ∈ insert v (touched G U z a)) : 1 ≤ short14 G U h := by
    rcases mem_insert.mp hh with rfl|hm
    · have d2 := deg vf
      exact short_one G D (by omega)
    obtain ⟨hx,zh⟩ := mem_filter.mp hm
    exact core_paid G D ht p small rich (mem_inter.mpr ⟨(memN G).mpr zh,(mem_inter.mp hx).2⟩)
  have tot := (sum_le_sum (s := insert v (touched G U z a)) low).trans (sum_le_sum_of_subset inc)
  rw [sum_const,smul_eq_mul,card_insert_of_notMem ne] at tot
  omega

end Slope26
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.Slope26.relief
