import High14LowerSame
import High14BranchPair
import High14Upper74Ten
import High14Upper74Defs25

namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow (bareCore spill cross rough hot22)
open E151Next.NearFlow.Press22 (spokes)
open E151Next.Outside E151Next.Outside.Joint E151Next.Outside.Counting E151Next.Outside.Labels
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z a b : Fin n}

namespace HardPair

lemma sharp (D : Data G U) (hn : n = 74) (hm : U.card ≤ 25)
    (aa : a ∈ active G U z) :
    bareCore G U a ≤ 2 ∧ (bareCore G U a = 2 → fee25 G U z a = 8) := by
  have au := active_sub G aa
  have g := ten_profile G D hn hm au
  have low := D.core.eight a au
  have both : (links G U a).card + bareCore G U a ≤ (N G a ∩ U).card := by
    have dis : Disjoint (links G U a) ((N G a ∩ U).filter (Bare G a)) := by
      apply Finset.disjoint_left.mpr
      intro v vl vb
      obtain ⟨w,hw,vw⟩ := (mem_filter.mp vl).2
      exact (mem_filter.mp vb).2.2 w (mem_filter.mp hw).2 vw
    have sub : links G U a ⊆ N G a ∩ U :=
      fun _ t => mem_inter.mpr ⟨links_sub G U a t,links_core G U a t⟩
    have v := card_le_card (union_subset sub (filter_subset (Bare G a) _))
    rw [card_union_of_disjoint dis] at v
    exact v
  refine ⟨by omega,?_⟩
  intro hb
  have high : 12 ≤ (N G a).card := by omega
  simp [fee25,hb,high]

lemma block (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 12)
    (ht : (N G z ∩ U).card = 2) (p : cross G U z = 0)
    (aa : a ∈ active G U z) (bb : b ∈ active G U z) (ab : a ≠ b) :
    Bare G a b ∨ 3 ≤ bareCore G U a + bareCore G U b + 2*spill G U z := by
  obtain ⟨am,h,hh,_,ax⟩ := active_in G aa
  obtain ⟨bm,j,hj,_,bx⟩ := active_in G bb
  by_cases same : h = j
  · subst j
    exact .inr (Pair.same_bound G D hz hd ht p aa bb ab ax bx)
  have aslot : a ∈ slot G (active G U z) z h :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨aa,(mem_sdiff.mp am).2⟩,ax⟩
  have bslot : b ∈ slot G (active G U z) z j :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨bb,(mem_sdiff.mp bm).2⟩,bx⟩
  have af := slot_free_local G hz (active_sub G) (fun _ t => active_clean G t) hh aslot
  have bf := slot_free_local G hz (active_sub G) (fun _ t => active_clean G t) hj bslot
  left
  by_contra nope
  obtain ⟨q,hq,sub,aq,bq⟩ := free_clique G (d := 12) D.fail hd af bf ab
  obtain ⟨u,uq,ua,ub⟩ := extra_vertex G hq aq bq ab nope
  have un := (mem_insert.mp ((mem_insert.mp (sub uq)).resolve_left ua)).resolve_left ub
  exact same ((slot_own G aslot un (hq.1.1 aq uq ua.symm)).symm.trans
    (slot_own G bslot un (hq.1.1 bq uq ub.symm)))

end HardPair
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.HardPair.block
