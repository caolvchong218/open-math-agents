import High14BranchCharge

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

open E151Next.Outside.Labels
private lemma link_upper (U : Finset (Fin n)) (x : Fin n) :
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

theorem tight74 (D : Frontier14.Data G U) (W : NearFlow.Witness22 G U)
    (hz : z ∉ U) (hd : (N G z).card = 12) (ht : (N G z ∩ U).card = 3)
    (p : cross G U z = 0) {a : Fin n} (aa : a ∈ active G U z) :
    8 + (received G U z).card ≤ spill G U z +
      (∑ x ∈ bareLabels G U z, bareCore G U x) + bareCore G U a := by
  obtain ⟨am,h,hh,hl,eq⟩ := active_in G aa
  have ah := (memN G).mp (links_sub G U a hl)
  have hub : h ∈ bareLabels G U z := by
    refine mem_filter.mpr ⟨hh,?_⟩
    by_contra no
    have pos : 0 < cross G U z := card_pos.mpr ⟨h,mem_filter.mpr ⟨hh,no⟩⟩
    omega
  have fr := Labels.slot_free_local G hz (active_sub G)
    (fun _ t => active_clean G t) hh
    (mem_filter.mpr ⟨mem_sdiff.mpr ⟨aa,(mem_sdiff.mp am).2⟩,eq⟩)
  have aslot : a ∈ slot G (active G U z) z h :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨aa,(mem_sdiff.mp am).2⟩,eq⟩
  have prize_free (b : Fin n) (bf : b ∈ freeSet G z) (ab : a ≠ b) : prize G a h b := by
    by_cases br : Bare G a b
    · exact .inl br
    obtain ⟨q,hq,sub,aq,bq⟩ := free_clique G (d := 12) D.fail hd fr bf ab
    obtain ⟨u,uq,ua,ub⟩ := extra_vertex G hq aq bq ab br
    have un := (mem_insert.mp ((mem_insert.mp (sub uq)).resolve_left ua)).resolve_left ub
    have uh := slot_own G aslot un (hq.1.1 aq uq ua.symm)
    subst u
    refine .inr ⟨hq.1.1 uq bq ub,hq.1.1 aq bq ab,?_⟩
    intro v va vh vb
    obtain ⟨r,rq,miss⟩ := escapes_neighbor G v q hq
    rcases mem_insert.mp (sub rq) with rfl|rt
    · exact miss va
    rcases mem_insert.mp rt with rfl|rn
    · exact miss vb
    have ra : r ≠ a := fun e => miss (e.symm ▸ va)
    exact miss ((slot_own G aslot rn (hq.1.1 aq rq ra.symm)).symm ▸ vh)
  have rev := Insert.live_plus G D.fail (U := sites G U z)
    (fun t => hz (site_core G t)) (S := columns G U z) sdiff_subset
    (discardable G U z) hd fr (mem_sdiff.mp am).2 (active_clean G aa h hh) (by
      intro v hv av
      have t : v ∈ (N G z).filter (G.Adj a) := mem_filter.mpr ⟨hv,av⟩
      rwa [eq,mem_singleton] at t)
  have eqSites : sites G U z \ N G z = sites G U z := by
    ext x
    exact mem_sdiff.trans ⟨fun t => t.1,fun t => ⟨t,site_out G t⟩⟩
  rw [eqSites] at rev
  let X := ((sites G U z \ freeSet G z).filter (prize G a h))
  let F := (sites G U z ∩ freeSet G z)
  have dis : Disjoint X (F.erase a) :=
    disjoint_left.mpr fun _ hx hf => (mem_sdiff.mp (mem_filter.mp hx).1).2
      (mem_inter.mp (mem_of_mem_erase hf)).2
  have inc : X ∪ (F.erase a) ⊆ spokes G U a h ∪ ((N G a ∩ U).filter (Bare G a)) := by
    intro x hx
    have both : x ∈ U ∧ prize G a h x := by
      rcases mem_union.mp hx with m | m
      · exact ⟨site_core G (mem_sdiff.mp (mem_filter.mp m).1).1,(mem_filter.mp m).2⟩
      obtain ⟨ne,m⟩ := mem_erase.mp m
      exact ⟨site_core G (mem_inter.mp m).1,prize_free x (mem_inter.mp m).2 ne.symm⟩
    obtain ⟨xu,pr⟩ := both
    rcases pr with bare|win
    · exact mem_union_right _ (mem_filter.mpr
        ⟨mem_inter.mpr ⟨(memN G).mpr bare.1,xu⟩,bare⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨xu,win⟩)
  have bound : (X ∪ F.erase a).card ≤ (spokes G U a h).card + bareCore G U a :=
    (card_le_card inc).trans (card_union_le _ _)
  rw [card_union_of_disjoint dis] at bound
  have fcap : (sites G U z ∩ freeSet G z).card ≤ (F.erase a).card + 1 := by
    change F.card ≤ _
    by_cases e : a ∈ F
    · rw [card_erase_of_mem e]; omega
    rw [erase_eq_of_notMem e]
    omega
  obtain ⟨E,le,no,mini,inside⟩ := W.minimal
  have cap := Spokes.leave_four E G le no mini inside (mem_inter.mp hh).2
    (spokes_link G (mem_sdiff.mp am).1 ah) (spokes_ind G U a h)
  have cost := card_sdiff_add_card_inter (sites G U z) (freeSet G z)
  have pay := hub_pressure G D.core hub
    (allowance := (columns G U z).card + X.card + 2*(sites G U z ∩ freeSet G z).card)
    (by unfold X; omega)
  have lc : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card := labels_card G U z
  have sc := columns_card G U z
  have sz : (sites G U z ∩ freeSet G z).card ≤ 2 :=
    (card_le_card inter_subset_right).trans (small_live74 G D hz hd ⟨a,aa⟩)
  have sub := card_le_card (received_sub G U z)
  omega

theorem triple74_strong (D : Frontier14.Data G U) (W : NearFlow.Witness22 G U) (hz : z ∉ U)
    (hd : (N G z).card = 12) (ht : (N G z ∩ U).card = 3)
    (hs : 0 < (received G U z).card) :
    12*(received G U z).card + 18 ≤ extra74 G U z := by
  have inc := received_sub G U z
  have cap := active_one G D hd
  have le := card_le_card inc
  by_contra! bad
  unfold extra74 at bad
  have p : cross G U z = 0 := by omega
  have lc : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card := labels_card G U z
  have tax := rate_labels74 G U z
  by_cases cheap : ∃ a ∈ received G U z, bareCore G U a ≤ 3
  · obtain ⟨a,ar,small⟩ := cheap
    have press := tight74 G D W hz hd ht p (inc ar)
    omega
  push Not at cheap
  have fees := sum_le_sum (s := received G U z) (f := fun _ => (12 : ℕ))
    (g := fee74 G U z) (by
      intro x hx
      have := cheap x hx
      unfold fee74 rate74
      split_ifs <;> omega)
  rw [sum_const,smul_eq_mul] at fees
  obtain ⟨a,ar⟩ := card_pos.mp hs
  have press := tight74 G D W hz hd ht p (inc ar)
  have au := active_sub G (inc ar)
  have l := link_upper G U a
  have m := D.core.eight a au
  have up := (card_le_card (show N G a ∩ U ⊆ N G a from inter_subset_left)).trans_lt (D.degree a)
  omega

end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.triple74_strong
