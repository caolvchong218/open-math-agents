import High14LowerTrellis
import High14LowerCritical

namespace E151Next.Frontier14.Slope.Trellis
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Flexible14
open E151Next.NearFlow (bareCore spill cross rough)
open E151Next.NearFlow.Press22 (spokes spokes_ind spokes_link)
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U W : Finset (Fin n)}
    {z h k a b : Fin n}


private lemma row_count (T : Setup G W z h k a b) (s : ℕ) (lim : s ≤ 2)
    (act : s = 2 → a ≠ b → ¬ G.Adj h b ∨ ¬ G.Adj k b) :
    (N G h ∩ W).card + (N G k ∩ W).card + s ≤
      13 + (winners G W a b h k).card + (if a = b then 0 else 1) := by
  have bare (v : Fin n) (hv : v ∈ N G z ∩ W) :
      (N G v ∩ W).card ≤ (rows G W a b v).card +
        (({a,b} : Finset (Fin n)).filter (G.Adj v)).card := by
    have inc : N G v ∩ W ⊆ rows G W a b v ∪ (({a,b} : Finset (Fin n)).filter (G.Adj v)) := by
      intro x hx
      by_cases ex : x ∈ ({a,b} : Finset (Fin n))
      · exact mem_union_right _ (mem_filter.mpr ⟨ex,(memN G).mp (mem_inter.mp hx).1⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx,ex⟩)
    exact (card_le_card inc).trans (card_union_le _ _)
  have ha := (slot_adj G T.ax).symm
  have ka : ¬ G.Adj k a := fun e => T.hk (slot_own G T.ax (mem_inter.mp T.kmem).1 e.symm).symm
  have first := bare h T.hmem
  have second := bare k T.kmem
  have tot := T.tally
  by_cases ab : a = b
  · subst b
    rw [card_filter] at first second
    simp only [insert_eq_of_mem (mem_singleton_self a),sum_singleton,if_pos ha,if_neg ka] at first second
    rw [if_pos rfl]
    omega
  rw [if_neg ab]
  have sum : (({a,b} : Finset (Fin n)).filter (G.Adj h)).card +
      (({a,b} : Finset (Fin n)).filter (G.Adj k)).card + s ≤ 4 := by
    rw [card_filter,card_filter, sum_pair ab, sum_pair ab]
    have avoid := fun e => act e ab
    by_cases e : s = 2
    · have := avoid e
      split_ifs <;> first | omega | tauto
    split_ifs <;> omega
  omega

private lemma second (D : Data G U) (T : (N G z).card = 12)
    (wa : a ∈ W) (af : a ∈ freeSet G z) (hc : c G z a = 1) :
    ∃ b ∈ W, b ∈ freeSet G z ∧ ∀ x ∈ W, x ∈ freeSet G z → x = a ∨ x = b := by
  have cap := free_sperner G (d := 12) D.fail T af
  rw [hc] at cap
  have small : (freeSet G z).card ≤ 2 := by simpa using cap
  by_cases ex : ∃ b ∈ W, b ∈ freeSet G z ∧ b ≠ a
  · obtain ⟨b,wb,bf,ba⟩ := ex
    have eq : ({a,b} : Finset (Fin n)) = freeSet G z := by
      refine eq_of_subset_of_card_le (insert_subset af (singleton_subset_iff.mpr bf)) ?_
      simpa [ba.symm] using small
    refine ⟨b,wb,bf,?_⟩
    intro x _ xf
    simpa [← eq] using xf
  exact ⟨a,wa,af,fun x xw xf => .inl (Classical.byContradiction fun e => ex ⟨x,xw,xf,e⟩)⟩


theorem expand (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 12)
    (ht : (N G z ∩ U).card = 2) (e : spill G U z = 0) (p : cross G U z = 0)
    (aa : a ∈ active G U z) (lab : (N G z).filter (G.Adj a) = {h}) 
    (cleanA : bareCore G U a = 0) (cleanT : rough G U z = 0)
    (capB : ∀ u ∈ U, bareCore G U u ≤ 1) (W : NearFlow.Witness22 G U) :
    ∃ b ∈ U, 9 ≤ (links G U b).card ∧ 1 ≤ repeats G (N G b ∩ U) z := by
  have out (v : Fin n) (hv : v ∈ N G z ∩ U) : Bare G z v := by
    by_contra no
    have pos : 0 < cross G U z := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,no⟩⟩
    omega
  have cap (x : Fin n) (hx : x ∈ U \ N G z) : c G z x ≤ 2 := by
    have le : c G x z - 2 ≤ spill G U z := single_le_sum (f := fun u => c G u z - 2)
      (fun _ _ => Nat.zero_le _) hx
    rw [cc G x z] at le
    omega
  obtain ⟨am,i,hh,_,ax⟩ := active_in G aa
  have eq := singleton_injective (ax.symm.trans lab)
  subst i
  have pos : 0 < ((N G z ∩ U).erase h).card := by rw [card_erase_of_mem hh]; omega
  obtain ⟨k,ke⟩ := card_pos.mp pos
  obtain ⟨kh,kt⟩ := mem_erase.mp ke
  have pair : N G z ∩ U = {h,k} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset hh (singleton_subset_iff.mpr kt)) ?_
    simp [kh.symm,ht]
  have clean (x : Fin n) (hx : x ∈ U) (v : Fin n) (hv : v ∈ N G z ∩ U) : ¬ Bare G x v := by
    intro br
    have pos : 0 < bareCore G U v := card_pos.mpr ⟨x,mem_filter.mpr
      ⟨mem_inter.mpr ⟨(memN G).mpr br.1.symm,hx⟩,bare_reverse G br⟩⟩
    have le : bareCore G U v ≤ rough G U z := single_le_sum (f := bareCore G U)
      (fun _ _ => Nat.zero_le _) hv
    omega
  have aslot : a ∈ slot G U z h := mem_filter.mpr ⟨am,lab⟩
  have af := slot_free_local G hz (Subset.refl U) clean hh aslot
  have hc : c G z a = 1 := by unfold c; rw [lab,card_singleton]
  obtain ⟨b,bw,bf,cov⟩ := second G D hd (mem_sdiff.mp (mem_filter.mp aslot).1).1 af hc
  have T : Setup G U z h k a b := ⟨D.fail,hz,clean,hd,pair,kh.symm,out,aslot,cov,cap⟩
  have left := inner_eight G D.core (mem_inter.mp hh).2
  have right := inner_eight G D.core (mem_inter.mp kt).2
  by_cases both : a ≠ b ∧ G.Adj h b ∧ G.Adj k b
  · obtain ⟨ab,hb,kb⟩ := both
    have cl (y : Fin n) (yu : y ∈ U) (br : Bare G a y) : False := by
      have pos : 0 < bareCore G U a := card_pos.mpr ⟨y,mem_filter.mpr
        ⟨mem_inter.mpr ⟨(memN G).mpr br.1,yu⟩,br⟩⟩
      omega
    have bn : b ∉ N G z := fun m => (out h hh).2 b ((memN G).mp m) hb
    have hmem : h ∈ (N G z).filter (G.Adj b) :=
      mem_filter.mpr ⟨(mem_inter.mp hh).1,hb.symm⟩
    have kmem : k ∈ (N G z).filter (G.Adj b) :=
      mem_filter.mpr ⟨(mem_inter.mp kt).1,kb.symm⟩
    have eq : (N G z).filter (G.Adj b) = {h,k} := by
      symm
      exact eq_of_subset_of_card_le (insert_subset hmem (singleton_subset_iff.mpr kmem))
        (by rw [card_pair kh.symm]; exact cap b (mem_sdiff.mpr ⟨bw,bn⟩))
    have R : Rules G U z h k a b := ⟨T,cl,bw,ab,bf,hb.symm,kb.symm,eq⟩
    have big := D.core.eight b bw
    have ne : (links G U b).card ≠ 8 := R.excess W capB left right
    refine ⟨b,bw,by omega,?_⟩
    have sb : ({h,k} : Finset (Fin n)) ⊆ N G z ∩ (N G b ∩ U) := by
      refine insert_subset (mem_inter.mpr ⟨(mem_inter.mp hh).1,mem_inter.mpr
        ⟨(memN G).mpr hb.symm,(mem_inter.mp hh).2⟩⟩) ?_
      exact singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp kt).1,mem_inter.mpr
        ⟨(memN G).mpr kb.symm,(mem_inter.mp kt).2⟩⟩)
    have := card_le_card sb
    rw [card_pair kh.symm] at this
    unfold repeats
    omega
  let F := winners G U a b h k
  have wu : U ⊆ U := Subset.refl _
  have count := row_count G T 2 (by decide) (by
    intro _ ab
    by_contra! both'
    exact both ⟨ab,both'⟩)
  have bnot : b ∉ F := by
    intro m
    rcases mem_union.mp (mem_filter.mp m).1 with l|l <;>
      exact (mem_sdiff.mp l).2 (by simp)
  let X := spokes G U a h
  let B := (N G a ∩ U).filter (Bare G a)
  let Y := if a = b then F else insert b F
  have inc : Y ⊆ X ∪ B := by
    intro x hx
    have good (xu : x ∈ U) (pr : prize G a h x) : x ∈ X ∪ B := by
      rcases pr with bare|win
      · exact mem_union_right _ (mem_filter.mpr
          ⟨mem_inter.mpr ⟨(memN G).mpr bare.1,xu⟩,bare⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨xu,win⟩)
    by_cases xf : x ∈ F
    · obtain ⟨xm,pr⟩ := mem_filter.mp xf
      apply good _ pr
      rcases mem_union.mp xm with l|l <;> exact wu (mem_inter.mp (mem_sdiff.mp l).1).2
    have ab : a ≠ b := fun eq => xf (by simpa [Y,eq] using hx)
    have xb : x = b := (mem_insert.mp (show x ∈ insert b F by simpa only [Y,if_neg ab] using hx)).resolve_right xf
    subst x
    apply good (wu bw)
    by_cases br : Bare G a b
    · exact .inl br
    obtain ⟨q,hq,sub,aq,bq⟩ := free_clique G (d := 12) D.fail hd T.afree bf ab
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
  have lim := (card_le_card inc).trans (card_union_le _ _)
  have yc : Y.card = F.card + (if a = b then 0 else 1) := by
    unfold Y
    split <;> simp [bnot]
  rw [yc] at lim
  obtain ⟨E,le,no,mini,inside⟩ := W.minimal
  have limit := Spokes.leave_four E G le no mini inside (mem_inter.mp hh).2
    (spokes_link G (mem_sdiff.mp am).1 (slot_adj G aslot)) (spokes_ind G U a h)
  have hle := card_le_card (show links G U h ⊆ N G h ∩ U from
    fun _ m => mem_inter.mpr ⟨links_sub G U h m,links_core G U h m⟩)
  change F.card + _ ≤ (spokes G U a h).card + bareCore G U a at lim
  change (N G h ∩ U).card + (N G k ∩ U).card + _ ≤ 13 + F.card + _ at count
  omega

end E151Next.Frontier14.Slope.Trellis
#print axioms E151Next.Frontier14.Slope.Trellis.expand
