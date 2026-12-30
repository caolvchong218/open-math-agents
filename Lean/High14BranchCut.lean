import High14BranchSingle
import High14LowerCritical

namespace E151Next.Frontier14.Slope.Single
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Flexible14
open E151Next.NearFlow (bareCore spill cross rough)
open E151Next.NearFlow.Press22 (spokes spokes_ind spokes_link)
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U W : Finset (Fin n)}
    {z h k a b w v x y : Fin n}
open Doubled (doubles)
open Trellis (Rules)


private lemma keep_link
    (pair : N G z ∩ U = {h,k}) :
    (links G U h).card ≤ (N G h ∩ U.filter (fun y => ∀ v ∈ N G z ∩ U, ¬ Bare G y v)).card +
      bareCore G U k := by
  let L := U.filter (fun y => ∀ v ∈ N G z ∩ U, ¬ Bare G y v)
  have inc : links G U h ⊆ (N G h ∩ L) ∪ ((N G k ∩ U).filter (Bare G k)) := by
    intro y hy
    have yu := links_core G U h hy
    by_cases br : Bare G y k
    · exact mem_union_right _ (mem_filter.mpr
        ⟨mem_inter.mpr ⟨(memN G).mpr br.1.symm,yu⟩,bare_reverse G br⟩)
    refine mem_union_left _ (mem_inter.mpr ⟨links_sub G U h hy,mem_filter.mpr ⟨yu,?_⟩⟩)
    intro v hv
    rw [pair,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · obtain ⟨x,hx,yx⟩ := (mem_filter.mp hy).2
      exact fun e => e.2 x yx (mem_filter.mp hx).2
    exact br
  exact (card_le_card inc).trans (card_union_le _ _)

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

theorem cut (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 12)
    (ht : (N G z ∩ U).card = 2) (e : spill G U z = 0) (p : cross G U z = 0)
    (aa : a ∈ active G U z) (lab : (N G z).filter (G.Adj a) = {h})
    (small : bareCore G U a + rough G U z ≤ 1)
    (wit : NearFlow.Witness22 G U) :
    (3 ≤ (spokes G U a h).card) ∧
    (4 ≤ (spokes G U a h).card ∨
      (1 ≤ ∑ x ∈ spokes G U a h, bareCore G U x) ∧
        ∃ b ∈ spokes G U a h, 1 ≤ repeats G (N G b ∩ U) z) ∧
    (bareCore G U a + rough G U z = 0 →
      3 ≤ ∑ x ∈ spokes G U a h, bareCore G U x) := by
  have pr := Near.pressure G D hz hd ht e p aa lab
  have ap : 0 < (active G U z).card := card_pos.mpr ⟨a,aa⟩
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
  have li := D.core.eight h (mem_inter.mp hh).2
  have lj := D.core.eight k (mem_inter.mp kt).2
  refine ⟨by omega,?_⟩
  let L := U.filter (fun y => ∀ v ∈ N G z ∩ U, ¬ Bare G y v)
  let W := L.filter (fun y => ¬ Bare G a y)
  have wu : W ⊆ U := (filter_subset _ _).trans (filter_subset _ _)
  have pairW : N G z ∩ W = N G z ∩ U := by
    refine Finset.Subset.antisymm (inter_subset_inter (Subset.refl _) wu) ?_
    intro x hx
    refine mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_inter.mp hx).2,?_⟩,
      active_clean G aa x hx⟩⟩
    intro v hv br
    exact (out x hx).2 v ((memN G).mp (mem_inter.mp hv).1) br.1
  have aslot : a ∈ slot G W z h := mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp am).1,active_clean G aa⟩,
      fun br => br.1.ne rfl⟩,(mem_sdiff.mp am).2⟩,lab⟩
  have clean (x : Fin n) (hx : x ∈ W) (v : Fin n) (hv : v ∈ N G z ∩ W) : ¬ Bare G x v :=
    (mem_filter.mp (mem_filter.mp hx).1).2 v (pairW ▸ hv)
  have zw : z ∉ W := fun m => hz (wu m)
  have af := slot_free_local G zw (Subset.refl W) clean (show h ∈ N G z ∩ W by rwa [pairW]) aslot
  have hc : c G z a = 1 := by unfold c; rw [lab,card_singleton]
  obtain ⟨b,bw,bf,cov⟩ := second G D hd (mem_sdiff.mp (mem_filter.mp aslot).1).1 af hc
  have T : Setup G W z h k a b :=
    ⟨D.fail,zw,clean,hd,pairW.trans pair,kh.symm,fun v hv => out v (pairW ▸ hv),
      aslot,cov,fun x hx => cap x (mem_sdiff.mpr ⟨wu (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩)⟩
  have ah := slot_adj G aslot
  have hl : N G h ∩ L ⊆ N G h ∩ W := by
    intro x hx
    obtain ⟨xh,xl⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨xh,mem_filter.mpr ⟨xl,fun br => br.2 h ah ((memN G).mp xh).symm⟩⟩
  have kl : N G k ∩ L ⊆ (N G k ∩ W) ∪ ((N G a ∩ U).filter (Bare G a)) := by
    intro x hx
    obtain ⟨xk,xl⟩ := mem_inter.mp hx
    by_cases br : Bare G a x
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr
        ⟨(memN G).mpr br.1,(mem_filter.mp xl).1⟩,br⟩)
    exact mem_union_left _ (mem_inter.mpr ⟨xk,mem_filter.mpr ⟨xl,br⟩⟩)
  have approx : (N G k ∩ L).card ≤ (N G k ∩ W).card + bareCore G U a :=
    (card_le_card kl).trans (card_union_le _ _)
  have first : (links G U h).card ≤ (N G h ∩ L).card + bareCore G U k := keep_link G pair
  have other : (links G U k).card ≤ (N G k ∩ L).card + bareCore G U h :=
    keep_link G (by rw [pair,pair_comm])
  have hc2 := card_le_card hl
  have rs : rough G U z = bareCore G U h + bareCore G U k := by simp [rough,pair,kh.symm]
  by_cases both : a ≠ b ∧ G.Adj h b ∧ G.Adj k b
  · obtain ⟨ab,hb,kb⟩ := both
    have bn : b ∉ N G z := fun m => (out h hh).2 b ((memN G).mp m) hb
    have hmem : h ∈ (N G z).filter (G.Adj b) :=
      mem_filter.mpr ⟨(mem_inter.mp hh).1,hb.symm⟩
    have kmem : k ∈ (N G z).filter (G.Adj b) :=
      mem_filter.mpr ⟨(mem_inter.mp kt).1,kb.symm⟩
    have eq : (N G z).filter (G.Adj b) = {h,k} := by
      symm
      exact eq_of_subset_of_card_le (insert_subset hmem (singleton_subset_iff.mpr kmem))
        (by rw [card_pair kh.symm]; exact cap b (mem_sdiff.mpr ⟨wu bw,bn⟩))
    have R : Rules G W z h k a b :=
      ⟨T,fun _ hx => (mem_filter.mp hx).2,bw,ab,bf,hb.symm,kb.symm,eq⟩
    have cost := strong G R wu (by omega)
    have bs : b ∈ spokes G U a h := mem_filter.mpr
      ⟨wu bw,hb,R.ab_tri.1,fun _ va vh vb => R.ab_tri.2 _ va vb vh⟩
    refine ⟨Or.inr ⟨cost.1,b,bs,?_⟩,fun z0 => cost.2 (by omega)⟩
    have sb : ({h,k} : Finset (Fin n)) ⊆ N G z ∩ (N G b ∩ U) := by
      refine insert_subset (mem_inter.mpr ⟨(mem_inter.mp hh).1,mem_inter.mpr
        ⟨(memN G).mpr hb.symm,(mem_inter.mp hh).2⟩⟩) ?_
      exact singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp kt).1,mem_inter.mpr
        ⟨(memN G).mpr kb.symm,(mem_inter.mp kt).2⟩⟩)
    have := card_le_card sb
    rw [card_pair kh.symm] at this
    unfold repeats
    omega
  let F := winners G W a b h k
  have count := row_count G T 2 (by decide) (by
    intro _ ab
    by_contra! both'
    exact both ⟨ab,both'⟩)
  have bnot : b ∉ F := by
    intro m
    rcases mem_union.mp (mem_filter.mp m).1 with l|l <;>
      exact (mem_sdiff.mp l).2 (by simp)
  have strongS : 4 ≤ (spokes G U a h).card ∧ 1 ≤ bareCore G U a + rough G U z := by
    let Y := if a = b then F else insert b F
    have inc : Y ⊆ spokes G U a h := by
      intro x hx
      by_cases xf : x ∈ F
      · obtain ⟨xm,prize⟩ := mem_filter.mp xf
        have xw : x ∈ W := by
          rcases mem_union.mp xm with l|l <;> exact (mem_inter.mp (mem_sdiff.mp l).1).2
        exact mem_filter.mpr ⟨wu xw,prize.resolve_left (mem_filter.mp xw).2⟩
      have ab : a ≠ b := fun eq => xf (by simpa [Y,eq] using hx)
      have xb : x = b := (mem_insert.mp (show x ∈ insert b F by simpa only [Y,if_neg ab] using hx)).resolve_right xf
      subst x
      refine mem_filter.mpr ⟨wu bw,?_⟩
      have br := (mem_filter.mp bw).2
      obtain ⟨q,hq,sub,aq,bq⟩ := free_clique G (d := 12) D.fail hd T.afree bf ab
      obtain ⟨u,uq,ua,ub⟩ := extra_vertex G hq aq bq ab br
      have un := (mem_insert.mp ((mem_insert.mp (sub uq)).resolve_left ua)).resolve_left ub
      have uh := slot_own G aslot un (hq.1.1 aq uq ua.symm)
      subst u
      refine ⟨hq.1.1 uq bq ub,hq.1.1 aq bq ab,?_⟩
      intro v va vh vb
      obtain ⟨r,rq,miss⟩ := escapes_neighbor G v q hq
      rcases mem_insert.mp (sub rq) with rfl|rt
      · exact miss va
      rcases mem_insert.mp rt with rfl|rn
      · exact miss vb
      have ra : r ≠ a := fun e => miss (e.symm ▸ va)
      exact miss ((slot_own G aslot rn (hq.1.1 aq rq ra.symm)).symm ▸ vh)
  
    have yc : Y.card = F.card + (if a = b then 0 else 1) := by
      unfold Y
      split <;> simp [bnot]
    have le := card_le_card inc
    obtain ⟨E,sub,no,mini,inside⟩ := wit.minimal
    have limit := Spokes.leave_four E G sub no mini inside (mem_inter.mp hh).2
      (spokes_link G (mem_sdiff.mp am).1 ah) (spokes_ind G U a h)
    change (N G h ∩ W).card + (N G k ∩ W).card + _ ≤ 13 + F.card + _ at count
    omega
  exact ⟨Or.inl strongS.1,fun z0 => by omega⟩
end E151Next.Frontier14.Slope.Single
#print axioms E151Next.Frontier14.Slope.Single.cut
