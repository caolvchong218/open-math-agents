import High13Flex22
import High13Spokes22

namespace E151Next.NearFlow.Press22

open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Flexible
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U W : Finset (Fin n)}
    {z h k a b : Fin n}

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
      12 + (winners G W a b h k).card + (if a = b then 0 else 1) := by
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

noncomputable def spokes (U : Finset (Fin n)) (a h : Fin n) :=
  U.filter fun x => G.Adj h x ∧ G.Adj a x ∧ ∀ y, G.Adj y a → G.Adj y h → ¬ G.Adj y x

lemma spokes_ind (U : Finset (Fin n)) (a h : Fin n) :
    G.IsIndepSet (↑(spokes G U a h) : Set (Fin n)) := by
  intro x hx y hy _ edge
  obtain ⟨_,ax,hx',_⟩ := mem_filter.mp hx
  exact (mem_filter.mp hy).2.2.2 x hx'.symm ax.symm edge

lemma spokes_link (au : a ∈ U) (ah : G.Adj a h) : spokes G U a h ⊆ links G U h := by
  intro x hx
  obtain ⟨xu,hx',ax,_⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨xu,hx'⟩,a,mem_filter.mpr ⟨au,ah.symm⟩,ax.symm⟩

private lemma second (D : Data G U) (T : (N G z).card = 11)
    (wa : a ∈ W) (af : a ∈ freeSet G z) (hc : c G z a = 1) :
    ∃ b ∈ W, b ∈ freeSet G z ∧ ∀ x ∈ W, x ∈ freeSet G z → x = a ∨ x = b := by
  have cap := free_sperner G (d := 11) D.fail T af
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

/-- A covered row must give either a bare edge or a private triangle.
The argument works with one or two active rows, including when there
is no second free row anywhere in the cleaned core. -/
theorem pressure (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 11)
    (ht : (N G z ∩ U).card = 2) (e : spill G U z = 0) (p : cross G U z = 0)
    (aa : a ∈ active G U z) (lab : (N G z).filter (G.Adj a) = {h}) :
    (links G U h).card + (active G U z).card ≤
      4 + (spokes G U a h).card + bareCore G U a + rough G U z := by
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
  let W := U.filter (fun y => ∀ v ∈ N G z ∩ U, ¬ Bare G y v)
  have wu : W ⊆ U := filter_subset _ _
  have pairW : N G z ∩ W = N G z ∩ U := by
    refine Finset.Subset.antisymm (inter_subset_inter (Subset.refl _) wu) ?_
    intro x hx
    refine mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_filter.mpr ⟨(mem_inter.mp hx).2,?_⟩⟩
    intro v hv br
    exact (out x hx).2 v ((memN G).mp (mem_inter.mp hv).1) br.1
  have aslot : a ∈ slot G W z h := mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp am).1,active_clean G aa⟩,(mem_sdiff.mp am).2⟩,lab⟩
  have clean (x : Fin n) (hx : x ∈ W) (v : Fin n) (hv : v ∈ N G z ∩ W) : ¬ Bare G x v :=
    (mem_filter.mp hx).2 v (pairW ▸ hv)
  have zw : z ∉ W := fun m => hz (wu m)
  have af := slot_free_local G zw (Subset.refl W) clean (show h ∈ N G z ∩ W by rwa [pairW]) aslot
  have hc : c G z a = 1 := by unfold c; rw [lab,card_singleton]
  obtain ⟨b,bw,bf,cov⟩ := second G D hd (mem_sdiff.mp (mem_filter.mp aslot).1).1 af hc
  have T : Setup G W z h k a b :=
    ⟨D.fail,zw,clean,hd,pairW.trans pair,kh.symm,fun v hv => out v (pairW ▸ hv),
      aslot,cov,fun x hx => cap x (mem_sdiff.mpr ⟨wu (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩)⟩
  let F := winners G W a b h k
  have first : (links G U h).card ≤ (N G h ∩ W).card + bareCore G U k := keep_link G pair
  have other : (links G U k).card ≤ (N G k ∩ W).card + bareCore G U h :=
    keep_link G (by rw [pair,pair_comm])
  have count := row_count G T _ (active_one G D hz hd) (by
    intro big _
    obtain ⟨v,vm⟩ := card_pos.mp (show 0 < ((active G U z).erase a).card by
      rw [card_erase_of_mem aa,big]; decide)
    obtain ⟨va,act⟩ := mem_erase.mp vm
    obtain ⟨m,i,it,_,eq⟩ := active_in G act
    have fr := slot_free_local G hz (active_sub G)
      (fun _ u => active_clean G u) it
      (mem_filter.mpr ⟨mem_sdiff.mpr ⟨act,(mem_sdiff.mp m).2⟩,eq⟩)
    have vb := (cov v (mem_filter.mpr ⟨active_sub G act,active_clean G act⟩) fr).resolve_left va
    subst v
    by_contra! both
    have one : h ∈ ({i} : Finset (Fin n)) := by rw [← eq]; exact mem_filter.mpr ⟨(mem_inter.mp hh).1,both.1.symm⟩
    have two : k ∈ ({i} : Finset (Fin n)) := by rw [← eq]; exact mem_filter.mpr ⟨(mem_inter.mp kt).1,both.2.symm⟩
    exact kh ((mem_singleton.mp two).trans (mem_singleton.mp one).symm))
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
    obtain ⟨q,hq,sub,aq,bq⟩ := free_clique G (d := 11) D.fail hd T.afree bf ab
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
  have rs : rough G U z = bareCore G U h + bareCore G U k := by
    simp [rough,pair,kh.symm]
  have eight := D.core.eight k (mem_inter.mp kt).2
  change F.card + _ ≤ (spokes G U a h).card + bareCore G U a at lim
  change (N G h ∩ W).card + (N G k ∩ W).card + _ ≤ 12 + F.card + _ at count
  omega

theorem charge (E : SimpleGraph (Fin n)) (le : E ≤ G) (no : ¬ HasHit E)
    (minimal : ∀ H, H < E → HasHit H)
    (inside : ∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ links G U u)
    (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 11)
    (ht : (N G z ∩ U).card = 2) (e : spill G U z = 0) (p : cross G U z = 0)
    (aa : a ∈ active G U z) :
    (active G U z).card ≤ bareCore G U a + rough G U z := by
  obtain ⟨au,h,hh,hl,lab⟩ := active_in G aa
  have hi := pressure G D hz hd ht e p aa lab
  have ah := (memN G).mp (links_sub G U a hl)
  have cap := Spokes.leave_four E G le no minimal inside (mem_inter.mp hh).2
    (spokes_link G (mem_sdiff.mp au).1 ah) (spokes_ind G U a h)
  omega

end E151Next.NearFlow.Press22
#print axioms E151Next.NearFlow.Press22.charge
