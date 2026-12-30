import High13FiveBase
import High13Swap23Defs

namespace E151Next.NearFlow

open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.FiveColumns
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U W : Finset (Fin n)}
    {z h k a b : Fin n}

private lemma keep_link (D : Data G U) (ht : h ∈ N G z ∩ U)
    (pair : N G z ∩ U = {h,k}) :
    8 ≤ (N G h ∩ U.filter (fun y => ∀ v ∈ N G z ∩ U, ¬ Bare G y v)).card +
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
  exact (D.core.eight h (mem_inter.mp ht).2).trans
    ((card_le_card inc).trans (card_union_le _ _))

private lemma row_count (T : Setup G W z h k a b) {j : Fin n} (bj : b ∈ slot G W z j) :
    (N G h ∩ W).card + (N G k ∩ W).card ≤ 11 + (winners G W a b h k).card := by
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
  have atmost : ¬ G.Adj h b ∨ ¬ G.Adj k b := by
    by_contra! e
    exact T.hk ((slot_own G bj (mem_inter.mp T.hmem).1 e.1.symm).trans
      (slot_own G bj (mem_inter.mp T.kmem).1 e.2.symm).symm)
  have first := bare h T.hmem
  have second := bare k T.kmem
  have tot := T.tally
  have sum : (({a,b} : Finset (Fin n)).filter (G.Adj h)).card +
      (({a,b} : Finset (Fin n)).filter (G.Adj k)).card ≤ 2 := by
    rw [card_filter,card_filter, sum_pair T.ab, sum_pair T.ab]
    split_ifs <;> first | omega | tauto
  omega

theorem hazard_row (D : Data G U) (z : Fin n) (hz : z ∉ U) (risk : Risk G U z)
    (a : Fin n) (aa : a ∈ active G U z) (beta : bareCore G U a = 1)
    (h : Fin n) (lab : (N G z).filter (G.Adj a) = {h}) :
    5 ≤ c G a h + rough G U z := by
  obtain ⟨hd,ht,sz,e,p,_⟩ := risk
  obtain ⟨b,bb⟩ := card_pos.mp (show 0 < ((active G U z).erase a).card by
    rw [card_erase_of_mem aa,sz]; decide)
  obtain ⟨ba,ba'⟩ := mem_erase.mp bb
  have ab := ba.symm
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
  obtain ⟨bm,j,hj,_,bx⟩ := active_in G ba'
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
  have bslot : b ∈ slot G W z j := mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp bm).1,active_clean G ba'⟩,(mem_sdiff.mp bm).2⟩,bx⟩
  have clean (x : Fin n) (hx : x ∈ W) (v : Fin n) (hv : v ∈ N G z ∩ W) : ¬ Bare G x v :=
    (mem_filter.mp hx).2 v (pairW ▸ hv)
  have zw : z ∉ W := fun m => hz (wu m)
  have bf := slot_free_local G zw (Subset.refl W) clean (show j ∈ N G z ∩ W by rwa [pairW]) bslot
  have T : Setup G W z h k a b :=
    ⟨D.fail,zw,clean,hd,pairW.trans pair,kh.symm,fun v hv => out v (pairW ▸ hv),
      aslot,(mem_filter.mp bslot).1,bf,ab,
      fun x hx => cap x (mem_sdiff.mpr ⟨wu (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩)⟩
  let F := winners G W a b h k
  have first : 8 ≤ (N G h ∩ W).card + bareCore G U k := keep_link G D hh pair
  have second : 8 ≤ (N G k ∩ W).card + bareCore G U h :=
    keep_link G D kt (by rw [pair,pair_comm])
  have count := row_count G T bslot
  have bnot : b ∉ F := by
    intro m
    rcases mem_union.mp (mem_filter.mp m).1 with l|l <;>
      exact (mem_sdiff.mp l).2 (by simp)
  let X := (N G a).filter (G.Adj h)
  let B := (N G a ∩ U).filter (Bare G a)
  have inc : insert b F ⊆ X ∪ B := by
    intro x hx
    have good (xu : x ∈ U) (pr : prize G a h x) : x ∈ X ∪ B := by
      rcases pr with bare|⟨hxx,axx,_⟩
      · exact mem_union_right _ (mem_filter.mpr
          ⟨mem_inter.mpr ⟨(memN G).mpr bare.1,xu⟩,bare⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨(memN G).mpr axx,hxx⟩)
    rcases mem_insert.mp hx with xb|xf
    · subst x
      apply good (mem_sdiff.mp bm).1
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
    obtain ⟨xm,pr⟩ := mem_filter.mp xf
    apply good _ pr
    rcases mem_union.mp xm with l|l <;> exact wu (mem_inter.mp (mem_sdiff.mp l).1).2
  have lim := (card_le_card inc).trans (card_union_le _ _)
  rw [card_insert_of_notMem bnot] at lim
  have rs : rough G U z = bareCore G U h + bareCore G U k := by
    simp [rough,pair,kh.symm]
  change F.card + 1 ≤ c G a h + bareCore G U a at lim
  change (N G h ∩ W).card + (N G k ∩ W).card ≤ 11 + F.card at count
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.hazard_row
