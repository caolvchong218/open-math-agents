import High14BranchTwin

namespace E151Next.Frontier14.Slope.Pair
open E151Next.NearFlow (bareCore cross spill rough)
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Flexible14
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U W : Finset (Fin n)}
    {z h k a b : Fin n}

/-- Links to h missed by the trimming step, ignoring rows of positive excess. -/
noncomputable def missed (U : Finset (Fin n)) (z h : Fin n) :=
  ((links G U h) \ (N G h ∩ kept G U z)).filter fun x => c G z x ≤ 2

private lemma missed_pair (pair : N G z ∩ U = {h,k}) {x : Fin n} (hx : x ∈ missed G U z h) :
    x ∈ links G U h ∧ Bare G x k ∧ c G z x ≤ 2 := by
  obtain ⟨m,cx⟩ := mem_filter.mp hx
  obtain ⟨xl,miss⟩ := mem_sdiff.mp m
  refine ⟨xl,?_,cx⟩
  by_contra no
  apply miss
  refine mem_inter.mpr ⟨links_sub G U h xl,
    mem_filter.mpr ⟨links_core G U h xl,?_,fun _ => cx⟩⟩
  intro v hv
  rw [pair,mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl
  · obtain ⟨y,hy,xy⟩ := (mem_filter.mp xl).2
    exact fun e => e.2 y xy (mem_filter.mp hy).2
  exact no

private lemma missing_count (br : Bare G z h) :
    (links G U h).card ≤ (N G h ∩ kept G U z).card + spill G U z + (missed G U z h).card := by
  let L := (links G U h) \ (N G h ∩ kept G U z)
  let J := L \ missed G U z h
  have high (x : Fin n) (hx : x ∈ J) : x ∈ U \ N G z ∧ 1 ≤ c G x z - 2 := by
    obtain ⟨xl,xm⟩ := mem_sdiff.mp hx
    have xh := (mem_sdiff.mp xl).1
    have gap : ¬ c G z x ≤ 2 := fun p => xm (mem_filter.mpr ⟨xl,p⟩)
    rw [cc G x z]
    exact ⟨mem_sdiff.mpr ⟨links_core G U h xh,fun m =>
      br.2 x ((memN G).mp m) ((memN G).mp (links_sub G U h xh))⟩,by omega⟩
  have lim := sum_le_sum (s := J) (f := fun _ => (1 : ℕ)) (fun x hx => (high x hx).2)
  rw [sum_const,smul_eq_mul,mul_one] at lim
  have cap : J.card ≤ spill G U z := lim.trans (sum_le_sum_of_subset fun x hx => (high x hx).1)
  have cov : links G U h ⊆ ((N G h ∩ kept G U z) ∪ J) ∪ missed G U z h := by
    intro x hx
    by_cases ex : x ∈ N G h ∩ kept G U z
    · exact mem_union_left _ (mem_union_left _ ex)
    by_cases e : x ∈ missed G U z h
    · exact mem_union_right _ e
    exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx,ex⟩,e⟩))
  have := (card_le_card cov).trans (card_union_le _ _)
  have := card_union_le (N G h ∩ kept G U z) J
  omega

/-- Exchange both labels for the two single rows and every remaining
common row. There is space for at most one additional row. -/
private lemma few_missed (D : Data G U) (hd : (N G z).card = 12)
    (pair : N G z ∩ U = {h,k}) (hk : h ≠ k) (br : Bare G z h)
    (aa : a ∈ active G U z) (bb : b ∈ active G U z) (ab : a ≠ b)
    (ha : (N G z).filter (G.Adj a) = {h}) (hb : (N G z).filter (G.Adj b) = {h}) :
    (missed G U z h).card + (missed G U z k).card ≤ 1 := by
  have hn : h ∈ N G z := (mem_inter.mp (show h ∈ N G z ∩ U by rw [pair];simp)).1
  have kn : k ∈ N G z := (mem_inter.mp (show k ∈ N G z ∩ U by rw [pair];simp)).1
  have dis : Disjoint (missed G U z h) (missed G U z k) := by
    apply Finset.disjoint_left.mpr
    intro x xh xk
    have brx := (missed_pair G pair xh).2.1
    have xl := (missed_pair G (show N G z ∩ U = {k,h} by rw [pair,pair_comm]) xk).1
    obtain ⟨y,hy,xy⟩ := (mem_filter.mp xl).2
    exact brx.2 y xy (mem_filter.mp hy).2
  let M := missed G U z h ∪ missed G U z k
  have common (x : Fin n) (hx : x ∈ M) : (N G z).filter (G.Adj x) = {h,k} := by
    have c : G.Adj x h ∧ G.Adj x k ∧ c G z x ≤ 2 := by
      rcases mem_union.mp hx with m|m
      · obtain ⟨xl,brk,e⟩ := missed_pair G pair m
        exact ⟨((memN G).mp (links_sub G U h xl)).symm,brk.1,e⟩
      obtain ⟨xl,brh,e⟩ := missed_pair G
        (show N G z ∩ U = {k,h} by rw [pair,pair_comm]) m
      exact ⟨brh.1,((memN G).mp (links_sub G U k xl)).symm,e⟩
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨hn,c.1⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨kn,c.2.1⟩))) ?_
    simpa [hk,_root_.E151Bounded.c] using c.2.2
  let P := insert a (insert b M)
  let R := ((N G z).erase h).erase k
  have inv (x : Fin n) (hx : x ∈ P) :
      h ∈ (N G z).filter (G.Adj x) ∧ (N G z).filter (G.Adj x) ⊆ {h,k} := by
    rcases mem_insert.mp hx with rfl|hx
    · rw [ha];simp
    rcases mem_insert.mp hx with rfl|m
    · rw [hb];simp
    rw [common x m];simp
  have inc : P ⊆ N G h := fun x hx => (memN G).mpr (mem_filter.mp (inv x hx).1).2.symm
  have rs : R ⊆ N G z := (erase_subset _ _).trans (erase_subset _ _)
  have apart (x : Fin n) (hx : x ∈ P) (y : Fin n) (hy : y ∈ R) : ¬G.Adj x y := by
    intro e
    have bad := (inv x hx).2 (mem_filter.mpr ⟨rs hy,e⟩)
    rw [mem_insert,mem_singleton] at bad
    exact bad.elim (mem_erase.mp (mem_of_mem_erase hy)).1 (mem_erase.mp hy).1
  have disjoint : Disjoint P R :=
    Finset.disjoint_left.mpr fun x hp hr => br.2 x ((memN G).mp (rs hr)) ((memN G).mp (inc hp))
  have miss (x : Fin n) (e : (N G z).filter (G.Adj x) = {h}) : x ∉ M := by
    intro xm
    have m : k ∈ (N G z).filter (G.Adj x) := by rw [common x xm]; simp
    rw [e,mem_singleton] at m
    exact hk m.symm
  have safe := join G (neighbourhood G inc) (neighbourhood G rs) apart
  by_contra! large
  have size : 14 ≤ (P ∪ R).card := by
    rw [card_union_of_disjoint disjoint]
    unfold P R
    rw [card_insert_of_notMem (by simp [ab,miss a ha]),card_insert_of_notMem (miss b hb),
      card_erase_of_mem (mem_erase.mpr ⟨hk.symm,kn⟩),card_erase_of_mem hn,hd]
    unfold M
    rw [card_union_of_disjoint dis]
    omega
  obtain ⟨q,hq,sub⟩ := large_set G (d := 13) D.fail _ size
  exact safe q hq sub

private lemma row_count (T : Setup G W z h k a b) (bj : b ∈ slot G W z h) (ab : a ≠ b) :
    (N G h ∩ W).card + (N G k ∩ W).card ≤ 12 + (Setup.debits G W a b h k).card := by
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
  have tot := T.double_tally bj ab
  have sum : (({a,b} : Finset (Fin n)).filter (G.Adj h)).card +
      (({a,b} : Finset (Fin n)).filter (G.Adj k)).card ≤ 2 := by
    rw [card_filter,card_filter, sum_pair ab, sum_pair ab]
    split_ifs <;> first | omega | tauto
  omega

theorem same_bound (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 12)
    (ht : (N G z ∩ U).card = 2) (p : cross G U z = 0)
    (aa : a ∈ active G U z) (ba' : b ∈ active G U z) (ab : a ≠ b)
    (ha : (N G z).filter (G.Adj a) = {h}) (hb : (N G z).filter (G.Adj b) = {h}) :
    3 ≤ bareCore G U a + bareCore G U b + 2 * spill G U z := by
  have out (v : Fin n) (hv : v ∈ N G z ∩ U) : Bare G z v := by
    by_contra no
    have pos : 0 < cross G U z := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,no⟩⟩
    omega
  obtain ⟨am,i,hh,_,ax⟩ := active_in G aa
  have ih : i = h := singleton_inj.mp (ax.symm.trans ha)
  subst i
  obtain ⟨bm,j,hj,_,bx⟩ := active_in G ba'
  have pos : 0 < ((N G z ∩ U).erase h).card := by rw [card_erase_of_mem hh]; omega
  obtain ⟨k,ke⟩ := card_pos.mp pos
  obtain ⟨kh,kt⟩ := mem_erase.mp ke
  have pair : N G z ∩ U = {h,k} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset hh (singleton_subset_iff.mpr kt)) ?_
    simp [kh.symm,ht]
  let W := kept G U z
  have wu : W ⊆ U := filter_subset _ _
  have pairW : N G z ∩ W = N G z ∩ U := by
    refine Finset.Subset.antisymm (inter_subset_inter (Subset.refl _) wu) ?_
    intro x hx
    refine mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_filter.mpr ⟨(mem_inter.mp hx).2,?_,
      fun f => (f (mem_inter.mp hx).1).elim⟩⟩
    intro v hv br
    exact (out x hx).2 v ((memN G).mp (mem_inter.mp hv).1) br.1
  have aslot : a ∈ slot G W z h := mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp am).1,active_clean G aa,
      fun _ => by unfold c; rw [ax,card_singleton]; decide⟩,(mem_sdiff.mp am).2⟩,ax⟩
  have bslot : b ∈ slot G W z j := mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp bm).1,active_clean G ba',
      fun _ => by unfold c; rw [bx,card_singleton]; decide⟩,(mem_sdiff.mp bm).2⟩,bx⟩
  have clean (x : Fin n) (hx : x ∈ W) (v : Fin n) (hv : v ∈ N G z ∩ W) : ¬ Bare G x v :=
    (mem_filter.mp hx).2.1 v (pairW ▸ hv)
  have zw : z ∉ W := fun m => hz (wu m)
  have bf := slot_free_local G zw (Subset.refl W) clean (show j ∈ N G z ∩ W by rwa [pairW]) bslot
  have af := slot_free_local G zw (Subset.refl W) clean (show h ∈ N G z ∩ W by rwa [pairW]) aslot
  have same : h = j := singleton_inj.mp (hb.symm.trans bx)
  subst j
  ·
    have cov : ∀ x ∈ W, x ∈ freeSet G z → x = a ∨ x = b := by
      have hc : c G z a = 1 := by unfold c; rw [ax,card_singleton]
      have top := free_sperner G (d := 12) D.fail hd af
      rw [hc] at top
      have eq : ({a,b} : Finset (Fin n)) = freeSet G z := by
        refine eq_of_subset_of_card_le (insert_subset af (singleton_subset_iff.mpr bf)) ?_
        simpa [ab] using top
      intro x _ m
      simpa [← eq] using m
    have T : Setup G W z h k a b :=
      ⟨D.fail,zw,clean,hd,pairW.trans pair,kh.symm,fun v hv => out v (pairW ▸ hv),
        aslot,cov,fun x hx => (mem_filter.mp (mem_sdiff.mp hx).1).2.2 (mem_sdiff.mp hx).2⟩
    have first := missing_count G (U := U) (out h hh)
    have other := missing_count G (U := U) (out k kt)
    have r := few_missed G D hd pair kh.symm (out h hh) aa ba' ab ha hb
    have lo := D.core.eight h (mem_inter.mp hh).2
    have lo' := D.core.eight k (mem_inter.mp kt).2
    have count := row_count G T bslot ab
    have inc : Setup.debits G W a b h k ⊆
        ((N G a ∩ U).filter (Bare G a)) ∪ ((N G b ∩ U).filter (Bare G b)) := by
      intro x hx
      obtain ⟨r,pr⟩ := mem_filter.mp hx
      have xu : x ∈ U := by
        rcases mem_union.mp r with t|t <;> exact wu (mem_inter.mp (mem_sdiff.mp t).1).2
      rcases pr with br|br
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr br.1,xu⟩,br⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr br.1,xu⟩,br⟩)
    have pay : (Setup.debits G W a b h k).card ≤ bareCore G U a + bareCore G U b :=
      (card_le_card inc).trans (card_union_le _ _)
    unfold W at count pay
    omega

end E151Next.Frontier14.Slope.Pair
#print axioms E151Next.Frontier14.Slope.Pair.same_bound
