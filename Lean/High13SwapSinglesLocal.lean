import High13SwapSingles

namespace E151Next.Outside.Labels

open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U V : Finset (Fin n)} {z : Fin n}

lemma slot_free_local (zo : z ∉ U) (sub : V ⊆ U) (no : ∀ u ∈ V, ∀ v ∈ N G z ∩ U, ¬ Bare G u v)
    {x h : Fin n} (hh : h ∈ N G z ∩ U) (hx : x ∈ slot G V z h) :
    x ∈ freeSet G z := by
  obtain ⟨xv,xn⟩ := mem_sdiff.mp (mem_filter.mp hx).1
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun e => zo (e ▸ sub xv),
    fun zx => xn ((memN G).mpr zx)⟩,?_⟩
  rintro ⟨q,hq,inc⟩
  have xq : x ∈ q := by
    obtain ⟨a,aq,na⟩ := escapes_neighbor G z q hq
    rcases mem_insert.mp (inc aq) with rfl|an
    · exact aq
    exact (na ((memN G).mp an)).elim
  apply no x xv h hh
  refine ⟨slot_adj G hx,?_⟩
  intro w xw hw
  obtain ⟨a,aq,na⟩ := escapes_neighbor G w q hq
  have ax : a ≠ x := by rintro rfl; exact na xw.symm
  have eq := slot_own G hx ((mem_insert.mp (inc aq)).resolve_left ax)
    (hq.1.1 xq aq (Ne.symm ax))
  exact na (eq.symm ▸ hw.symm)

theorem singles_one_local (bad : ¬ G.cliqueTransversalNumber ≤ n - 13) (zo : z ∉ U)
    (sub : V ⊆ U) (no : ∀ u ∈ V, ∀ v ∈ V, ¬ Bare G u v)
    (label : ∀ u ∈ V, ∀ v ∈ N G z ∩ U, ¬ Bare G u v) (hd : (N G z).card = 11) :
    (∑ h ∈ N G z ∩ U, ((V \ N G z).filter (fun u => (N G z).filter (G.Adj u) = {h})).card) ≤ 2 ∧
    ((∑ h ∈ N G z ∩ U, ((V \ N G z).filter (fun u => (N G z).filter (G.Adj u) = {h})).card) = 2 →
      ∃ h ∈ N G z ∩ U, ((V \ N G z).filter (fun u => (N G z).filter (G.Adj u) = {h})).card = 2) := by
  rw [← pool_card]
  rcases (pool G U V z).eq_empty_or_nonempty with emp|⟨x,xp⟩
  · simp [emp]
  obtain ⟨h,hh,hx⟩ := mem_biUnion.mp xp
  have eq : pool G U V z = slot G V z h := by
    refine Subset.antisymm ?_ (fun _ a => mem_biUnion.mpr ⟨h,hh,a⟩)
    intro y hy
    by_cases xy : x = y
    · exact xy ▸ hx
    obtain ⟨k,hk,ky⟩ := mem_biUnion.mp hy
    have xv := (mem_sdiff.mp (mem_filter.mp hx).1).1
    have yv := (mem_sdiff.mp (mem_filter.mp ky).1).1
    obtain ⟨q,hq,inc,xq,yq⟩ := free_clique G (d := 11) bad hd (slot_free_local G zo sub label hh hx)
      (slot_free_local G zo sub label hk ky) xy
    obtain ⟨a,aq,ax,ay⟩ := extra_vertex G hq xq yq xy (no x xv y yv)
    have az := (mem_insert.mp ((mem_insert.mp (inc aq)).resolve_left ax)).resolve_left ay
    have ah := slot_own G hx az (hq.1.1 xq aq ax.symm)
    have ak := slot_own G ky az (hq.1.1 yq aq ay.symm)
    exact (ak.symm.trans ah) ▸ ky
  rw [eq]
  have cap := slot_cap G (V := V) bad (mem_inter.mp hh).1
  rw [hd] at cap
  exact ⟨cap,fun hcard => ⟨h,hh,hcard⟩⟩


structure SinglesData (U V : Finset (Fin n)) (z : Fin n) : Prop where
  bad : ¬ G.cliqueTransversalNumber ≤ n - 13
  zo : z ∉ U
  sub : V ⊆ U
  no : ∀ u ∈ V, ∀ v ∈ V, ¬ Bare G u v
  label : ∀ u ∈ V, ∀ v ∈ N G z ∩ U, ¬ Bare G u v
  hd : (N G z).card = 10

private structure Tri (a b c : Fin n) : Prop where
  ab : G.Adj a b
  ac : G.Adj a c
  bc : G.Adj b c
  no : ∀ w, G.Adj w a → G.Adj w b → ¬ G.Adj w c

private lemma tri_of {q : Finset (Fin n)} (hq : G.IsBigMaximalClique q)
    {a b c : Fin n} (aq : a ∈ q) (bq : b ∈ q) (cq : c ∈ q)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (sub : ∀ w ∈ q, w = a ∨ w = b ∨ w = c) : Tri G a b c := by
  refine ⟨hq.1.1 aq bq ab,hq.1.1 aq cq ac,hq.1.1 bq cq bc,?_⟩
  intro w wa wb wc
  obtain ⟨p,pq,miss⟩ := escapes_neighbor G w q hq
  rcases sub p pq with rfl|rfl|rfl
  · exact miss wa
  · exact miss wb
  exact miss wc

private lemma pair_safe (D : SinglesData G U V z) {x y h k : Fin n}
    (hh : h ∈ N G z ∩ U) (hk : k ∈ N G z ∩ U)
    (hx : x ∈ slot G V z h) (hy : y ∈ slot G V z k) (ne : h ≠ k) :
    Safe G (insert x (insert y (N G z))) := by
  intro q hq inc
  have xq : x ∈ q := by
    by_contra m
    apply (mem_filter.mp (slot_free_local G D.zo D.sub D.label hk hy)).2
    exact ⟨q,hq,fun _ ha => (mem_insert.mp (inc ha)).resolve_left (fun e => m (e ▸ ha))⟩
  have yq : y ∈ q := by
    by_contra m
    apply (mem_filter.mp (slot_free_local G D.zo D.sub D.label hh hx)).2
    refine ⟨q,hq,?_⟩
    intro a ha
    rcases mem_insert.mp (inc ha) with e|h
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem ((mem_insert.mp h).resolve_left (fun e => m (e ▸ ha)))
  have xy : x ≠ y := by rintro rfl; exact ne (slot_unique G hx hy)
  obtain ⟨a,aq,ax,ay⟩ := extra_vertex G hq xq yq xy
    (D.no x (mem_sdiff.mp (mem_filter.mp hx).1).1 y (mem_sdiff.mp (mem_filter.mp hy).1).1)
  have az := (mem_insert.mp ((mem_insert.mp (inc aq)).resolve_left ax)).resolve_left ay
  exact ne ((slot_own G hx az (hq.1.1 xq aq ax.symm)).symm.trans
    (slot_own G hy az (hq.1.1 yq aq ay.symm)))

private lemma triple (D : SinglesData G U V z) {x y r h k l : Fin n}
    (hh : h ∈ N G z ∩ U) (hk : k ∈ N G z ∩ U) (hl : l ∈ N G z ∩ U)
    (hx : x ∈ slot G V z h) (hy : y ∈ slot G V z k) (hr : r ∈ slot G V z l)
    (xy : x ≠ y) (hl' : h ≠ l) (kl' : k ≠ l) :
    Tri G x y r ∨ (h = k ∧ Tri G x y h) := by
  have xn := (mem_sdiff.mp (mem_filter.mp hx).1).2
  have yn := (mem_sdiff.mp (mem_filter.mp hy).1).2
  have rn := (mem_sdiff.mp (mem_filter.mp hr).1).2
  have xr : x ≠ r := by rintro rfl; exact hl' (slot_unique G hx hr)
  have yr : y ≠ r := by rintro rfl; exact kl' (slot_unique G hy hr)
  have big : 13 ≤ (insert x (insert y (insert r (N G z)))).card := by
    have mx : x ∉ insert y (insert r (N G z)) := by simp [xy,xr,xn]
    have my : y ∉ insert r (N G z) := by simp [yr,yn]
    rw [card_insert_of_notMem mx,card_insert_of_notMem my,card_insert_of_notMem rn,D.hd]
  obtain ⟨q,hq,inc⟩ := large_set G (d := 12) D.bad _ big
  have xq : x ∈ q := by
    by_contra m
    exact pair_safe G D hk hl hy hr kl' q hq
      (fun _ ha => (mem_insert.mp (inc ha)).resolve_left (fun e => m (e ▸ ha)))
  have yq : y ∈ q := by
    by_contra m
    apply pair_safe G D hh hl hx hr hl' q hq
    intro a ha
    rcases mem_insert.mp (inc ha) with e|a'
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem ((mem_insert.mp a').resolve_left (fun e => m (e ▸ ha)))
  have rem (a : Fin n) (aq : a ∈ q) (ax : a ≠ x) (ay : a ≠ y) :
      a = r ∨ a ∈ N G z :=
    mem_insert.mp ((mem_insert.mp ((mem_insert.mp (inc aq)).resolve_left ax)).resolve_left ay)
  by_cases rq : r ∈ q
  · left
    apply tri_of G hq xq yq rq xy xr yr
    intro a aq
    by_cases ax : a = x
    · exact .inl ax
    by_cases ay : a = y
    · exact .inr (.inl ay)
    refine .inr (.inr ?_)
    by_contra ar
    have an := (rem a aq ax ay).resolve_left ar
    exact hl' ((slot_own G hx an (hq.1.1 xq aq (Ne.symm ax))).symm.trans
      (slot_own G hr an (hq.1.1 rq aq (Ne.symm ar))))
  obtain ⟨a,aq,ax,ay⟩ := extra_vertex G hq xq yq xy
    (D.no x (mem_sdiff.mp (mem_filter.mp hx).1).1 y (mem_sdiff.mp (mem_filter.mp hy).1).1)
  have an := (rem a aq ax ay).resolve_left (fun e => rq (e ▸ aq))
  have ah := slot_own G hx an (hq.1.1 xq aq ax.symm)
  have ak := slot_own G hy an (hq.1.1 yq aq ay.symm)
  right
  refine ⟨ah.symm.trans ak,tri_of G hq xq yq (ah ▸ aq) xy (slot_adj G hx).ne
    (fun e => ay (ah.trans e.symm)) ?_⟩
  intro b bq
  by_cases bx : b = x
  · exact .inl bx
  by_cases by' : b = y
  · exact .inr (.inl by')
  have bn := (rem b bq bx by').resolve_left (fun e => rq (e ▸ bq))
  exact .inr (.inr (slot_own G hx bn (hq.1.1 xq bq (Ne.symm bx))))

private lemma distinct_tri (D : SinglesData G U V z) {x y r h k l : Fin n}
    (hh : h ∈ N G z ∩ U) (hk : k ∈ N G z ∩ U) (hl : l ∈ N G z ∩ U)
    (hx : x ∈ slot G V z h) (hy : y ∈ slot G V z k) (hr : r ∈ slot G V z l)
    (hk' : h ≠ k) (hl' : h ≠ l) (kl' : k ≠ l) : Tri G x y r := by
  have xy : x ≠ y := by rintro rfl; exact hk' (slot_unique G hx hy)
  exact (triple G D hh hk hl hx hy hr xy hl' kl').resolve_right (fun p => hk' p.1)

private lemma few_slots (D : SinglesData G U V z) {h k : Fin n}
    (hh : h ∈ N G z ∩ U) (hk : k ∈ N G z ∩ U) (ne : h ≠ k)
    {r : Fin n} (hr : r ∈ slot G V z k) : (slot G V z h).card ≤ 2 := by
  by_contra! big
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (slot G V z h).card by omega)
  have two : 1 < ((slot G V z h).erase x).card := by rw [card_erase_of_mem hx]; omega
  obtain ⟨y,w,hy,hw,yw⟩ := one_lt_card_iff.mp two
  obtain ⟨yx,hy⟩ := mem_erase.mp hy
  obtain ⟨wx,hw⟩ := mem_erase.mp hw
  have a := triple G D hh hh hk hx hy hr yx.symm ne ne
  have b := triple G D hh hh hk hx hw hr wx.symm ne ne
  have c' := triple G D hh hh hk hy hw hr yw ne ne
  have xy := a.elim (fun h => h.ab) (fun h => h.2.ab)
  have xw := b.elim (fun h => h.ab) (fun h => h.2.ab)
  have yw' := c'.elim (fun h => h.ab) (fun h => h.2.ab)
  have one := a.resolve_right (fun h => h.2.no w xw.symm yw'.symm (slot_adj G hw))
  have two' := b.resolve_right (fun h => h.2.no y xy.symm yw' (slot_adj G hy))
  exact one.no w xw.symm yw'.symm two'.bc

theorem singles_two_local (bad : ¬ G.cliqueTransversalNumber ≤ n - 13) (zo : z ∉ U)
    (sub : V ⊆ U) (no : ∀ u ∈ V, ∀ v ∈ V, ¬ Bare G u v)
    (label : ∀ u ∈ V, ∀ v ∈ N G z ∩ U, ¬ Bare G u v) (hd : (N G z).card = 10) :
    (∑ h ∈ N G z ∩ U, ((V \ N G z).filter (fun u => (N G z).filter (G.Adj u) = {h})).card) ≤ 4 := by
  let D : SinglesData G U V z := ⟨bad,zo,sub,no,label,hd⟩
  let L := (N G z ∩ U).filter fun h => (slot G V z h).Nonempty
  rw [← pool_card]
  have lp : pool G U V z ⊆ L.biUnion (slot G V z) := by
    intro x hx
    obtain ⟨h,hn,hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨h,mem_filter.mpr ⟨hn,x,hx⟩,hx⟩
  have bound := (card_le_card lp).trans card_biUnion_le
  by_cases small : L.card ≤ 1
  · have h := bound.trans (sum_le_sum (g := fun _ => 13 - (N G z).card)
      (fun _ a => slot_cap G bad (mem_inter.mp (mem_filter.mp a).1).1))
    rw [sum_const,smul_eq_mul,hd] at h
    omega
  obtain ⟨h,k,hh,hk,hk'⟩ := one_lt_card_iff.mp (lt_of_not_ge small)
  obtain ⟨ht,x,hx⟩ := mem_filter.mp hh
  obtain ⟨kt,y,hy⟩ := mem_filter.mp hk
  by_cases pair : L.card ≤ 2
  · have each (j : Fin n) (hj : j ∈ L) : (slot G V z j).card ≤ 2 := by
      by_cases jh : j = h
      · subst j
        exact few_slots G D ht kt hk' hy
      exact few_slots G D (mem_filter.mp hj).1 ht jh hx
    have le := bound.trans (sum_le_sum each)
    rw [sum_const,smul_eq_mul] at le
    omega
  have ne : ((L.erase h).erase k).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem (mem_erase.mpr ⟨hk'.symm,hk⟩),card_erase_of_mem hh]
    omega
  obtain ⟨l,hl⟩ := ne
  obtain ⟨lk,hl⟩ := mem_erase.mp hl
  obtain ⟨lh,hl⟩ := mem_erase.mp hl
  obtain ⟨lt',r,hr⟩ := mem_filter.mp hl
  have tri := distinct_tri G D ht kt lt' hx hy hr hk' lh.symm lk.symm
  have adj {a b i j : Fin n} (hi : i ∈ N G z ∩ U) (hj : j ∈ N G z ∩ U)
      (ha : a ∈ slot G V z i) (hb : b ∈ slot G V z j) (ab : a ≠ b) : G.Adj a b := by
    have other : ∃ v ∈ L, i ≠ v ∧ j ≠ v := by
      by_contra! all
      have inc : L ⊆ ({i,j} : Finset (Fin n)) := by
        intro v hv
        by_cases iv : i = v
        · exact mem_insert.mpr (.inl iv.symm)
        exact mem_insert.mpr (.inr (mem_singleton.mpr (all v hv iv).symm))
      have le : L.card ≤ 2 := (card_le_card inc).trans ((card_insert_le i {j}).trans (by simp))
      exact pair le
    obtain ⟨v,hv,iv,jv⟩ := other
    obtain ⟨vt,t,tt⟩ := mem_filter.mp hv
    exact (triple G D hi hj vt ha hb tt ab iv jv).elim (fun h => h.ab) (fun h => h.2.ab)
  have inc : pool G U V z ⊆ ({x,y,r} : Finset (Fin n)) := by
    intro w hw
    obtain ⟨j,hj,wj⟩ := mem_biUnion.mp hw
    by_contra no
    simp only [mem_insert,mem_singleton,not_or] at no
    exact tri.no w (adj hj ht wj hx no.1) (adj hj kt wj hy no.2.1) (adj hj lt' wj hr no.2.2)
  have le := card_le_card inc
  have h3 := card_insert_le x ({y,r} : Finset (Fin n))
  have h2 := card_insert_le y ({r} : Finset (Fin n))
  rw [card_singleton] at h2
  omega

theorem singles_two (bad : ¬ G.cliqueTransversalNumber ≤ n - 13) (zo : z ∉ U)
    (sub : V ⊆ U) (no : ∀ u ∈ V, ∀ v ∈ U, ¬ Bare G u v) (hd : (N G z).card = 10) :
    (∑ h ∈ N G z ∩ U, ((V \ N G z).filter (fun u => (N G z).filter (G.Adj u) = {h})).card) ≤ 4 :=
  singles_two_local G bad zo sub (fun u hu v hv => no u hu v (sub hv))
    (fun u hu v hv => no u hu v (mem_inter.mp hv).2) hd


theorem singles_zero_local (bad : ¬ G.cliqueTransversalNumber ≤ n - 13) (zo : z ∉ U)
    (sub : V ⊆ U) (label : ∀ u ∈ V, ∀ v ∈ N G z ∩ U, ¬ Bare G u v) (hd : (N G z).card = 12) :
    (∑ h ∈ N G z ∩ U, ((V \ N G z).filter (fun u => (N G z).filter (G.Adj u) = {h})).card) = 0 := by
  rw [← pool_card]
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x xp
  obtain ⟨h,hh,hx⟩ := mem_biUnion.mp xp
  have xn := (mem_sdiff.mp (mem_filter.mp hx).1).2
  exact (mem_filter.mp (slot_free_local G zo sub label hh hx)).2
    (large_set G (d := 12) bad _ (by rw [card_insert_of_notMem xn,hd]))

/-- Each usable single path is paid for by twice the exterior
shortfall. A deficit of at least two costs strictly more than the
number of such paths whenever at least one label occurs. -/
theorem singles_weighted (bad : ¬ G.cliqueTransversalNumber ≤ n - 13) (zo : z ∉ U)
    (sub : V ⊆ U) (label : ∀ u ∈ V, ∀ v ∈ N G z ∩ U, ¬ Bare G u v) (hd : (N G z).card ≤ 12) :
    (∑ h ∈ N G z ∩ U, ((V \ N G z).filter (fun u => (N G z).filter (G.Adj u) = {h})).card) +
      (11 - (N G z).card) * (N G z ∩ U).card ≤ 2 * (12 - (N G z).card) * (N G z ∩ U).card := by
  by_cases full : (N G z).card = 12
  · rw [singles_zero_local G bad zo sub label full,full]
    simp
  have le := singles_cap_raw G bad U V z
  refine (Nat.add_le_add_right le _).trans ?_
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)


end E151Next.Outside.Labels
#print axioms E151Next.Outside.Labels.singles_one_local
#print axioms E151Next.Outside.Labels.singles_two_local
#print axioms E151Next.Outside.Labels.singles_two
