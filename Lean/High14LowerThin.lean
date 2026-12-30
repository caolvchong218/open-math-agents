import High14LowerRatio

namespace E151Next.Frontier14.Slope.Thin
open E151Next.NearFlow (bareCore cross spill rough)
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U V : Finset (Fin n)} {z : Fin n}

/- Retain the multiplicities in the four-row bound for two exchanges. -/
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

private lemma pair_safe (D : SinglesData14 G U V z) {x y h k : Fin n}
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

private lemma triple (D : SinglesData14 G U V z) {x y r h k l : Fin n}
    (hh : h ∈ N G z ∩ U) (hk : k ∈ N G z ∩ U) (hl : l ∈ N G z ∩ U)
    (hx : x ∈ slot G V z h) (hy : y ∈ slot G V z k) (hr : r ∈ slot G V z l)
    (xy : x ≠ y) (hl' : h ≠ l) (kl' : k ≠ l) :
    Tri G x y r ∨ (h = k ∧ Tri G x y h) := by
  have xn := (mem_sdiff.mp (mem_filter.mp hx).1).2
  have yn := (mem_sdiff.mp (mem_filter.mp hy).1).2
  have rn := (mem_sdiff.mp (mem_filter.mp hr).1).2
  have xr : x ≠ r := by rintro rfl; exact hl' (slot_unique G hx hr)
  have yr : y ≠ r := by rintro rfl; exact kl' (slot_unique G hy hr)
  have big : 14 ≤ (insert x (insert y (insert r (N G z)))).card := by
    have mx : x ∉ insert y (insert r (N G z)) := by simp [xy,xr,xn]
    have my : y ∉ insert r (N G z) := by simp [yr,yn]
    rw [card_insert_of_notMem mx,card_insert_of_notMem my,card_insert_of_notMem rn,D.hd]
  obtain ⟨q,hq,inc⟩ := large_set G (d := 13) D.bad _ big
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

private lemma distinct_tri (D : SinglesData14 G U V z) {x y r h k l : Fin n}
    (hh : h ∈ N G z ∩ U) (hk : k ∈ N G z ∩ U) (hl : l ∈ N G z ∩ U)
    (hx : x ∈ slot G V z h) (hy : y ∈ slot G V z k) (hr : r ∈ slot G V z l)
    (hk' : h ≠ k) (hl' : h ≠ l) (kl' : k ≠ l) : Tri G x y r := by
  have xy : x ≠ y := by rintro rfl; exact hk' (slot_unique G hx hy)
  exact (triple G D hh hk hl hx hy hr xy hl' kl').resolve_right (fun p => hk' p.1)

private lemma few_slots (D : SinglesData14 G U V z) {h k : Fin n}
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

private lemma missing (D : SinglesData14 G U V z)
    {h k y : Fin n} (ht : h ∈ N G z ∩ U) (kt : k ∈ N G z ∩ U)
    (hk : h ≠ k) (hs : (slot G V z h).card = 2) (ks : (slot G V z k).card = 2)
    (yh : G.Adj y h) : ∃ a ∈ slot G V z h, ¬ G.Adj y a := by
  by_contra! full
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp hs
  obtain ⟨i,j,ij,eq'⟩ := card_eq_two.mp ks
  have ah : a ∈ slot G V z h := by rw [eq]; simp
  have bh : b ∈ slot G V z h := by rw [eq]; simp
  have ik : i ∈ slot G V z k := by rw [eq']; simp
  have jk : j ∈ slot G V z k := by rw [eq']; simp
  have ni : ¬ Tri G a b h := fun tr => tr.no y (full a ah) (full b bh) yh
  have t1 := (triple G D ht ht kt ah bh ik ab hk hk).resolve_right (fun p => ni p.2)
  have t2 := (triple G D ht ht kt ah bh jk ab hk hk).resolve_right (fun p => ni p.2)
  have edge := (triple G D kt kt ht ik jk ah ij hk.symm hk.symm).elim
    (fun t => t.ab) (fun t => t.2.ab)
  exact t1.no j t2.ac.symm t2.bc.symm edge.symm



private lemma saturated (D : SinglesData14 G U V z) (many : 4 ≤ (pool G U V z).card) :
    ∃ h ∈ N G z ∩ U, ∃ k ∈ N G z ∩ U, h ≠ k ∧
      (slot G V z h).card = 2 ∧ (slot G V z k).card = 2 := by
  have bad := D.bad
  have hd := D.hd
  let L := (N G z ∩ U).filter fun h => (slot G V z h).Nonempty
  have lp : pool G U V z ⊆ L.biUnion (slot G V z) := by
    intro x hx
    obtain ⟨h,hn,hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨h,mem_filter.mpr ⟨hn,x,hx⟩,hx⟩
  have bound := (card_le_card lp).trans card_biUnion_le
  by_cases small : L.card ≤ 1
  · have h := bound.trans (sum_le_sum (g := fun _ => 14 - (N G z).card)
      (fun _ a => slot_cap14 G bad (mem_inter.mp (mem_filter.mp a).1).1))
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
    have lc : L = {h,k} := by
      symm
      exact eq_of_subset_of_card_le (insert_subset hh (singleton_subset_iff.mpr hk))
        (by simp [hk',pair])
    have le := each h hh
    have lt := each k hk
    rw [lc,sum_pair hk'] at bound
    exact ⟨h,ht,k,kt,hk',by omega,by omega⟩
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



variable {h k x y w a b : Fin n}

/-- The auxiliary witnesses other than a label itself. -/
noncomputable def aux (U : Finset (Fin n)) (z h : Fin n) :=
  ((N G z).erase h).filter fun w => ∃ x ∈ links G U h, G.Adj x w

lemma aux_many (D : Data G U) (ht : h ∈ N G z ∩ U) (b : Bare G z h) :
    (N G z).card ≤ 6 + (aux G U z h).card := by
  let L := links G U h
  let R := (N G z).erase h \ aux G U z h
  have sub : R ⊆ N G z := sdiff_subset.trans (erase_subset _ _)
  have dis : Disjoint L R := Finset.disjoint_left.mpr fun v vl vr =>
    b.2 v ((memN G).mp (sub vr)) ((memN G).mp (links_sub G U h vl))
  have size : R.card + (aux G U z h).card = (N G z).card - 1 := by
    unfold R
    rw [card_sdiff_of_subset (show aux G U z h ⊆ (N G z).erase h from filter_subset _ _)]
    have := card_le_card (show aux G U z h ⊆ (N G z).erase h from filter_subset _ _)
    rw [card_erase_of_mem (mem_inter.mp ht).1] at this ⊢
    omega
  by_contra! miss
  have big : 14 ≤ (L ∪ R).card := by
    rw [card_union_of_disjoint dis]
    have sz : 8 ≤ L.card := D.core.eight h (mem_inter.mp ht).2
    omega
  obtain ⟨q,hq,sq⟩ := large_set G (d := 13) D.fail _ big
  refine join G (neighbourhood G (links_sub G U h)) (neighbourhood G sub) ?_ q hq sq
  intro x hx w hw xw
  exact (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨(mem_sdiff.mp hw).1,x,hx,xw⟩)

/-- At degree eleven, a row through h with a second witness w cannot
make a maximal clique unless it uses w. -/
private lemma must_use (D : SinglesData14 G U V z)
    (clean : ∀ u ∈ V, ∀ v ∈ U, ¬ Bare G u v)
    (hh : h ∈ N G z ∩ U) (kk : k ∈ N G z ∩ U) (hk : h ≠ k)
    (br : Bare G z h) (xh : x ∈ links G U h) (wn : w ∈ N G z) (wh : w ≠ h)
    (xw : G.Adj x w) (cap : c G z x ≤ 2)
    (ah : a ∈ slot G V z h) (bk : b ∈ slot G V z k)
    (xa : ¬G.Adj x a) (xb : G.Adj x k → ¬G.Adj x b)
    {q : Finset (Fin n)} (hq : G.IsBigMaximalClique q) (xq : x ∈ q)
    (sq : q ⊆ insert a (insert b (insert x (N G z)))) :
    w ∈ q ∧ Bare G x w := by
  have hx := (memN G).mp (links_sub G U h xh)
  have xu := links_core G U h xh
  have hw : ¬G.Adj h w := br.2 w ((memN G).mp wn)
  have prop : (N G z).filter (G.Adj x) = {h,w} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset
      (mem_filter.mpr ⟨(mem_inter.mp hh).1,hx.symm⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨wn,xw⟩))) ?_
    simpa [wh.symm,c] using cap
  have part {v : Fin n} (vq : v ∈ q) (vx : v ≠ x) : v = b ∨ v = h ∨ v = w := by
    have xv := hq.1.1 xq vq vx.symm
    obtain e | m := mem_insert.mp (sq vq)
    · exact (xa (e ▸ xv)).elim
    obtain rfl|m := mem_insert.mp m
    · exact .inl rfl
    have hm := mem_filter.mpr ⟨(mem_insert.mp m).resolve_left vx,xv⟩
    rw [prop,mem_insert,mem_singleton] at hm
    exact .inr hm
  have pair {i j : Fin n} (iq : i ∈ q) (jq : j ∈ q)
      (ix : i ≠ x) (jx : j ≠ x) (ij : i ≠ j) : False := by
    have no_b {i j : Fin n} (iq : i ∈ q) (jq : j ∈ q)
        (ix : i ≠ x) (jx : j ≠ x) (ij : i ≠ j) (bi : i = b) : False := by
      subst i
      have jn : j ∈ N G z := by
        rcases part jq jx with e|e|e
        · exact (ij e.symm).elim
        · exact e.symm ▸ (mem_inter.mp hh).1
        exact e.symm ▸ wn
      have jk := slot_own G bk jn (hq.1.1 iq jq ij)
      exact xb (jk ▸ hq.1.1 xq jq jx.symm) (hq.1.1 xq iq ix.symm)
    have ir := (part iq ix).resolve_left (no_b iq jq ix jx ij)
    have jr := (part jq jx).resolve_left (no_b jq iq jx ix ij.symm)
    have edge := hq.1.1 iq jq ij
    rcases ir with rfl|rfl <;> rcases jr with rfl|rfl <;>
      first | exact ij rfl | exact hw edge | exact hw edge.symm
  obtain ⟨v,vm⟩ := card_pos.mp (show 0 < (q.erase x).card by
    rw [card_erase_of_mem xq];have := hq.2; omega)
  obtain ⟨vx,vq⟩ := mem_erase.mp vm
  have bare : Bare G x v := by
    refine ⟨hq.1.1 xq vq vx.symm,?_⟩
    intro u xu vu
    obtain ⟨r,rq,miss⟩ := escapes_neighbor G u q hq
    by_cases rx : r=x
    · exact miss (rx.symm ▸ xu.symm)
    by_cases rv : r=v
    · exact miss (rv.symm ▸ vu.symm)
    exact pair rq vq rx vx rv
  rcases part vq vx with e|e|e
  · subst v
    exact (clean b (mem_sdiff.mp (mem_filter.mp bk).1).1 x xu (bare_reverse G bare)).elim
  · subst v
    obtain ⟨r,rt,rx⟩ := (mem_filter.mp xh).2
    exact (bare.2 r rx (mem_filter.mp rt).2).elim
  exact e ▸ And.intro vq bare


private lemma split_choice (D : SinglesData14 G U V z)
    (hh : h ∈ N G z ∩ U) (kk : k ∈ N G z ∩ U) (hk : h ≠ k)
    (hs : (slot G V z h).card = 2) (ks : (slot G V z k).card = 2)
    (xh : x ∈ links G U h) (wn : w ∈ N G z) (wh : w ≠ h)
    (xw : G.Adj x w) :
    ∃ a ∈ slot G V z h, ¬ G.Adj x a ∧ a ≠ x := by
  obtain ⟨a,ah,xa⟩ := missing G D hh kk hk hs ks
    ((memN G).mp (links_sub G U h xh)).symm
  refine ⟨a,ah,xa,?_⟩
  rintro rfl
  exact wh (slot_own G ah wn xw)

private lemma pair_force (D : SinglesData14 G U V z)
    (clean : ∀ u ∈ V, ∀ v ∈ U, ¬ Bare G u v)
    (hh : h ∈ N G z ∩ U) (kk : k ∈ N G z ∩ U) (hk : h ≠ k)
    (hs : (slot G V z h).card = 2) (ks : (slot G V z k).card = 2)
    (br : Bare G z h) (xh : x ∈ links G U h) (wn : w ∈ N G z) (wh : w ≠ h)
    (xw : G.Adj x w) (cap : c G z x ≤ 2) : Bare G x w := by
  obtain ⟨a,ah,xa,ax⟩ := split_choice G D hh kk hk hs ks xh wn wh xw
  obtain ⟨b,bk,xb⟩ : ∃ b ∈ slot G V z k, G.Adj x k → ¬G.Adj x b := by
    by_cases e : G.Adj x k
    · obtain ⟨b,bk,no⟩ := missing G D kk hh hk.symm ks hs e
      exact ⟨b,bk,fun _ => no⟩
    obtain ⟨b,bk⟩ := card_pos.mp (show 0 < (slot G V z k).card by omega)
    exact ⟨b,bk,fun h => (e h).elim⟩
  have hx := (memN G).mp (links_sub G U h xh)
  have ab : a ≠ b := by rintro rfl; exact hk (slot_unique G ah bk)
  have bx : b ≠ x := by rintro rfl; exact hk (slot_own G bk (mem_inter.mp hh).1 hx.symm)
  have an := (mem_sdiff.mp (mem_filter.mp ah).1).2
  have bn := (mem_sdiff.mp (mem_filter.mp bk).1).2
  have xn : x ∉ N G z := fun m => br.2 x ((memN G).mp m) hx
  have big : 14 ≤ (insert a (insert b (insert x (N G z)))).card := by
    simp [ab,ax,bx,an,bn,xn,D.hd]
  obtain ⟨q,hq,sq⟩ := large_set G (d := 13) D.bad _ big
  have xq : x ∈ q := by
    by_contra no
    refine pair_safe G D hh kk ah bk hk q hq ?_
    intro u uq
    have ux : u ≠ x := fun e => no (e ▸ uq)
    have ins := sq uq
    simp only [mem_insert,ux,false_or] at ins ⊢
    exact ins
  exact (must_use G D clean hh kk hk br xh wn wh xw cap ah bk xa xb hq xq sq).2

private lemma aux_disjoint (D : SinglesData14 G U V z)
    (clean : ∀ u ∈ V, ∀ v ∈ U, ¬ Bare G u v)
    (hh : h ∈ N G z ∩ U) (kk : k ∈ N G z ∩ U) (hk : h ≠ k)
    (hs : (slot G V z h).card = 2) (ks : (slot G V z k).card = 2)
    (bh : Bare G z h) (bk : Bare G z k)
    (cap : ∀ u ∈ U \ N G z, c G z u ≤ 2)
    (hclear : ∀ u ∈ U, ¬ Bare G h u) (kclear : ∀ u ∈ U, ¬ Bare G k u)
    (wh : w ∈ aux G U z h) (wk : w ∈ aux G U z k) : False := by
  obtain ⟨wm,x,xh,xw⟩ := mem_filter.mp wh
  obtain ⟨vm,y,yk,yw⟩ := mem_filter.mp wk
  obtain ⟨nh,wn⟩ := mem_erase.mp wm
  have nk := (mem_erase.mp vm).1
  have hx := (memN G).mp (links_sub G U h xh)
  have ky := (memN G).mp (links_sub G U k yk)
  have xn : x ∉ N G z := fun m => bh.2 x ((memN G).mp m) hx
  have yn : y ∉ N G z := fun m => bk.2 y ((memN G).mp m) ky
  have cx := cap x (mem_sdiff.mpr ⟨links_core G U h xh,xn⟩)
  have cy := cap y (mem_sdiff.mpr ⟨links_core G U k yk,yn⟩)
  have nok : ¬ G.Adj x k := by
    intro xk
    exact kclear x (links_core G U h xh) (bare_reverse G
      (pair_force G D clean hh kk hk hs ks bh xh (mem_inter.mp kk).1 hk.symm xk cx))
  have noh : ¬ G.Adj y h := by
    intro yh
    exact hclear y (links_core G U k yk) (bare_reverse G
      (pair_force G D clean kk hh hk.symm ks hs bk yk (mem_inter.mp hh).1 hk yh cy))
  have xy : x ≠ y := by rintro rfl;exact nok ky.symm
  have noxy : ¬ G.Adj x y := fun e =>
    (pair_force G D clean hh kk hk hs ks bh xh wn nh xw cx).2 y e yw.symm
  obtain ⟨a,as',xa,ax⟩ := split_choice G D hh kk hk hs ks xh wn nh xw
  obtain ⟨b,bs,yb,by'⟩ := split_choice G D kk hh hk.symm ks hs yk wn nk yw
  have ay : a ≠ y := by rintro rfl; exact noh (slot_adj G as')
  have bx : b ≠ x := by rintro rfl; exact nok (slot_adj G bs)
  have ab : a ≠ b := by rintro rfl; exact hk (slot_unique G as' bs)
  let R := (N G z).erase w
  have big : 14 ≤ (insert a (insert b (insert x (insert y R)))).card := by
    have an := (mem_sdiff.mp (mem_filter.mp as').1).2
    have bn := (mem_sdiff.mp (mem_filter.mp bs).1).2
    simp [R,ab,ax,ay,bx,by',xy,an,bn,xn,yn,card_erase_of_mem wn,D.hd]
  obtain ⟨q,hq,inc⟩ := large_set G (d := 13) D.bad _ big
  have rem {v : Fin n} (vq : v ∈ q) : v = a ∨ v = b ∨ v = x ∨ v = y ∨ v ∈ R := by
    simpa only [mem_insert] using inc vq
  have wq : w ∉ q := by
    intro m
    rcases rem m with e|e|e|e|e
    · exact (mem_sdiff.mp (mem_filter.mp as').1).2 (e ▸ wn)
    · exact (mem_sdiff.mp (mem_filter.mp bs).1).2 (e ▸ wn)
    · exact xn (e ▸ wn)
    · exact yn (e ▸ wn)
    exact (mem_erase.mp e).1 rfl
  have xq : x ∉ q := by
    intro m
    refine wq (must_use G D clean hh kk hk bh xh wn nh xw cx as' bs xa
      (fun v => (nok v).elim) hq m ?_).1
    intro v vq
    simp only [mem_insert]
    rcases rem vq with e|e|e|e|e
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr (.inl e))
    · exact (noxy (hq.1.1 m (e ▸ vq) xy)).elim
    exact .inr (.inr (.inr (mem_of_mem_erase e)))
  have yq : y ∉ q := by
    intro m
    refine wq (must_use G D clean kk hh hk.symm bk yk wn nk yw cy bs as' yb
      (fun v => (noh v).elim) hq m ?_).1
    intro v vq
    simp only [mem_insert]
    rcases rem vq with e|e|e|e|e
    · exact .inr (.inl e)
    · exact .inl e
    · exact (xq (e ▸ vq)).elim
    · exact .inr (.inr (.inl e))
    exact .inr (.inr (.inr (mem_of_mem_erase e)))
  apply pair_safe G D hh kk as' bs hk q hq
  intro v vq
  simp only [mem_insert]
  rcases rem vq with e|e|e|e|e
  · exact .inl e
  · exact .inr (.inl e)
  · exact (xq (e ▸ vq)).elim
  · exact (yq (e ▸ vq)).elim
  exact .inr (.inr (mem_of_mem_erase e))

theorem thin_four (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 11)
    (sub : V ⊆ U) (clean : ∀ u ∈ V, ∀ v ∈ U, ¬ Bare G u v)
    (labels : ∀ h ∈ N G z ∩ U, ∀ v ∈ U, ¬ Bare G h v)
    (p : cross G U z = 0) (e : spill G U z = 0) :
    (pool G U V z).card ≤ 3 := by
  have dat : SinglesData14 G U V z := ⟨D.fail,hz,sub,
    fun x hx y hy => clean x hx y (sub hy),
    fun x hx y hy => clean x hx y (mem_inter.mp hy).2,hd⟩
  by_contra! many
  obtain ⟨h,hh,k,kk,hk,hs,ks⟩ := saturated G dat many
  have out (x : Fin n) (hx : x ∈ N G z ∩ U) : Bare G z x := by
    by_contra no
    have : 0 < cross G U z := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,no⟩⟩
    omega
  have cap (x : Fin n) (hx : x ∈ U \ N G z) : c G z x ≤ 2 := by
    have le : c G x z - 2 ≤ spill G U z := single_le_sum (f := fun u => c G u z - 2)
      (fun _ _ => Nat.zero_le _) hx
    rw [cc G x z] at le
    omega
  have dis : Disjoint (aux G U z h) (aux G U z k) :=
    Finset.disjoint_left.mpr fun _ => aux_disjoint G dat clean hh kk hk hs ks
      (out h hh) (out k kk) cap (labels h hh) (labels k kk)
  have contain {i j : Fin n} (hi : i ∈ N G z ∩ U) (hj : j ∈ N G z ∩ U) (ne : i ≠ j)
      (si : (slot G V z i).card = 2) (sj : (slot G V z j).card = 2) :
      aux G U z i ⊆ N G z \ ({h,k} : Finset (Fin n)) := by
    intro w hw
    obtain ⟨mw,x,xl,xw⟩ := mem_filter.mp hw
    obtain ⟨wi,wn⟩ := mem_erase.mp mw
    refine mem_sdiff.mpr ⟨wn,?_⟩
    intro wm
    have wt : w ∈ N G z ∩ U := by
      rcases mem_insert.mp wm with e|e
      · exact e.symm ▸ hh
      exact (mem_singleton.mp e).symm ▸ kk
    have xu := links_core G U i xl
    have xn : x ∉ N G z := fun m =>
      (out i hi).2 x ((memN G).mp m) ((memN G).mp (links_sub G U i xl))
    exact labels w wt x xu (bare_reverse G (pair_force G dat clean hi hj ne si sj (out i hi)
      xl wn wi xw (cap x (mem_sdiff.mpr ⟨xu,xn⟩))))
  have tot := card_le_card (union_subset (contain hh kk hk hs ks) (contain kk hh hk.symm ks hs))
  have inc := insert_subset (mem_inter.mp hh).1 (singleton_subset_iff.mpr (mem_inter.mp kk).1)
  rw [card_union_of_disjoint dis,card_sdiff_of_subset inc,card_pair hk,hd] at tot
  have := aux_many G D hh (out h hh)
  have := aux_many G D kk (out k kk)
  omega



/-- With two deficient units, three rows on one label prevent even
a single row on another label if there are no bare edges among them. -/
theorem not_three_plus_one (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 11)
    (hh : h ∈ N G z ∩ U) (kk : k ∈ N G z ∩ U) (hk : h ≠ k)
    (hs : (slot G (active G U z) z h).card = 3)
    (bk : b ∈ slot G (active G U z) z k) :
    ∃ a ∈ slot G (active G U z) z h, Bare G b a := by
  by_contra! miss
  let A := slot G (active G U z) z h
  let W := insert b A
  have sub : W ⊆ active G U z := by
    refine insert_subset (mem_sdiff.mp (mem_filter.mp bk).1).1 ?_
    exact fun _ m => (mem_sdiff.mp (mem_filter.mp m).1).1
  have no : ∀ x ∈ W, ∀ y ∈ W, ¬ Bare G x y := by
    intro x xm y ym xy
    rcases mem_insert.mp xm with rfl|x' <;> rcases mem_insert.mp ym with rfl|y'
    · exact xy.1.ne rfl
    · exact miss _ y' xy
    · exact miss _ x' (bare_reverse G xy)
    exact xy.2 h (slot_adj G x') (slot_adj G y')
  have data : SinglesData14 G U W z := ⟨D.fail,hz,sub.trans (active_sub G),no,
    fun _ m => active_clean G (sub m),hd⟩
  have hit : b ∈ slot G W z k := mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨mem_insert_self _ _,(mem_sdiff.mp (mem_filter.mp bk).1).2⟩,(mem_filter.mp bk).2⟩
  have inc : A ⊆ slot G W z h := fun _ m => mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨mem_insert_of_mem m,(mem_sdiff.mp (mem_filter.mp m).1).2⟩,(mem_filter.mp m).2⟩
  have := (card_le_card inc).trans (few_slots G data hh kk hk hit)
  unfold A at this
  omega

end E151Next.Frontier14.Slope.Thin
#print axioms E151Next.Frontier14.Slope.Thin.thin_four

#print axioms E151Next.Frontier14.Slope.Thin.not_three_plus_one
