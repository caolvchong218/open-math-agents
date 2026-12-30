import High14LowerTwo

namespace E151Next.Frontier14.Slope.Clean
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


/-- Four single rows occupy two pairs. A common core neighbour of the
two labels, if it also had just two paths to z, could join one row from
each pair. Thus a fourth single row forces a positive excess or contact. -/
theorem four_loss (D : Data G U) (J : Joined G U)
    (hz : z ∉ U) (hd : (N G z).card = 11)
    (p : cross G U z = 0) (e : spill G U z = 0) :
    (active G U z).card ≤ 3 := by
  have no := joined_clear G J
  have data : SinglesData14 G U U z := ⟨D.fail,hz,Subset.refl _,no,
    fun x xu y yt => no x xu y (mem_inter.mp yt).2,hd⟩
  by_contra! many
  have inc : active G U z ⊆ pool G U U z := by
    intro x hx
    obtain ⟨m,h,hh,_,slot⟩ := Slope.active_in G hx
    exact mem_biUnion.mpr ⟨h,hh,mem_filter.mpr ⟨m,slot⟩⟩
  obtain ⟨h,hh,k,kk,hk,h2,k2⟩ := saturated G data (le_trans many (card_le_card inc))
  obtain ⟨b,bu,hb,kb⟩ := J h (mem_inter.mp hh).2 k (mem_inter.mp kk).2 hk
  have bare : Bare G z h := by
    by_contra bad
    have : 0 < cross G U z := card_pos.mpr ⟨h,mem_filter.mpr ⟨hh,bad⟩⟩
    omega
  have bn : b ∉ N G z := fun m => bare.2 b ((memN G).mp m) hb
  have bound : c G b z - 2 ≤ spill G U z :=
    single_le_sum (f := fun x => c G x z - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨bu,bn⟩)
  rw [cc G b z] at bound
  obtain ⟨bf,be⟩ := pair_free G J hz hh kk hk bare bu hb kb (by omega)
  obtain ⟨x,xh,bx⟩ := missing G data hh kk hk h2 k2 hb.symm
  obtain ⟨y,yk,by'⟩ := missing G data kk hh hk.symm k2 h2 kb.symm
  have xn := (mem_sdiff.mp (mem_filter.mp xh).1).2
  have yn := (mem_sdiff.mp (mem_filter.mp yk).1).2
  have xb : x ≠ b := by
    intro eq
    have c1 : c G z x = 1 := by unfold c; rw [(mem_filter.mp xh).2,card_singleton]
    rw [eq] at c1;omega
  have yb : y ≠ b := by
    intro eq
    have c1 : c G z y = 1 := by unfold c; rw [(mem_filter.mp yk).2,card_singleton]
    rw [eq] at c1;omega
  have xy : x ≠ y := by rintro rfl; exact hk (slot_unique G xh yk)
  have big : 14 ≤ (insert x (insert y (insert b (N G z)))).card := by
    simp [xy,xb,yb,xn,yn,bn,hd]
  obtain ⟨q,hq,sub⟩ := large_set G (d := 13) D.fail _ big
  by_cases bq : b ∈ q
  · have xq : x ∉ q := fun m => bx (hq.1.1 bq m xb.symm)
    have yq : y ∉ q := fun m => by' (hq.1.1 bq m yb.symm)
    apply (mem_filter.mp bf).2
    exact ⟨q,hq,fun u hu =>
      (mem_insert.mp ((mem_insert.mp (sub hu)).resolve_left
        (fun e => xq (e ▸ hu)))).resolve_left (fun e => yq (e ▸ hu))⟩
  apply pair_safe G data hh kk xh yk hk q hq
  intro v vq
  have vb : v ≠ b := fun e => bq (e ▸ vq)
  have := sub vq
  simp only [mem_insert,vb,false_or] at this ⊢
  exact this

end E151Next.Frontier14.Slope.Clean
#print axioms E151Next.Frontier14.Slope.Clean.four_loss
