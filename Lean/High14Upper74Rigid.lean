import High14Upper74Rate24
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Labels E151Next.Outside.Global
namespace Retain
variable {V S : Finset (Fin n)} {z : Fin n}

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


private lemma two_each (D : SinglesData14 G U V z)
    (big : 4 ≤ (pool G U V z).card) {a : Fin n} (at' : a ∈ N G z ∩ U)
    (ne : (slot G V z a).Nonempty) : (slot G V z a).card = 2 := by
  let L := (N G z ∩ U).filter fun h => (slot G V z h).Nonempty
  have lp : pool G U V z ⊆ L.biUnion (slot G V z) := by
    intro x hx
    obtain ⟨h,hn,hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨h,mem_filter.mpr ⟨hn,x,hx⟩,hx⟩
  have bound := (card_le_card lp).trans card_biUnion_le
  by_cases small : L.card ≤ 1
  · have h := bound.trans (sum_le_sum (g := fun _ => 14 - (N G z).card)
      (fun _ a => slot_cap14 G D.bad (mem_inter.mp (mem_filter.mp a).1).1))
    rw [sum_const,smul_eq_mul,D.hd] at h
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
    have la : a ∈ L := mem_filter.mpr ⟨at',ne⟩
    have le := sum_le_sum (s := L.erase a) fun i hi => each i (mem_of_mem_erase hi)
    rw [sum_const,smul_eq_mul,card_erase_of_mem la] at le
    rw [← add_sum_erase L _ la] at bound
    have sm := each a la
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



theorem rigidity (D : Frontier14.Data G U) (hz : z ∉ U) (hd : (N G z).card = 11)
    (sub : V ⊆ active G U z) (ind : ∀ x ∈ V, ∀ y ∈ V, ¬ Bare G x y)
    (big : 4 ≤ V.card) {a u : Fin n} (hu : u ∈ V)
    (eq : (N G z).filter (G.Adj u) = {a}) :
    (slot G V z a).card = 2 := by
  have label : ∀ x ∈ V, ∀ y ∈ N G z ∩ U, ¬ Bare G x y :=
    fun x hx => Slope.active_clean G (sub hx)
  have inc : V ⊆ pool G U V z := by
    intro x hx
    obtain ⟨xm,h,ht,_,e⟩ := Slope.active_in G (sub hx)
    exact mem_biUnion.mpr ⟨h,ht,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,(mem_sdiff.mp xm).2⟩,e⟩⟩
  obtain ⟨xm,h,ht,_,e⟩ := Slope.active_in G (sub hu)
  have ha : h = a := by simpa using e.symm.trans eq
  subst h
  exact two_each G (U := U) ⟨D.fail,hz,sub.trans (Slope.active_sub G),ind,label,hd⟩
    (big.trans (card_le_card inc)) ht ⟨u,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,(mem_sdiff.mp xm).2⟩,eq⟩⟩

private lemma force_adj (D : Frontier14.Data G U) (hz : z ∉ U) (hd : (N G z).card = 11)
    {x y r h k l : Fin n}
    (hx : x ∈ active G U z) (hy : y ∈ active G U z) (hr : r ∈ active G U z)
    (ex : (N G z).filter (G.Adj x) = {h}) (ey : (N G z).filter (G.Adj y) = {k})
    (er : (N G z).filter (G.Adj r) = {l})
    (ne : x ≠ y) (hl : h ≠ l) (kl : k ≠ l)
    (xy : ¬ Bare G x y) (xr : ¬ Bare G x r) (yr : ¬ Bare G y r) : G.Adj x y := by
  let A : Finset (Fin n) := {x,y,r}
  have sub : A ⊆ active G U z := insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hr))
  have no : ∀ a ∈ A, ∀ b ∈ A, ¬ Bare G a b := by
    intro a ha b hb br
    simp only [A,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
      first | exact br.1.ne rfl | exact xy br | exact xr br | exact yr br |
        exact xy (bare_reverse G br) | exact xr (bare_reverse G br) | exact yr (bare_reverse G br)
  have E : SinglesData14 G U A z :=
    ⟨D.fail,hz,sub.trans (Slope.active_sub G),no,fun a ha => Slope.active_clean G (sub ha),hd⟩
  have slot_of (a w : Fin n) (ha : a ∈ A) (e : (N G z).filter (G.Adj a) = {w}) :
      w ∈ N G z ∩ U ∧ a ∈ slot G A z w := by
    obtain ⟨am,i,ht,_,ee⟩ := Slope.active_in G (sub ha)
    have hi : i = w := by simpa using ee.symm.trans e
    exact ⟨hi ▸ ht,mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha,(mem_sdiff.mp am).2⟩,e⟩⟩
  obtain ⟨ht,xh⟩ := slot_of x h (by simp [A]) ex
  obtain ⟨kt,yk⟩ := slot_of y k (by simp [A]) ey
  obtain ⟨lt',rl⟩ := slot_of r l (by simp [A]) er
  exact (triple G E ht kt lt' xh yk rl ne hl kl).elim (fun t => t.ab) (fun t => t.2.ab)

private lemma partner (D : Frontier14.Data G U) (hz : z ∉ U) (hd : (N G z).card = 11)
    (sub : V ⊆ active G U z) (ind : ∀ x ∈ V, ∀ y ∈ V, ¬ Bare G x y)
    (big : 4 ≤ V.card) {a u : Fin n} (hu : u ∈ V)
    (eq : (N G z).filter (G.Adj u) = {a}) :
    ∃ w ∈ V, (N G z).filter (G.Adj w) = {a} ∧ G.Adj u w := by
  have sz := rigidity G D hz hd sub ind big hu eq
  have h : u ∈ slot G V z a := mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨hu,(mem_sdiff.mp (Slope.active_in G (sub hu)).1).2⟩,eq⟩
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < ((slot G V z a).erase u).card by
    rw [card_erase_of_mem h,sz]; decide)
  obtain ⟨wu,wm⟩ := mem_erase.mp hw
  have wv := (mem_sdiff.mp (mem_filter.mp wm).1).1
  have miss : ¬ V ⊆ slot G V z a := by intro s; have := card_le_card s; omega
  obtain ⟨r,rv,rn⟩ := Finset.not_subset.mp miss
  obtain ⟨rm,l,_,_,er⟩ := Slope.active_in G (sub rv)
  have ne : a ≠ l := by
    rintro rfl
    exact rn (mem_filter.mpr ⟨mem_sdiff.mpr ⟨rv,(mem_sdiff.mp rm).2⟩,er⟩)
  have ew := (mem_filter.mp wm).2
  exact ⟨w,wv,ew,force_adj G D hz hd (sub hu) (sub wv) (sub rv) eq ew er wu.symm ne ne
    (ind _ hu _ wv) (ind _ hu _ rv) (ind _ wv _ rv)⟩

theorem unique_collision (D : Frontier14.Data G U) (hz : z ∉ U) (hd : (N G z).card = 11)
    (sub : V ⊆ active G U z) (ind : ∀ x ∈ V, ∀ y ∈ V, ¬ Bare G x y)
    (big : 4 ≤ V.card) {x y w : Fin n} (hx : x ∈ active G U z)
    (hy : y ∈ V) (hw : w ∈ V) (xy : Bare G x y) (xw : Bare G x w) : y = w := by
  obtain ⟨_,a,_,_,ea⟩ := Slope.active_in G hx
  obtain ⟨_,h,_,_,eh⟩ := Slope.active_in G (sub hy)
  obtain ⟨_,k,_,_,ek⟩ := Slope.active_in G (sub hw)
  obtain ⟨p,hp,ep,yp⟩ := partner G D hz hd sub ind big hy eh
  obtain ⟨q,hq,eq,wq⟩ := partner G D hz hd sub ind big hw ek
  have adj (v i : Fin n) (e : (N G z).filter (G.Adj v) = {i}) : G.Adj v i :=
    (mem_filter.mp (show i ∈ (N G z).filter (G.Adj v) by rw [e]; simp)).2
  have ak : a ≠ k := by
    rintro rfl
    exact xw.2 a (adj _ _ ea) (adj _ _ ek)
  have xp : ¬ G.Adj x p := fun e => xy.2 _ e yp
  have xq : ¬ G.Adj x q := fun e => xw.2 _ e wq
  by_cases hk : h = k
  · subst k
    by_contra ne
    have size := rigidity G D hz hd sub ind big hy eh
    have mem (v : Fin n) (hv : v ∈ V) (e : (N G z).filter (G.Adj v) = {h}) :
        v ∈ slot G V z h := mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨hv,(mem_sdiff.mp (Slope.active_in G (sub hv)).1).2⟩,e⟩
    have pw : p ≠ w := fun e => xp (e.symm ▸ xw.1)
    have bound := card_le_card (show ({y,p,w} : Finset (Fin n)) ⊆ slot G V z h from
      insert_subset (mem _ hy eh) (insert_subset (mem _ hp ep) (singleton_subset_iff.mpr (mem _ hw ek))))
    simp [yp.ne,ne,pw,size] at bound
  have ne : x ≠ p := fun e => ind _ hp _ hy (e ▸ xy)
  exact False.elim (xp (force_adj G D hz hd hx (sub hp) (sub hq) ea ep eq ne ak hk
    (fun b => xp b.1) (fun b => xq b.1) (ind _ hp _ hq)))

end Retain
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.Retain.unique_collision
