import High14Upper74TrimEleven
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Labels E151Next.Outside.Global
namespace SixMatch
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

private lemma strong (D : Frontier14.Data G U) (hz : z ∉ U) (hd : (N G z).card = 11)
    {x y r h k l : Fin n}
    (hx : x ∈ active G U z) (hy : y ∈ active G U z) (hr : r ∈ active G U z)
    (ex : (N G z).filter (G.Adj x) = {h}) (ey : (N G z).filter (G.Adj y) = {k})
    (er : (N G z).filter (G.Adj r) = {l})
    (ne : x ≠ y) (hl : h ≠ l) (kl : k ≠ l)
    (xy : ¬ Bare G x y) (xr : ¬ Bare G x r) (yr : ¬ Bare G y r) : Tri G x y r ∨ (h = k ∧ Tri G x y h) := by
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
  exact triple G E ht kt lt' xh yk rl ne hl kl


private lemma uniq (bound : ∀ x ∈ U, bareCore G U x ≤ 1)
    {x y w : Fin n} (xu : x ∈ U) (yu : y ∈ U) (wu : w ∈ U)
    (xy : Bare G x y) (xw : Bare G x w) : y = w :=
  card_le_one.mp (bound x xu) _
    (mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr xy.1,yu⟩,xy⟩) _
    (mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr xw.1,wu⟩,xw⟩)

private lemma bare_small (bound : ∀ x ∈ U, bareCore G U x ≤ 1)
    {x : Fin n} (xu : x ∈ U) (sub : S ⊆ U) : (S.filter (Bare G x)).card ≤ 1 := by
  apply card_le_one.mpr
  intro i im j jm
  exact uniq G bound xu (sub (mem_filter.mp im).1) (sub (mem_filter.mp jm).1)
    (mem_filter.mp im).2 (mem_filter.mp jm).2

private lemma slot_sub {x h : Fin n} (xh : x ∈ slot G S z h) : x ∈ S :=
  (mem_sdiff.mp (mem_filter.mp xh).1).1

private lemma same (D : Frontier14.Data G U) (hz : z ∉ U) (hd : (N G z).card = 11)
    (bound : ∀ x ∈ U, bareCore G U x ≤ 1) (sub : S ⊆ active G U z) (size : S.card = 6)
    {x y h : Fin n} (hh : h ∈ N G z ∩ U)
    (xh : x ∈ slot G S z h) (yh : y ∈ slot G S z h) (ne : x ≠ y) : G.Adj x y := by
  have su := sub.trans (Slope.active_sub G)
  have xs := slot_sub G xh
  have ys := slot_sub G yh
  have bx := bare_small G bound (su xs) su
  have by' := bare_small G bound (su ys) su
  have cap := slot_cap14 G (V := S) D.fail (mem_inter.mp hh).1
  let R := slot G S z h ∪ (S.filter (Bare G x) ∪ S.filter (Bare G y))
  have le := card_union_le (S.filter (Bare G x)) (S.filter (Bare G y))
  have lr : R.card ≤ 5 := (card_union_le _ _).trans (by omega)
  obtain ⟨r,rs,rn⟩ := Finset.not_subset.mp (show ¬ S ⊆ R by
    intro ss; have := card_le_card ss; omega)
  obtain ⟨rm,k,_,_,rk⟩ := Slope.active_in G (sub rs)
  have hk : h ≠ k := by
    rintro rfl
    exact rn (mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨rs,(mem_sdiff.mp rm).2⟩,rk⟩))
  have xy : ¬ Bare G x y := fun b => b.2 h (slot_adj G xh) (slot_adj G yh)
  have xr : ¬ Bare G x r := fun b =>
    rn (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨rs,b⟩)))
  have yr : ¬ Bare G y r := fun b =>
    rn (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨rs,b⟩)))
  have tri := strong G D hz hd (sub xs) (sub ys) (sub rs)
    (mem_filter.mp xh).2 (mem_filter.mp yh).2 rk ne hk hk xy xr yr
  exact tri.elim (fun t => t.ab) (fun t => t.2.ab)

private lemma at_two (D : Frontier14.Data G U) (hz : z ∉ U) (hd : (N G z).card = 11)
    (bound : ∀ x ∈ U, bareCore G U x ≤ 1) (sub : S ⊆ active G U z) (size : S.card = 6)
    {x y h k : Fin n} (hh : h ∈ N G z ∩ U)
    (xh : x ∈ slot G S z h) (yk : y ∈ slot G S z k) (xy : Bare G x y) :
    (slot G S z h).card ≤ 2 := by
  by_contra! big
  have hk : h ≠ k := by
    rintro rfl
    exact xy.2 h (slot_adj G xh) (slot_adj G yk)
  obtain ⟨v,w,vm,wm,vw⟩ := one_lt_card_iff.mp (show 1 < ((slot G S z h).erase x).card by
    rw [card_erase_of_mem xh];omega)
  obtain ⟨vx,vh⟩ := mem_erase.mp vm
  obtain ⟨wx,wh⟩ := mem_erase.mp wm
  have xv := same G D hz hd bound sub size hh xh vh vx.symm
  have xw := same G D hz hd bound sub size hh xh wh wx.symm
  have ys := slot_sub G yk
  have sv := sub.trans (Slope.active_sub G)
  have vy : ¬ Bare G v y := fun b => vx (uniq G bound (sv ys) (sv (slot_sub G vh))
    (sv (slot_sub G xh)) (bare_reverse G b) (bare_reverse G xy))
  have wy : ¬ Bare G w y := fun b => wx (uniq G bound (sv ys) (sv (slot_sub G wh))
    (sv (slot_sub G xh)) (bare_reverse G b) (bare_reverse G xy))
  have tri := strong G D hz hd (sub (slot_sub G vh)) (sub (slot_sub G wh)) (sub ys)
    (mem_filter.mp vh).2 (mem_filter.mp wh).2 (mem_filter.mp yk).2 vw hk hk
    (fun b => b.2 h (slot_adj G vh) (slot_adj G wh)) vy wy
  rcases tri with t|⟨_,t⟩
  · exact xy.2 _ xv t.ac.symm
  exact t.no x xv xw (slot_adj G xh)

private lemma at_one (D : Frontier14.Data G U) (hz : z ∉ U) (hd : (N G z).card = 11)
    (bound : ∀ x ∈ U, bareCore G U x ≤ 1) (sub : S ⊆ active G U z) (size : S.card = 6)
    {x y h k : Fin n} (hh : h ∈ N G z ∩ U) (kk : k ∈ N G z ∩ U)
    (xh : x ∈ slot G S z h) (yk : y ∈ slot G S z k) (xy : Bare G x y) :
    (slot G S z h).card ≤ 1 := by
  by_contra! big
  obtain ⟨w,wm⟩ := card_pos.mp (show 0 < ((slot G S z h).erase x).card by
    rw [card_erase_of_mem xh];omega)
  obtain ⟨wx,wh⟩ := mem_erase.mp wm
  have xw := same G D hz hd bound sub size hh xh wh wx.symm
  have su := sub.trans (Slope.active_sub G)
  have ys := slot_sub G yk
  have ws := slot_sub G wh
  have yb := bare_reverse G xy
  have wy : ¬ Bare G w y := fun b => xy.2 _ xw b.1.symm
  let R := slot G S z h ∪ (slot G S z k ∪ S.filter (Bare G w))
  have h2 := at_two G D hz hd bound sub size hh xh yk xy
  have k2 := at_two G D hz hd bound sub size kk yk xh yb
  have bw := bare_small G bound (su ws) su
  have le := card_union_le (slot G S z k) (S.filter (Bare G w))
  have lr : R.card ≤ 5 := (card_union_le _ _).trans (by omega)
  obtain ⟨r,rs,rn⟩ := Finset.not_subset.mp (show ¬ S ⊆ R by
    intro ss; have := card_le_card ss; omega)
  obtain ⟨rm,l,_,_,rl⟩ := Slope.active_in G (sub rs)
  have hk : h ≠ l := by
    rintro rfl
    exact rn (mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨rs,(mem_sdiff.mp rm).2⟩,rl⟩))
  have kl : k ≠ l := by
    rintro rfl
    exact rn (mem_union_right _ (mem_union_left _
      (mem_filter.mpr ⟨mem_sdiff.mpr ⟨rs,(mem_sdiff.mp rm).2⟩,rl⟩)))
  have wr : ¬ Bare G w r := fun b =>
    rn (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨rs,b⟩)))
  have yr : ¬ Bare G y r := by
    intro b
    have eq := uniq G bound (su ys) (su rs) (su (slot_sub G xh)) b yb
    subst r
    exact rn (mem_union_left _ xh)
  have tri := strong G D hz hd (sub ws) (sub ys) (sub rs)
    (mem_filter.mp wh).2 (mem_filter.mp yk).2 rl (fun e => xy.2 h (slot_adj G xh) (e ▸ slot_adj G wh))
    hk kl wy wr yr
  exact xy.2 _ xw (tri.elim (fun t => t.ab.symm) (fun t => t.2.ab.symm))


end SixMatch
open SixMatch
variable {z : Fin n}

theorem eleven_six (D : Frontier14.Data G U) (hz : z ∉ U)
    (hd : (N G z).card = 11) (ht : (N G z ∩ U).card = 3)
    (bound : ∀x∈U, bareCore G U x ≤ 1) (size : (received G U z).card = 6) : False := by
  let S := received G U z
  let T := N G z ∩ U
  let F := slot G S z
  have sub : S ⊆ active G U z := received_sub G U z
  have inc : S ⊆ T.biUnion F := Slope.into_pool G sub
  have many := (card_le_card inc).trans card_biUnion_le
  have some : ∃ x ∈ S, ∃ y ∈ S, Bare G x y := by
    by_contra! no
    have p := card_le_card (Slope.into_pool G sub)
    rw [pool_card] at p
    have low := p.trans (singles_two_local14 G D.fail hz (sub.trans (Slope.active_sub G)) no
      (fun _ m => Slope.active_clean G (sub m)) hd)
    change S.card = 6 at size
    omega
  obtain ⟨x,xs,y,ys,xy⟩ := some
  obtain ⟨h,hh,xh⟩ := mem_biUnion.mp (inc xs)
  obtain ⟨k,kk,yk⟩ := mem_biUnion.mp (inc ys)
  have hk : k ≠ h := by rintro rfl; exact xy.2 k (slot_adj G xh) (slot_adj G yk)
  have h1 : (F h).card ≤ 1 := at_one G D hz hd bound sub size hh kk xh yk xy
  have k1 : (F k).card ≤ 1 := at_one G D hz hd bound sub size kk hh yk xh (bare_reverse G xy)
  have ke := mem_erase.mpr ⟨hk,kk⟩
  have le := sum_le_sum (s := (T.erase h).erase k)
    (f := fun l => (F l).card) (g := fun _ => 14-(N G z).card)
    (fun _ m => slot_cap14 G D.fail (mem_inter.mp (mem_of_mem_erase (mem_of_mem_erase m))).1)
  rw [sum_const,smul_eq_mul,card_erase_of_mem ke,card_erase_of_mem hh] at le
  rw [← add_sum_erase T _ hh,← add_sum_erase (T.erase h) _ ke] at many
  change S.card = 6 at size
  change T.card = 3 at ht
  rw [ht,hd] at le
  omega


theorem ten_strict (D : Frontier14.Data G U) (hz : z ∉ U)
    (hd : (N G z).card = 10) (ht : (N G z ∩ U).card = 3)
    (bound : ∀x∈U, bareCore G U x ≤ 1) :
    12*(received G U z).card < 120 +
      (∑ u ∈ received G U z, if bareCore G U u=0 then 0 else 4) := by
  let S := received G U z
  let T := N G z ∩ U
  let F := slot G S z
  have sub : S ⊆ active G U z := received_sub G U z
  have su := sub.trans (Slope.active_sub G)
  have inc : S ⊆ T.biUnion F := Slope.into_pool G sub
  have many := (card_le_card inc).trans card_biUnion_le
  have cap (x : Fin n) (hx : x ∈ T) : (F x).card ≤ 4 := by
    have : (F x).card ≤ 14-(N G z).card := slot_cap14 G D.fail (mem_inter.mp hx).1
    omega
  change T.card = 3 at ht
  change 12*S.card < 120 + (∑ u ∈ S, if bareCore G U u=0 then 0 else 4)
  have mx := sum_le_sum cap
  rw [sum_const,smul_eq_mul] at mx
  by_cases ex : ∃ h ∈ T, (F h).card = 4
  · obtain ⟨h,hh,full⟩ := ex
    let A := F h
    let B := (S \ A).filter (fun y => ∃ x ∈ A, Bare G y x)
    let V := S \ B
    have as' : A ⊆ S := fun _ m => slot_sub G m
    have bs' : B ⊆ S := (filter_subset _ _).trans sdiff_subset
    have vs : V ⊆ S := sdiff_subset
    have av : A ⊆ V := fun x m => mem_sdiff.mpr
      ⟨as' m,fun b => (mem_sdiff.mp (mem_filter.mp b).1).2 m⟩
    have ax (x : Fin n) (xm : x ∈ V) (y : Fin n) (ya : y ∈ A) : ¬Bare G x y := by
      intro br
      have nx : x ∉ A := fun m => br.2 h (slot_adj G m) (slot_adj G ya)
      exact (mem_sdiff.mp xm).2 (mem_filter.mpr ⟨mem_sdiff.mpr ⟨vs xm,nx⟩,y,ya,br⟩)
    have vk (k : Fin n) (kt : k ∈ T.erase h) : (slot G V z k).card ≤ 2 := by
      let C := slot G V z k
      let M := A ∪ C
      have mv : M ⊆ V := union_subset av (fun _ m => slot_sub G m)
      have clean (x : Fin n) (xm : x ∈ M) (y : Fin n) (ym : y ∈ M) : ¬ Bare G x y := by
        intro br
        rcases mem_union.mp xm with xh|xk
        · exact ax _ (mv ym) _ xh (bare_reverse G br)
        rcases mem_union.mp ym with yh|yk
        · exact ax _ (mv xm) _ yh br
        exact br.2 k (slot_adj G xk) (slot_adj G yk)
      have data : Three14 G U M z := ⟨D.fail,hz,mv.trans (vs.trans su),clean,
        fun _ m => Slope.active_clean G (sub (vs (mv m))),hd⟩
      have fs : A ⊆ slot G M z h := by
        intro x xb
        obtain ⟨xm,e⟩ := mem_filter.mp xb
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ xb,(mem_sdiff.mp xm).2⟩,e⟩
      have ge := card_le_card fs
      have le := slot_cap14 G (V := M) D.fail (mem_inter.mp hh).1
      change A.card = 4 at full
      have eq : (slot G M z h).card = 4 := by omega
      have cs : C ⊆ slot G M z k := by
        intro x xc
        obtain ⟨xm,e⟩ := mem_filter.mp xc
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_right _ xc,(mem_sdiff.mp xm).2⟩,e⟩
      exact (card_le_card cs).trans (four_three14 G data hh (mem_of_mem_erase kt)
        (mem_erase.mp kt).1.symm eq)
    have vk' := sum_le_sum vk
    rw [sum_const,smul_eq_mul,card_erase_of_mem hh] at vk'
    have vl : V.card ≤ ∑ k ∈ T, (slot G V z k).card :=
      (card_le_card (Slope.into_pool G (vs.trans sub))).trans card_biUnion_le
    have vh := slot_cap14 G (V := V) D.fail (mem_inter.mp hh).1
    rw [← add_sum_erase T _ hh] at vl
    have count : V.card + B.card = S.card := card_sdiff_add_card_eq_card bs'
    have eight : V.card ≤ 8 := by omega
    let P := A.filter (fun x => 0 < bareCore G U x)
    have pos {x y : Fin n} (yu : y ∈ U) (b : Bare G x y) : 0 < bareCore G U x :=
      card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr b.1,yu⟩,b⟩⟩
    have covered : B ⊆ P.biUnion (fun x => B.filter (Bare G x)) := by
      intro y yb
      obtain ⟨x,xa,yx⟩ := (mem_filter.mp yb).2
      have xy := bare_reverse G yx
      exact mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨xa,pos (su (bs' yb)) xy⟩,mem_filter.mpr ⟨yb,xy⟩⟩
    have comp : B.card ≤ P.card := by
      have high := (card_le_card covered).trans card_biUnion_le
      have cost := sum_le_sum (s := P) (f := fun x => (B.filter (Bare G x)).card)
        (g := fun _ => 1) (fun _ xp => bare_small G bound
        (su (as' (mem_filter.mp xp).1)) (bs'.trans su))
      rw [sum_const,smul_eq_mul,mul_one] at cost
      exact high.trans cost
    have dis : Disjoint B P := disjoint_left.mpr fun _ yb yp =>
      (mem_sdiff.mp (mem_filter.mp yb).1).2 (mem_filter.mp yp).1
    have coin : B ∪ P ⊆ S := union_subset bs' ((filter_subset _ _).trans as')
    let f := fun u => if bareCore G U u=0 then 0 else 4
    have pay : (∑ _u ∈ B ∪ P, (4:ℕ)) ≤ ∑ u ∈ S, f u := by
      refine le_trans ?_ (sum_le_sum_of_subset coin)
      apply sum_le_sum
      intro u um
      have amount : 0 < bareCore G U u := by
        rcases mem_union.mp um with ub|up
        · obtain ⟨x,xa,ux⟩ := (mem_filter.mp ub).2
          exact pos (su (as' xa)) ux
        exact (mem_filter.mp up).2
      unfold f
      rw [if_neg amount.ne']
    rw [sum_const,smul_eq_mul,card_union_of_disjoint dis] at pay
    unfold f at pay
    omega
  push Not at ex
  have sm (x : Fin n) (hx : x ∈ T) : (F x).card ≤ 3 := by
    have := cap x hx
    have := ex x hx
    omega
  have hi := sum_le_sum sm
  rw [sum_const,smul_eq_mul] at hi
  omega

end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.eleven_six
#print axioms E151Next.Frontier14.Slope.ten_strict
