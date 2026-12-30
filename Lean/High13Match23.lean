import High13Low23

namespace E151Next.NearFlow.Match23
open E151Next.Outside E151Next.Outside.Labels

open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U V : Finset (Fin n)} {z : Fin n}

/- This is the local two-exchange argument with its equality information
retained. The auxiliary triangle lemmas follow High13SwapSinglesLocal. -/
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


variable {x y r h k l : Fin n}

def CleanPair (x y : Fin n) : Prop := x ≠ y ∧ ¬ Bare G x y

lemma back (e : CleanPair G x y) : CleanPair G y x :=
  ⟨e.1.symm,fun b => e.2 (bare_reverse G b)⟩

noncomputable def tag (U : Finset (Fin n)) (z x : Fin n) :=
  if a : x ∈ active G U z then Classical.choose (active_in G a).2 else x

lemma tagged (hx : x ∈ active G U z) :
    tag G U z x ∈ N G z ∩ U ∧ (N G z).filter (G.Adj x) = {tag G U z x} := by
  unfold tag
  rw [dif_pos hx]
  obtain ⟨p,_,e⟩ := Classical.choose_spec (active_in G hx).2
  exact ⟨p,e⟩

lemma tag_adj (hx : x ∈ active G U z) : G.Adj x (tag G U z x) := by
  have e := (tagged G hx).2
  have ht : tag G U z x ∈ (N G z).filter (G.Adj x) := by rw [e]; simp
  exact (mem_filter.mp ht).2

private theorem rule (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 10)
    (hx : x ∈ active G U z) (hy : y ∈ active G U z) (hr : r ∈ active G U z)
    (xy : CleanPair G x y) (xr : CleanPair G x r) (yr : CleanPair G y r)
    (xl : tag G U z x ≠ tag G U z r) (yl : tag G U z y ≠ tag G U z r) :
    Tri G x y r ∨ (tag G U z x = tag G U z y ∧ Tri G x y (tag G U z x)) := by
  let S : Finset (Fin n) := {x,y,r}
  have sub : S ⊆ active G U z := insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hr))
  have cl : Clean61 G S := by
    apply insert61
    · apply insert61
      · intro a ha b hb h
        exact h.1.ne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)
      intro t ht
      obtain rfl := mem_singleton.mp ht
      exact yr.2
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact xy.2
    exact xr.2
  have data : SinglesData G U S z := ⟨D.fail,hz,sub.trans (active_sub G),cl,
    fun _ h => active_clean G (sub h),hd⟩
  have row (a : Fin n) (ma : a ∈ S) : a ∈ slot G S z (tag G U z a) :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨ma,(mem_sdiff.mp (active_in G (sub ma)).1).2⟩,
      (tagged G (sub ma)).2⟩
  exact triple G data (tagged G hx).1 (tagged G hy).1 (tagged G hr).1
    (row x (by simp [S])) (row y (by simp [S])) (row r (by simp [S])) xy.1 xl yl

def Pair (U : Finset (Fin n)) (z : Fin n) (V : Finset (Fin n)) : Prop :=
  V ⊆ active G U z ∧ ∃ a ∈ V, ∃ b ∈ V, Bare G a b

def Apart (X Y : Finset (Fin n)) : Prop := ∀ x ∈ X, ∀ y ∈ Y, CleanPair G x y

variable {X Y Z : Finset (Fin n)}

lemma flip (s : Apart G X Y) : Apart G Y X := fun _ hy _ hx => back G (s _ hx _ hy)

lemma tag_ne (hx : x ∈ active G U z) (hy : y ∈ active G U z) (b : Bare G x y) :
    tag G U z x ≠ tag G U z y := by
  intro e
  have t := tag_adj G hx
  rw [e] at t
  exact b.2 _ t (tag_adj G hy)

lemma avoid (p : Pair G U z X) (v : Fin n) : ∃ a ∈ X, tag G U z a ≠ v := by
  obtain ⟨a,ha,b,hb,ab⟩ := p.2
  have ne := tag_ne G (p.1 ha) (p.1 hb) ab
  by_cases e : tag G U z a = v
  · exact ⟨b,hb,fun h => ne (e.trans h.symm)⟩
  exact ⟨a,ha,e⟩

/-- A clean triple with distinct labels would be a triangle. The other
endpoint of its first bare pair cannot be adjacent to either of the
remaining two vertices, whatever its label. -/
private theorem no_rainbow (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 10)
    (p : Pair G U z X) (hy : y ∈ active G U z) (hr : r ∈ active G U z)
    (sy : ∀ a ∈ X, CleanPair G a y) (sr : ∀ a ∈ X, CleanPair G a r)
    (yr : CleanPair G y r) (ne : tag G U z y ≠ tag G U z r)
    (x : Fin n) (hx : x ∈ X) (x' : Fin n) (hx' : x' ∈ X) (bare : Bare G x x') :
    tag G U z x = tag G U z y ∨ tag G U z x = tag G U z r := by
  by_contra! miss
  have tri := (rule G D hz hd (p.1 hx) hy hr (sy x hx) (sr x hx) yr miss.2 ne).resolve_right
    (fun e => miss.1 e.1)
  by_cases e : tag G U z x' = tag G U z r
  · have alt := rule G D hz hd (p.1 hx') hr hy (sr x' hx') (sy x' hx') (back G yr)
      (e.trans_ne ne.symm) ne.symm
    exact bare.2 r tri.ac (alt.elim (fun a => a.ab) (fun a => a.2.ab))
  have alt := rule G D hz hd (p.1 hx') hy hr (sy x' hx') (sr x' hx') yr e ne
  exact bare.2 y tri.ab (alt.elim (fun a => a.ab) (fun a => a.2.ab))

private theorem align (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 10)
    (p : Pair G U z X) (q : Pair G U z Y) (s : Pair G U z Z)
    (pq : Apart G X Y) (ps : Apart G X Z) (qs : Apart G Y Z)
    (x : Fin n) (hx : x ∈ X) (x' : Fin n) (hx' : x' ∈ X) (bare : Bare G x x')
    (y : Fin n) (hy : y ∈ Y) :
    tag G U z y = tag G U z x ∨ tag G U z y = tag G U z x' := by
  obtain ⟨r,hr,ne⟩ := avoid G s (tag G U z y)
  have same := no_rainbow G D hz hd p (q.1 hy) (s.1 hr)
    (fun a ha => pq a ha y hy) (fun a ha => ps a ha r hr) (qs y hy r hr) ne.symm
  have h1 := same x hx x' hx' bare
  have h2 := same x' hx' x hx (bare_reverse G bare)
  by_contra! none
  exact tag_ne G (p.1 hx) (p.1 hx') bare
    ((h1.resolve_left (Ne.symm none.1)).trans (h2.resolve_left (Ne.symm none.2)).symm)

theorem impossible (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 10)
    (p : Pair G U z X) (q : Pair G U z Y) (s : Pair G U z Z)
    (pq : Apart G X Y) (ps : Apart G X Z) (qs : Apart G Y Z) : False := by
  obtain ⟨x,hx,x',hx',bare⟩ := p.2
  obtain ⟨y,hy,ny⟩ := avoid G q (tag G U z x')
  obtain ⟨r,hr,nr⟩ := avoid G s (tag G U z x')
  have yx := (align G D hz hd p q s pq ps qs x hx x' hx' bare y hy).resolve_right ny
  have rx := (align G D hz hd p s q ps pq (flip G qs) x hx x' hx' bare r hr).resolve_right nr
  obtain ⟨y',hy',ny'⟩ := avoid G q (tag G U z x)
  obtain ⟨r',hr',nr'⟩ := avoid G s (tag G U z x)
  have f := rule G D hz hd (p.1 hx) (q.1 hy) (s.1 hr') (pq _ hx _ hy) (ps _ hx _ hr')
    (qs _ hy _ hr') nr'.symm (yx.trans_ne nr'.symm)
  have g := rule G D hz hd (p.1 hx) (s.1 hr) (q.1 hy') (ps _ hx _ hr) (pq _ hx _ hy')
    ((flip G qs) _ hr _ hy') ny'.symm (rx.trans_ne ny'.symm)
  have xy := f.elim (fun a => a.ab) (fun a => a.2.ab)
  have xr := g.elim (fun a => a.ab) (fun a => a.2.ab)
  have e := rule G D hz hd (q.1 hy) (s.1 hr) (p.1 hx') (qs _ hy _ hr) ((flip G pq) _ hy _ hx')
    ((flip G ps) _ hr _ hx') ny nr
  rcases e with tri|⟨_,tri⟩
  · exact bare.2 y xy tri.ac.symm
  apply tri.no x xy xr
  rw [yx]
  exact tag_adj G (p.1 hx)

end E151Next.NearFlow.Match23
#print axioms E151Next.NearFlow.Match23.impossible
