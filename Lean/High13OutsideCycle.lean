import High13OutsideStars
import High13Swap20Color

namespace E151Next.FiveStars
open SimpleGraph Finset E151Bounded OMA.R_Erdos151_erdos_151_R3
open scoped Classical
variable {n : ℕ} (E : SimpleGraph (Fin n)) {H U : Finset (Fin n)} {s t x y : Fin n}

/-- A colouring can be extended over a vertex with at most one neighbour.
The complement of a vertex with at least three neighbours on five
vertices is an independent hitting set. -/

def Bad (H : Finset (Fin n)) : Prop :=
  ∀ p : Fin n → Prop, (∀ q : Finset (Fin n), 2 ≤ q.card →
    Maximal (fun r : Finset (Fin n) => r ⊆ H ∧ E.IsClique (r : Set (Fin n))) q →
      (∃ x ∈ q, p x) ∧ (∃ x ∈ q, ¬ p x)) → False

lemma outside_pair (no : Bad E H) (hx : x ∈ H) :
    ∃ a ∈ H, ∃ b ∈ H, a ≠ x ∧ b ≠ x ∧ ¬ E.Adj x a ∧ ¬ E.Adj x b ∧ E.Adj a b := by
  by_contra! none
  apply no (fun y => ¬ E.Adj x y)
  intro q big mx
  constructor
  · by_contra! all
    have more : E.IsClique (↑(insert x q) : Set (Fin n)) := by
      rw [coe_insert]
      exact mx.1.2.insert (fun y hy _ => all y hy)
    have xq := mx.2 ⟨insert_subset hx mx.1.1,more⟩ (subset_insert _ _) (mem_insert_self _ _)
    exact (all x xq).ne rfl
  by_contra! miss
  obtain ⟨a,b,aq,bq,ab⟩ := one_lt_card_iff.mp big
  have e := mx.1.2 aq bq ab
  have ax : a ≠ x := fun f => miss b bq (f ▸ e)
  have bx : b ≠ x := fun f => miss a aq (f ▸ e.symm)
  exact none a (mx.1.1 aq) b (mx.1.1 bq) ax bx (miss a aq) (miss b bq) e

lemma regular (no : Bad E H) (size : H.card = 5) (hx : x ∈ H) :
    (H.filter (E.Adj x)).card = 2 := by
  have lo : 2 ≤ (H.filter (E.Adj x)).card := by
    by_contra! small
    obtain ⟨p,good⟩ := small_color E (H.erase x) (by rw [card_erase_of_mem hx,size])
    let p' := fun y => if y = x then ¬ (∃ a ∈ H, E.Adj x a ∧ p a) else p y
    apply no p'
    intro q big mx
    by_cases xq : x ∈ q
    · have pos : 0 < (q.erase x).card := by rw [card_erase_of_mem xq]; omega
      obtain ⟨y,ye⟩ := card_pos.mp pos
      obtain ⟨yx,yq⟩ := mem_erase.mp ye
      have yn := mx.1.2 xq yq yx.symm
      have yh := mx.1.1 yq
      have eq : ∀ a ∈ H, E.Adj x a → a = y := by
        intro a ah xa
        exact card_le_one.mp (by omega : (H.filter (E.Adj x)).card ≤ 1)
          a (mem_filter.mpr ⟨ah,xa⟩) y (mem_filter.mpr ⟨yh,yn⟩)
      by_cases py : p y
      · exact ⟨⟨y,yq,by simpa [p',yx] using py⟩,
          ⟨x,xq,by simpa [p'] using (show ∃ a ∈ H, E.Adj x a ∧ p a from ⟨y,yh,yn,py⟩)⟩⟩
      refine ⟨⟨x,xq,?_⟩,⟨y,yq,by simpa [p',yx] using py⟩⟩
      simp only [p',if_true]
      rintro ⟨a,ah,xa,pa⟩
      exact py ((eq a ah xa) ▸ pa)
    have fin : Maximal (fun r : Finset (Fin n) =>
        r ⊆ H.erase x ∧ E.IsClique (r : Set (Fin n))) q := by
      refine ⟨⟨fun y hy => mem_erase.mpr ⟨fun e => xq (e ▸ hy),mx.1.1 hy⟩,mx.1.2⟩,?_⟩
      intro r hr qr
      exact mx.2 ⟨hr.1.trans (erase_subset _ _),hr.2⟩ qr
    obtain ⟨⟨a,aq,pa⟩,b,bq,pb⟩ := good q big fin
    have ax : a ≠ x := fun e => xq (e ▸ aq)
    have bx : b ≠ x := fun e => xq (e ▸ bq)
    exact ⟨⟨a,aq,by simpa [p',ax] using pa⟩,⟨b,bq,by simpa [p',bx] using pb⟩⟩
  obtain ⟨a,ah,b,bh,ax,bx,xa,xb,ab⟩ := outside_pair E no hx
  have inc := card_le_card (insert_subset hx (insert_subset ah
    (insert_subset bh (show H.filter (E.Adj x) ⊆ H from filter_subset _ _))))
  rw [card_insert_of_notMem (by simp [ax.symm,bx.symm]),
      card_insert_of_notMem (by simp [ab.ne,xa]),
      card_insert_of_notMem (by simp [xb])] at inc
  omega

lemma no_closed (no : Bad E H) (size : H.card = 5)
    (J : Finset (Fin n)) (inc : J ⊆ H) (lo : 3 ≤ J.card) (hi : J.card ≤ 4)
    (closed : ∀ x ∈ J, ∀ y ∈ H, E.Adj x y → y ∈ J) : False := by
  have eq : (H \ J).card = 5 - J.card := by rw [card_sdiff_of_subset inc,size]
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < (H \ J).card)
  have sub : insert a (H.filter (E.Adj a)) ⊆ H \ J := by
    apply insert_subset ha
    intro b hb
    obtain ⟨bh,ab⟩ := mem_filter.mp hb
    exact mem_sdiff.mpr ⟨bh,fun bj => (mem_sdiff.mp ha).2
      (closed b bj a (mem_sdiff.mp ha).1 ab.symm)⟩
  have le := card_le_card sub
  rw [card_insert_of_notMem (by simp),regular E no size (mem_sdiff.mp ha).1] at le
  omega

lemma neighbours (no : Bad E H) (size : H.card = 5) (hx : x ∈ H)
    {a b : Fin n} (ha : a ∈ H) (hb : b ∈ H) (xa : E.Adj x a) (xb : E.Adj x b)
    (ab : a ≠ b) (hy : y ∈ H) (xy : E.Adj x y) : y = a ∨ y = b := by
  have eq : ({a,b} : Finset (Fin n)) = H.filter (E.Adj x) :=
    eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨ha,xa⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hb,xb⟩))) (by simp [regular E no size hx,ab])
  have e := mem_filter.mpr ⟨hy,xy⟩
  rwa [← eq,mem_insert,mem_singleton] at e

lemma no_tri (no : Bad E H) (size : H.card = 5)
    {a b c : Fin n} (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H)
    (ab : E.Adj a b) (ac : E.Adj a c) (bc : E.Adj b c) : False := by
  apply no_closed E no size {a,b,c}
    (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc)))
    (by simp [ab.ne,ac.ne,bc.ne]) (by simp [ab.ne,ac.ne,bc.ne])
  intro x hx y hy xy
  simp only [mem_insert,mem_singleton] at hx ⊢
  rcases hx with rfl|rfl|rfl
  · exact Or.inr (neighbours E no size ha hb hc ab ac bc.ne hy xy)
  · exact (neighbours E no size hb ha hc ab.symm bc ac.ne hy xy).imp_right Or.inr
  exact (neighbours E no size hc ha hb ac.symm bc.symm ab.ne hy xy).imp_right Or.inl

lemma no_square (no : Bad E H) (size : H.card = 5)
    {a b c d : Fin n} (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H) (hd : d ∈ H)
    (ab : E.Adj a b) (bc : E.Adj b c) (cd : E.Adj c d) (da : E.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : False := by
  apply no_closed E no size {a,b,c,d}
    (insert_subset ha (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr hd))))
    (by simp [ab.ne,ac,da.ne.symm,bc.ne,bd,cd.ne])
    (by simp [ab.ne,ac,da.ne.symm,bc.ne,bd,cd.ne])
  intro x hx y hy xy
  simp only [mem_insert,mem_singleton] at hx ⊢
  rcases hx with rfl|rfl|rfl|rfl
  · exact Or.inr ((neighbours E no size ha hb hd ab da.symm bd hy xy).imp_right Or.inr)
  · exact (neighbours E no size hb ha hc ab.symm bc ac hy xy).imp_right (fun h => Or.inr (Or.inl h))
  · exact Or.inr ((neighbours E no size hc hb hd bc.symm cd bd hy xy).imp_right Or.inr)
  exact (neighbours E no size hd ha hc da cd.symm ac hy xy).imp_right (fun h => Or.inr (Or.inl h))

variable {c d : Fin n}
private lemma off_pair (no : ¬ HasHit E) (minimal : ∀ D, D < E → HasHit D)
    (p : Fin n → Prop)
    (clear : ∀ x, E.Adj s x → ¬ p x → ∀ y, E.Adj s y → ¬ p y → ¬ E.Adj x y) :
    ∀ C, E.IsBigMaximalClique C → s ∈ C → ∃ x ∈ C, E.Adj s x ∧ p x := by
  intro C mc sc
  by_contra! miss
  have pos : 0 < (C.erase s).card := by
    rw [card_erase_of_mem sc]
    have := mc.2
    omega
  obtain ⟨a,ae⟩ := card_pos.mp pos
  obtain ⟨as',ac⟩ := mem_erase.mp ae
  obtain ⟨b,bc,sb,ab⟩ := Dense.third E no minimal mc sc ac as'.symm
  have sa := mc.1.1 sc ac as'.symm
  have se := mc.1.1 sc bc sb
  exact clear a sa (miss a ac sa) b se (miss b bc se) (mc.1.1 ac bc ab)

lemma neigh_other (no : Bad E H) (size : H.card = 5)
    (hc : c ∈ H) (hd : d ∈ H) (cd : E.Adj c d) :
    ∃ a ∈ H, E.Adj c a ∧ a ≠ d := by
  let L := H.filter (E.Adj c)
  have dl : d ∈ L := mem_filter.mpr ⟨hd,cd⟩
  have pos : 0 < (L.erase d).card := by
    rw [card_erase_of_mem dl,show L.card = 2 from regular E no size hc]
    decide
  obtain ⟨a,ae⟩ := card_pos.mp pos
  obtain ⟨ad,al⟩ := mem_erase.mp ae
  exact ⟨a,(mem_filter.mp al).1,(mem_filter.mp al).2,ad⟩

/-- Every edge of the five-cycle can be left as the only monochromatic
edge of a two-colouring. The opposite class is independent. -/
lemma single_edge (no : Bad E H) (size : H.card = 5)
    (hc : c ∈ H) (hd : d ∈ H) (cd : E.Adj c d) :
    ∃ I : Finset (Fin n), E.IsIndepSet (I : Set (Fin n)) ∧
      ∀ u ∈ H, u ∉ I → ∀ v ∈ H, v ∉ I → E.Adj u v → u = c ∨ u = d := by
  obtain ⟨a,ha,ca,ad⟩ := neigh_other E no size hc hd cd
  obtain ⟨b,hb,db,bc⟩ := neigh_other E no size hd hc cd.symm
  have ab : a ≠ b := by
    rintro rfl
    exact no_tri E no size hc hd ha cd ca db
  have nb : ¬ E.Adj a b := fun e =>
    no_square E no size hc hd hb ha cd db e.symm ca.symm bc.symm ad.symm
  refine ⟨{a,b},?_,?_⟩
  · intro u hu v hv uv e
    simp only [mem_coe,mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact uv rfl
    · exact nb e
    · exact nb e.symm
    exact uv rfl
  intro u hu ui v hv vi uv
  by_contra! miss
  have ua : u ≠ a := fun e => ui (by simp [e])
  have ub : u ≠ b := fun e => ui (by simp [e])
  have va : v ≠ a := fun e => vi (by simp [e])
  have vb : v ≠ b := fun e => vi (by simp [e])
  have vc : v ≠ c := by
    rintro rfl
    exact ua ((neighbours E no size hv hd ha cd ca ad.symm hu uv.symm).resolve_left miss.2)
  have vd : v ≠ d := by
    rintro rfl
    exact ub ((neighbours E no size hv hc hb cd.symm db bc.symm hu uv.symm).resolve_left miss.1)
  have sub : ({u,v,a,b,c,d} : Finset (Fin n)) ⊆ H :=
    insert_subset hu (insert_subset hv (insert_subset ha (insert_subset hb
      (insert_subset hc (singleton_subset_iff.mpr hd)))))
  have le := card_le_card sub
  simp [size,uv.ne,ua,ub,miss.1,miss.2,va,vb,vc,vd,ab,ca.ne.symm,ad,bc,db.ne.symm,cd.ne] at le

/-- An s-exclusive neighbour cannot extend a common cycle edge.
Otherwise we leave that edge monochromatic and activate its extension. -/
lemma avoid_adj (no : ¬ HasHit E) (minimal : ∀ D, D < E → HasHit D)
    (A B : Finset (Fin n)) (s t : Fin n)
    (out : ∀ v ∉ U, N E v = ∅)
    (cover : ∀ x ∈ U, x ∉ ({s,t} : Finset (Fin n)) → x ∈ A ∪ B)
    (freeA : ∀ C, E.IsBigMaximalClique C → ¬ C ⊆ A)
    (freeB : ∀ C, E.IsBigMaximalClique C → ¬ C ⊆ B)
    (size : (N E s ∩ N E t).card = 5) (sx : E.Adj s x) (_tx : ¬ E.Adj t x)
    (hc : c ∈ N E s ∩ N E t) (hd : d ∈ N E s ∩ N E t)
    (xc : E.Adj x c) (xd : E.Adj x d) : ¬ E.Adj c d := by
  intro cd
  have bad : Bad E (N E s ∩ N E t) :=
    two_stars_color E no minimal A B s t out cover freeA freeB
  obtain ⟨I,ind,only⟩ := single_edge E bad size hc hd cd
  let p := fun y => ¬ E.Adj t y ∨ y ∈ I
  let q := fun y => y ∉ I
  apply two_stars_custom E no A B s t out cover freeA freeB p q
  · intro C mc sc
    by_contra! miss
    have off {v : Fin n} (vc : v ∈ C) (sv : s ≠ v) :
        v ∈ N E s ∩ N E t ∧ v ∉ I := by
      have e := mc.1.1 sc vc sv
      have m := miss v vc e
      exact ⟨mem_inter.mpr ⟨(memN E).mpr e,(memN E).mpr
        (not_not.mp (fun h => m (.inl h)))⟩,fun h => m (.inr h)⟩
    obtain ⟨u,uc,xu⟩ := escapes_neighbor E x C mc
    have su : s ≠ u := by rintro rfl; exact xu sx.symm
    obtain ⟨v,vc,sv,uv⟩ := Dense.third E no minimal mc sc uc su
    obtain ⟨hu,ui⟩ := off uc su
    obtain ⟨hv,vi⟩ := off vc sv
    rcases only u hu ui v hv vi (mc.1.1 uc vc uv) with e|e
    · exact xu (e.symm ▸ xc)
    exact xu (e.symm ▸ xd)
  · apply off_pair E no minimal q
    intro u _ hu v _ hv uv
    exact ind (not_not.mp hu) (not_not.mp hv) uv.ne uv
  intro u _ tu pu qu
  exact (qu (pu.resolve_left (not_not.mpr tu))).elim

/-- The independence number of the five-cycle is at most two. -/
lemma alpha_two (no : Bad E H) (size : H.card = 5) {I : Finset (Fin n)} (inc : I ⊆ H)
    (ind : E.IsIndepSet (I : Set (Fin n))) : I.card ≤ 2 := by
  by_contra! big
  obtain ⟨u,ui⟩ := card_pos.mp (by omega : 0 < I.card)
  obtain ⟨a,ah,b,bh,au,bu,ua,ub,ab⟩ := outside_pair E no (inc ui)
  have le : ((H.erase u) \ H.filter (E.Adj u)).card ≤ 2 := by
    rw [card_sdiff_of_subset, card_erase_of_mem (inc ui), regular E no size (inc ui),size]
    intro y hy
    exact mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm,(mem_filter.mp hy).1⟩
  have sub : I.erase u ⊆ (H.erase u) \ H.filter (E.Adj u) := by
    intro y hy
    obtain ⟨yu,yi⟩ := mem_erase.mp hy
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨yu,inc yi⟩,fun he =>
      ind ui yi yu.symm (mem_filter.mp he).2⟩
  have eq := eq_of_subset_of_card_le sub (by rw [card_erase_of_mem ui]; omega)
  have ai : a ∈ I.erase u := by
    rw [eq]
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨au,ah⟩,fun he => ua (mem_filter.mp he).2⟩
  have bi : b ∈ I.erase u := by
    rw [eq]
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨bu,bh⟩,fun he => ub (mem_filter.mp he).2⟩
  exact ind (mem_of_mem_erase ai) (mem_of_mem_erase bi) ab.ne ab

/-- After deleting c, the two colours of the remaining path can
be oriented so a given singleton is of the first colour. -/
private lemma orient (no : Bad E H) (size : H.card = 5)
    (hc : c ∈ H) (K : Finset (Fin n)) (one : K.card ≤ 1) :
    ∃ p : Fin n → Prop, (∀ y ∈ K, p y) ∧
      ∀ u ∈ H, u ≠ c → ∀ v ∈ H, v ≠ c → E.Adj u v → ¬ (p u ↔ p v) := by
  obtain ⟨r,color⟩ := small_color E (H.erase c) (by rw [card_erase_of_mem hc,size])
  have proper (u : Fin n) (hu : u ∈ H) (uc : u ≠ c) (v : Fin n)
      (hv : v ∈ H) (vc : v ≠ c) (uv : E.Adj u v) : ¬ (r u ↔ r v) := by
    have pair : Maximal (fun q : Finset (Fin n) => q ⊆ H.erase c ∧
        E.IsClique (q : Set (Fin n))) {u,v} := by
      refine ⟨⟨insert_subset (mem_erase.mpr ⟨uc,hu⟩)
        (singleton_subset_iff.mpr (mem_erase.mpr ⟨vc,hv⟩)),?_⟩,?_⟩
      · rw [coe_insert,coe_singleton]
        exact isClique_pair.mpr (fun _ => uv)
      intro q mq sub x xq
      by_contra miss
      simp only [mem_insert,mem_singleton,not_or] at miss
      exact no_tri E no size hu hv (mem_of_mem_erase (mq.1 xq)) uv
        (mq.2 (sub (mem_insert_self _ _)) xq (Ne.symm miss.1))
        (mq.2 (sub (mem_insert_of_mem (mem_singleton_self _))) xq (Ne.symm miss.2))
    obtain ⟨⟨a,aa,ra⟩,b,bb,rb⟩ := color _ (by simp [uv.ne]) pair
    simp only [mem_insert,mem_singleton] at aa bb
    rcases aa with rfl|rfl <;> rcases bb with rfl|rfl <;> tauto
  by_cases hit : ∀ y ∈ K, r y
  · exact ⟨r,hit,proper⟩
  push Not at hit
  obtain ⟨a,ha,na⟩ := hit
  refine ⟨fun y => ¬ r y,fun y hy => (card_le_one.mp one a ha y hy) ▸ na,?_⟩
  exact fun u hu uc v hv vc uv eq => proper u hu uc v hv vc uv (not_iff_not.mp eq)

theorem two_exclusive (no : ¬ HasHit E) (minimal : ∀ D, D < E → HasHit D)
    (A B : Finset (Fin n)) (s t : Fin n)
    (out : ∀ v ∉ U, N E v = ∅)
    (cover : ∀ x ∈ U, x ∉ ({s,t} : Finset (Fin n)) → x ∈ A ∪ B)
    (freeA : ∀ C, E.IsBigMaximalClique C → ¬ C ⊆ A)
    (freeB : ∀ C, E.IsBigMaximalClique C → ¬ C ⊆ B)
    (size : (N E s ∩ N E t).card = 5) (hc : c ∈ N E s ∩ N E t) :
    2 ≤ ((N E s \ N E t).filter (E.Adj c)).card := by
  let H := N E s ∩ N E t
  let X := N E s \ N E t
  let I := X.filter (E.Adj c)
  let K := (H.erase c).filter (fun y => ∃ x ∈ I, E.Adj x y)
  have bad : Bad E H := two_stars_color E no minimal A B s t out cover freeA freeB
  by_contra! few
  have one : I.card ≤ 1 := by change I.card < 2 at few; omega
  have kn : K.card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨ue,x,hx,xu⟩ := mem_filter.mp hu
    obtain ⟨ve,y,hy,yv⟩ := mem_filter.mp hv
    have eq : x = y := card_le_one.mp one x hx y hy
    subst y
    obtain ⟨xm,cx⟩ := mem_filter.mp hx
    have sx := (memN E).mp (mem_sdiff.mp xm).1
    have tx : ¬ E.Adj t x := fun e => (mem_sdiff.mp xm).2 ((memN E).mpr e)
    have ind : E.IsIndepSet (↑(H.filter (E.Adj x)) : Set (Fin n)) := by
      intro a am b bm _
      obtain ⟨ha,xa⟩ := mem_filter.mp am
      obtain ⟨hb,xb⟩ := mem_filter.mp bm
      exact avoid_adj E no minimal A B s t out cover freeA freeB size sx tx ha hb xa xb
    have lim := alpha_two E bad size (filter_subset _ H) ind
    have small : ((H.filter (E.Adj x)).erase c).card ≤ 1 := by
      rw [card_erase_of_mem (mem_filter.mpr ⟨show c ∈ H from hc,cx.symm⟩)]
      omega
    exact card_le_one.mp small u (mem_erase.mpr ⟨(mem_erase.mp ue).1,
      mem_filter.mpr ⟨mem_of_mem_erase ue,xu⟩⟩) v
        (mem_erase.mpr ⟨(mem_erase.mp ve).1,mem_filter.mpr ⟨mem_of_mem_erase ve,yv⟩⟩)
  obtain ⟨r,chosen,proper⟩ := orient E bad size hc K kn
  let p := fun y => if y ∈ H then y = c ∨ r y else ¬ E.Adj c y
  let q := fun y => y ∉ H ∨ y = c ∨ ¬ r y
  have split {u : Fin n} (su : E.Adj s u) (pu : ¬ p u) :
      (u ∈ H ∧ u ≠ c ∧ ¬ r u) ∨ u ∈ I := by
    by_cases uh : u ∈ H
    · exact .inl ⟨uh,by simpa [p,uh] using pu⟩
    have ut : u ∉ N E t := fun e => uh (mem_inter.mpr ⟨(memN E).mpr su,e⟩)
    exact .inr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(memN E).mpr su,ut⟩,
      by simpa [p,uh] using pu⟩)
  have clash {u v : Fin n} (uh : u ∈ H) (uc : u ≠ c) (nr : ¬ r u)
      (vi : v ∈ I) (vu : E.Adj v u) : False :=
    nr (chosen u (mem_filter.mpr ⟨mem_erase.mpr ⟨uc,uh⟩,v,vi,vu⟩))
  apply two_stars_custom E no A B s t out cover freeA freeB p q
  · apply off_pair E no minimal p
    intro u su pu v sv pv uv
    rcases split su pu with ⟨uh,uc,ru⟩|ui <;> rcases split sv pv with ⟨vh,vc,rv⟩|vi
    · exact proper u uh uc v vh vc uv ⟨fun e => (ru e).elim,fun e => (rv e).elim⟩
    · exact clash uh uc ru vi uv.symm
    · exact clash vh vc rv ui uv
    exact uv.ne (card_le_one.mp one u ui v vi)
  · apply off_pair E no minimal q
    intro u _ qu v _ qv uv
    simp only [q,not_or,not_not] at qu qv
    exact proper u qu.1 qu.2.1 v qv.1 qv.2.1 uv ⟨fun _ => qv.2.2,fun _ => qu.2.2⟩
  intro v sv tv pv qv x sx tx px vx
  have vh : v ∈ H := mem_inter.mpr ⟨(memN E).mpr sv,(memN E).mpr tv⟩
  have xh : x ∉ H := fun h => tx ((memN E).mp (mem_inter.mp h).2)
  simp only [p,q,if_pos vh,if_neg xh] at pv qv px
  have eq : v = c := by tauto
  exact px (eq ▸ vx)

theorem degree_ten (no : ¬ HasHit E) (minimal : ∀ D, D < E → HasHit D)
    (A B : Finset (Fin n)) (s t : Fin n)
    (out : ∀ v ∉ U, N E v = ∅)
    (cover : ∀ x ∈ U, x ∉ ({s,t} : Finset (Fin n)) → x ∈ A ∪ B)
    (freeA : ∀ C, E.IsBigMaximalClique C → ¬ C ⊆ A)
    (freeB : ∀ C, E.IsBigMaximalClique C → ¬ C ⊆ B)
    (size : (N E s ∩ N E t).card = 5) :
    10 ≤ (N E s).card := by
  let H := N E s ∩ N E t
  let X := N E s \ N E t
  have bad : Bad E H := two_stars_color E no minimal A B s t out cover freeA freeB
  have low (c : Fin n) (hc : c ∈ H) : 2 ≤ (X.filter (E.Adj c)).card :=
    two_exclusive E no minimal A B s t out cover freeA freeB size hc
  have high (x : Fin n) (hx : x ∈ X) : (H.filter (E.Adj x)).card ≤ 2 := by
    apply alpha_two E bad size (filter_subset _ H)
    intro a am b bm _
    obtain ⟨ha,xa⟩ := mem_filter.mp am
    obtain ⟨hb,xb⟩ := mem_filter.mp bm
    have sx := (memN E).mp (mem_sdiff.mp hx).1
    have tx : ¬ E.Adj t x := fun e => (mem_sdiff.mp hx).2 ((memN E).mpr e)
    exact avoid_adj E no minimal A B s t out cover freeA freeB size sx tx ha hb xa xb
  have turn : (∑ c ∈ H, (X.filter (E.Adj c)).card) =
      ∑ x ∈ X, (H.filter (E.Adj x)).card := by
    simp only [card_filter]
    rw [sum_comm]
    simp [E.adj_comm]
  have l := sum_le_sum (s := H) low
  have h := sum_le_sum (s := X) high
  rw [sum_const,smul_eq_mul,turn] at l
  rw [sum_const,smul_eq_mul] at h
  have sh : H.card = 5 := size
  have sp : X.card + H.card = (N E s).card := card_sdiff_add_card_inter _ _
  omega

theorem common_degree (no : ¬ HasHit E) (minimal : ∀ D, D < E → HasHit D)
    (A B : Finset (Fin n)) (s t : Fin n)
    (out : ∀ v ∉ U, N E v = ∅)
    (cover : ∀ x ∈ U, x ∉ ({s,t} : Finset (Fin n)) → x ∈ A ∪ B)
    (freeA : ∀ C, E.IsBigMaximalClique C → ¬ C ⊆ A)
    (freeB : ∀ C, E.IsBigMaximalClique C → ¬ C ⊆ B)
    (size : (N E s ∩ N E t).card = 5)
    (st : s ≠ t) (hc : c ∈ N E s ∩ N E t)
    {a : Fin n} (as' : a ≠ s) (at' : a ≠ t) (sa : ¬ E.Adj s a)
    (ta : ¬ E.Adj t a) (ca : E.Adj c a) :
    9 ≤ (N E c).card := by
  have nst : ¬ E.Adj s t :=
    fun e => no_two_stars E no minimal A B s t out cover freeA freeB ⟨fun _ => False,.inl e⟩
  have bad : Bad E (N E s ∩ N E t) := two_stars_color E no minimal A B s t out cover freeA freeB
  let F := (N E s).filter (E.Adj c)
  let X := (N E s \ N E t).filter (E.Adj c)
  let Y := (N E t \ N E s).filter (E.Adj c)
  let C := (N E s ∩ N E t).filter (E.Adj c)
  have cx : 2 ≤ X.card := two_exclusive E no minimal A B s t out cover freeA freeB size hc
  have cy : 2 ≤ Y.card := two_exclusive E no minimal A B t s out
    (by rw [show ({t,s} : Finset (Fin n)) = {s,t} by ext; simp [or_comm]]; exact cover) freeA freeB
    (by rw [inter_comm]; exact size) (by rw [inter_comm]; exact hc)
  have cc : C.card = 2 := regular E bad size hc
  have parts : F = X ∪ C := by
    ext u
    simp only [F,X,C,mem_union,mem_filter,mem_sdiff,mem_inter]
    tauto
  have dis : Disjoint X C := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp (mem_filter.mp hx).1).2 (mem_inter.mp (mem_filter.mp hy).1).2
  have four : 4 ≤ F.card := by rw [parts,card_union_of_disjoint dis]; omega
  have dis' : Disjoint F Y := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp (mem_filter.mp hy).1).2 (mem_filter.mp hx).1
  have other (v : Fin n) (sv : ¬ E.Adj s v) (tv : ¬ E.Adj t v) : v ∉ F ∪ Y := by
    intro h
    rcases mem_union.mp h with f|y
    · exact sv ((memN E).mp (mem_filter.mp f).1)
    exact tv ((memN E).mp (mem_sdiff.mp (mem_filter.mp y).1).1)
  have cs := ((memN E).mp (mem_inter.mp hc).1).symm
  have ct := ((memN E).mp (mem_inter.mp hc).2).symm
  have inc : insert a (insert s (insert t (F ∪ Y))) ⊆ N E c := by
    apply insert_subset ((memN E).mpr ca)
    apply insert_subset ((memN E).mpr cs)
    apply insert_subset ((memN E).mpr ct)
    apply union_subset
    · exact fun _ h => (memN E).mpr (mem_filter.mp h).2
    exact fun _ h => (memN E).mpr (mem_filter.mp h).2
  have le := card_le_card inc
  have ns := other s (fun e => e.ne rfl) (fun e => nst e.symm)
  have nt := other t nst (fun e => e.ne rfl)
  have na := other a sa ta
  rw [card_insert_of_notMem (by simp only [mem_insert]; tauto),
      card_insert_of_notMem (by simp only [mem_insert]; tauto),
      card_insert_of_notMem nt,card_union_of_disjoint dis'] at le
  omega

end E151Next.FiveStars
#print axioms E151Next.FiveStars.degree_ten
#print axioms E151Next.FiveStars.common_degree
