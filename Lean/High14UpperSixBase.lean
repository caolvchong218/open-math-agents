import High14UpperBase
import HighSwapExceptional
import HighSwapPivots

namespace E151Next.Frontier14.Six
open SimpleGraph Finset E151Bounded E151Next.HighSwap OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {u : Fin n}

lemma exceptional_not_adj {u y : Fin n} (hy : y ∈ exceptional G u) : ¬ G.Adj u y :=
  (mem_filter.mp (mem_filter.mp hy).1).2.2.1

lemma exceptional_unique {u y x w : Fin n} (hy : y ∈ exceptional G u)
    (xn : x ∈ N G u) (yx : G.Adj y x) (wn : w ∈ N G u) (yw : G.Adj y w) : x = w := by
  have hc : ((N G u).filter (G.Adj y)).card = 1 :=
    (mem_filter.mp (mem_filter.mp hy).1).2.2.2
  exact (card_le_one.mp hc.le) x (mem_filter.mpr ⟨xn,yx⟩) w (mem_filter.mpr ⟨wn,yw⟩)

lemma exceptional_alone {u y : Fin n} (hy : y ∈ exceptional G u)
    {q : Finset (Fin n)} (hq : G.IsBigMaximalClique q) (sub : q ⊆ insert y (N G u)) :
    False := by
  obtain ⟨x,xn,xy,t,xt,yt⟩ := (mem_filter.mp hy).2
  have yq : y ∈ q := by
    obtain ⟨a,ha,na⟩ := escapes_neighbor G u q hq
    rcases mem_insert.mp (sub ha) with rfl|an
    · exact ha
    exact (na ((memN G).mp an)).elim
  obtain ⟨a,ha,na⟩ := escapes_neighbor G t q hq
  have ay : a ≠ y := by rintro rfl; exact na yt.symm
  have an := (mem_insert.mp (sub ha)).resolve_left ay
  have eq := exceptional_unique G hy xn xy.symm an (hq.1.1 yq ha (Ne.symm ay))
  exact na (eq ▸ xt.symm)


lemma obstruction_pair (bad : ¬ G.cliqueTransversalNumber ≤ n - 14)
    (hd : (N G u).card = 11) (T : Finset (Fin n))
    (ht : T ⊆ exceptional G u) (size : T.card = 3) :
    ∃ q, G.IsBigMaximalClique q ∧ q ⊆ T ∪ N G u ∧
      ∃ a ∈ T, a ∈ q ∧ ∃ b ∈ T, b ∈ q ∧ a ≠ b := by
  have dis : Disjoint T (N G u) :=
    disjoint_left.mpr fun _ h hn => exceptional_not_adj G (ht h) ((memN G).mp hn)
  have sz : 13 + 1 ≤ (T ∪ N G u).card := by
    rw [card_union_of_disjoint dis,size,hd]
  obtain ⟨q,hq,sub⟩ := large_set G (d := 13) bad _ sz
  obtain ⟨a,ha,na⟩ := escapes_neighbor G u q hq
  have at' : a ∈ T := (mem_union.mp (sub ha)).resolve_right (fun h => na ((memN G).mp h))
  refine ⟨q,hq,sub,a,at',ha,?_⟩
  by_contra! none
  apply exceptional_alone G (ht at') hq
  intro b hb
  rcases mem_union.mp (sub hb) with bt|bn
  · exact mem_insert.mpr (Or.inl (none b bt hb).symm)
  exact mem_insert_of_mem bn

lemma bare_few (bad : ¬ G.cliqueTransversalNumber ≤ n - 14)
    (hd : (N G u).card = 11) (y : Fin n) :
    ((exceptional G u).filter (Bare G y)).card ≤ 2 := by
  by_contra! many
  let S := (exceptional G u).filter (Bare G y)
  change 2 < S.card at many
  obtain ⟨a,b,ha,hb,ab⟩ := one_lt_card_iff.mp (show 1 < S.card by omega)
  obtain ⟨c,hc,ca,cb⟩ : ∃ c ∈ S, c ≠ a ∧ c ≠ b := by
    by_contra! none
    have sub : S ⊆ {a,b} := by
      intro v hv
      simp only [mem_insert,mem_singleton]
      exact or_iff_not_imp_left.mpr (none v hv)
    exact many.not_ge ((card_le_card sub).trans (by simp [ab]))
  let T : Finset (Fin n) := {c,a,b}
  have sub : T ⊆ S := insert_subset hc (insert_subset ha (singleton_subset_iff.mpr hb))
  have sz : T.card = 3 := by simp [T,ca,cb,ab]
  obtain ⟨q,hq,_,a,ha,aq,b,hb,bq,ab⟩ :=
    obstruction_pair G bad hd T (sub.trans (filter_subset _ _)) sz
  have ya : Bare G y a := (mem_filter.mp (sub ha)).2
  have yb : Bare G y b := (mem_filter.mp (sub hb)).2
  exact ya.2 b yb.1 (hq.1.1 aq bq ab)

def share (u y z : Fin n) := ∃ x ∈ N G u, G.Adj y x ∧ G.Adj z x

noncomputable def group (u y : Fin n) :=
  (exceptional G u).filter (share G u y)

lemma self_group {y : Fin n} (hy : y ∈ exceptional G u) : y ∈ group G u y := by
  obtain ⟨x,hx,xy,_⟩ := (mem_filter.mp hy).2
  exact mem_filter.mpr ⟨hy,x,hx,xy.symm,xy.symm⟩

lemma group_le (cover : ∀ (u v : Fin n) (C : Finset (Fin n)),
      (∀ x y, G.Adj u x → ¬ G.Adj v x → G.Adj v y → ¬ G.Adj u y →
        G.Adj x y → x ∈ C ∨ y ∈ C) →
      (univ.filter fun x => (G.Adj u x ∨ G.Adj v x) ∧ x ∉ C).card < 14)
    (hd : (N G u).card = 11) {y : Fin n} (hy : y ∈ exceptional G u) :
    (group G u y).card ≤ 3 := by
  obtain ⟨x,hx,xy,_⟩ := (mem_filter.mp hy).2
  have hc := charge G (h := 14) cover u x {x} (group G u y)
    (singleton_subset_iff.mpr hx) (by
      intro z hz
      obtain ⟨hz,a,ha,ya,za⟩ := mem_filter.mp hz
      have ax := exceptional_unique G hy ha ya hx xy.symm
      subst a
      refine ⟨exceptional_not_adj G hz,za.symm,?_⟩
      intro w uw _ wz
      exact mem_singleton.mpr (exceptional_unique G hz ((memN G).mpr uw) wz.symm hx za))
  rw [card_singleton] at hc
  omega

lemma unshared {y z : Fin n} (hz : z ∈ exceptional G u)
    (no : z ∉ group G u y) : ¬ share G u y z :=
  fun h => no (mem_filter.mpr ⟨hz,h⟩)

lemma share_symm {y z : Fin n} (h : share G u y z) : share G u z y := by
  obtain ⟨x,hx,hy,hz⟩ := h
  exact ⟨x,hx,hz,hy⟩

lemma no_extension {q : Finset (Fin n)} (hq : G.IsBigMaximalClique q)
    {a b : Fin n} (ha : a ∈ q) (hb : b ∈ q)
    (ea : a ∈ exceptional G u) (eb : b ∈ exceptional G u)
    (ns : ¬ share G u a b) : ∀ w ∈ q, w ∉ N G u := by
  intro w hw wn
  have aw : a ≠ w := fun h => exceptional_not_adj G ea (h.symm ▸ (memN G).mp wn)
  have bw : b ≠ w := fun h => exceptional_not_adj G eb (h.symm ▸ (memN G).mp wn)
  exact ns ⟨w,wn,hq.1.1 ha hw aw,hq.1.1 hb hw bw⟩

lemma forced_triple (bad : ¬ G.cliqueTransversalNumber ≤ n - 14)
    (hd : (N G u).card = 11) (T : Finset (Fin n))
    (ht : T ⊆ exceptional G u) (size : T.card = 3)
    (safe : ∀ a ∈ T, ∀ b ∈ T, G.Adj a b → ¬ share G u a b ∧ ¬ Bare G a b) :
    G.IsBigMaximalClique T := by
  obtain ⟨q,hq,sub,a,ha,aq,b,hb,bq,ab⟩ := obstruction_pair G bad hd T ht size
  have adj := hq.1.1 aq bq ab
  obtain ⟨ns,nb⟩ := safe a ha b hb adj
  have inc : q ⊆ T := fun w hw =>
    (mem_union.mp (sub hw)).resolve_right (no_extension G hq aq bq (ht ha) (ht hb) ns w hw)
  obtain ⟨z,az,bz⟩ : ∃ z, G.Adj a z ∧ G.Adj b z := by
    by_contra! fail
    exact nb ⟨adj,fail⟩
  obtain ⟨w,wq,nw⟩ := escapes_neighbor G z q hq
  have wa : w ≠ a := by rintro rfl; exact nw az.symm
  have wb : w ≠ b := by rintro rfl; exact nw bz.symm
  have big : 3 ≤ q.card := by
    have inc' : ({w,a,b} : Finset (Fin n)) ⊆ q :=
      insert_subset wq (insert_subset aq (singleton_subset_iff.mpr bq))
    simpa [wa,wb,ab] using card_le_card inc'
  exact (eq_of_subset_of_card_le inc (size.le.trans big)) ▸ hq

lemma bare_symm {a b : Fin n} (h : Bare G a b) : Bare G b a :=
  ⟨h.1.symm,fun z bz az => h.2 z az bz⟩

lemma triple_safe (bad : ¬ G.cliqueTransversalNumber ≤ n - 14)
    (hd : (N G u).card = 11) {a b c : Fin n}
    (ha : a ∈ exceptional G u) (hb : b ∈ exceptional G u) (hc : c ∈ exceptional G u)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (s1 : G.Adj a b → ¬ share G u a b ∧ ¬ Bare G a b)
    (s2 : G.Adj a c → ¬ share G u a c ∧ ¬ Bare G a c)
    (s3 : G.Adj b c → ¬ share G u b c ∧ ¬ Bare G b c) :
    G.IsBigMaximalClique {a,b,c} := by
  apply forced_triple G bad hd _ (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc)))
    (by simp [ab,ac,bc])
  have inv {i j : Fin n} (h : G.Adj i j → ¬ share G u i j ∧ ¬ Bare G i j)
      (e : G.Adj j i) : ¬ share G u j i ∧ ¬ Bare G j i :=
    ⟨fun p => (h e.symm).1 (share_symm G p),fun p => (h e.symm).2 (bare_symm G p)⟩
  intro i hi j hj e
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl
  · exact (e.ne rfl).elim
  · exact s1 e
  · exact s2 e
  · exact inv s1 e
  · exact (e.ne rfl).elim
  · exact s3 e
  · exact inv s2 e
  · exact inv s3 e
  · exact (e.ne rfl).elim

variable {U : Finset (Fin n)}

lemma trans {a b c : Fin n} (hb : b ∈ exceptional G u)
    (ab : share G u a b) (bc : share G u b c) : share G u a c := by
  obtain ⟨x,hx,ax,bx⟩ := ab
  obtain ⟨y,hy,by',cy⟩ := bc
  have eq := exceptional_unique G hb hx bx hy by'
  exact ⟨x,hx,ax,eq.symm ▸ cy⟩

lemma mates {a b : Fin n} (ha : a ∈ exceptional G u) (hb : b ∈ exceptional G u)
    (ab : share G u a b) : group G u a = group G u b := by
  ext z
  simp only [group,mem_filter]
  exact and_congr_right fun _ => ⟨trans G ha (share_symm G ab),trans G hb ab⟩

lemma obstruct (D : Data G U) (hd : (N G u).card = 11) {a b c : Fin n}
    (ha : a ∈ exceptional G u) (hb : b ∈ exceptional G u) (hc : c ∈ exceptional G u)
    (ab : a ≠ b) (na : ¬G.Adj a b)
    (ca : c ∉ group G u a) (cb : c ∉ group G u b) : Bare G a c ∨ Bare G b c := by
  by_contra! none
  have ac : a ≠ c := fun e => ca (e ▸ self_group G ha)
  have bc : b ≠ c := fun e => cb (e ▸ self_group G hb)
  have hq := triple_safe G D.fail hd ha hb hc ab ac bc (fun e => (na e).elim)
    (fun _ => ⟨unshared G hc ca,none.1⟩) (fun _ => ⟨unshared G hc cb,none.2⟩)
  exact na (hq.1.1 (by simp) (by simp) ab)

/-- In a large exceptional set, every pair with the same label is adjacent. -/
lemma clique (D : Data G U) (hd : (N G u).card = 11)
    (big : 7 ≤ (exceptional G u).card) {a b : Fin n}
    (ha : a ∈ exceptional G u) (hb : b ∈ exceptional G u)
    (ab : a ≠ b) (same : share G u a b) : G.Adj a b := by
  by_contra na
  let E := exceptional G u
  let Y := group G u a ∪ E.filter (Bare G b)
  have sz : Y.card ≤ 5 := (card_union_le _ _).trans
    (Nat.add_le_add (group_le G D.cover hd ha) (bare_few G D.fail hd b))
  have le : 1 < (E \ Y).card := by
    have h := le_card_sdiff Y E
    change 7 ≤ E.card at big
    omega
  obtain ⟨x,y,hx,hy,xy⟩ := one_lt_card_iff.mp le
  have row (z : Fin n) (hz : z ∈ E \ Y) :
      z ∈ E ∧ z ∉ group G u b ∧ ¬ Bare G b z ∧ Bare G a z := by
    obtain ⟨ze,miss⟩ := mem_sdiff.mp hz
    have za : z ∉ group G u a := fun h => miss (mem_union_left _ h)
    have zb : z ∉ group G u b := by rwa [← mates G ha hb same]
    have nb : ¬ Bare G b z := fun h => miss (mem_union_right _ (mem_filter.mpr ⟨ze,h⟩))
    exact ⟨ze,zb,nb,(obstruct G D hd ha hb ze ab na za zb).resolve_right nb⟩
  obtain ⟨xe,xb,nbx,ax⟩ := row x hx
  obtain ⟨ye,yb,nby,ay⟩ := row y hy
  have no : ¬ G.Adj x y := fun e => ax.2 y ay.1 e
  have bx : b ≠ x := fun e => xb (e ▸ self_group G hb)
  have by' : b ≠ y := fun e => yb (e ▸ self_group G hb)
  have hq := triple_safe G D.fail hd hb xe ye bx by' xy
    (fun _ => ⟨unshared G xe xb,nbx⟩) (fun _ => ⟨unshared G ye yb,nby⟩)
    (fun e => (no e).elim)
  exact no (hq.1.1 (by simp) (by simp) xy)

/-- If a,b,c are three vertices in a common group, a maximal clique
blocking a,b,w with w outside the group cannot omit w. -/
lemma third (D : Data G U) (hd : (N G u).card = 11)
    {a b c w : Fin n} (ha : a ∈ exceptional G u) (hb : b ∈ exceptional G u)
    (hw : w ∈ exceptional G u) (ab : a ≠ b) (ac : G.Adj a c) (bc : G.Adj b c)
    (same : share G u a c) (wa : w ∉ group G u a) (wb : w ∉ group G u b) :
    ¬ G.Adj c w ∧ (G.Adj a w ∨ Bare G b w) := by
  have aw : a ≠ w := fun e => wa (e ▸ self_group G ha)
  have bw : b ≠ w := fun e => wb (e ▸ self_group G hb)
  let T : Finset (Fin n) := {a,b,w}
  have ht : T ⊆ exceptional G u := insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hw))
  obtain ⟨q,hq,sub,x,hx,xq,y,hy,yq,xy⟩ := obstruction_pair G D.fail hd T ht (by simp [T,ab,aw,bw])
  have both (v : Fin n) (hv : v ∈ q) (notw : v ≠ w) : G.Adj c v := by
    rcases mem_union.mp (sub hv) with t|n
    · simp only [T,mem_insert,mem_singleton] at t
      rcases t with rfl|rfl|rfl
      · exact ac.symm
      · exact bc.symm
      exact (notw rfl).elim
    have aq : a ∈ q ∨ w ∈ q := by
      simp only [T,mem_insert,mem_singleton] at hx hy
      grind
    rcases aq with aq|wq
    · obtain ⟨h,hn,ah,ch⟩ := same
      have av : a ≠ v := fun eq => exceptional_not_adj G ha (eq.symm ▸ (memN G).mp n)
      have e := exceptional_unique G ha hn ah n (hq.1.1 aq hv av)
      exact e ▸ ch
    have other : ∃ t ∈ q, t ∈ T ∧ t ≠ w := by
      by_cases e : x = w
      · exact ⟨y,yq,hy,fun f => xy (e.trans f.symm)⟩
      exact ⟨x,xq,hx,e⟩
    obtain ⟨t,tq,tm,tn⟩ := other
    have ns : ¬ share G u t w := by
      simp only [T,mem_insert,mem_singleton] at tm
      rcases tm with rfl|rfl|rfl
      · exact unshared G hw wa
      · exact unshared G hw wb
      exact (tn rfl).elim
    exact (no_extension G hq tq wq (ht tm) hw ns v hv n).elim
  obtain ⟨v,hv,cv⟩ := escapes_neighbor G c q hq
  have vw : v = w := Classical.byContradiction fun h => cv (both v hv h)
  subst v
  refine ⟨cv,or_iff_not_imp_left.mpr ?_⟩
  intro naw
  have aq : a ∉ q := fun h => naw (hq.1.1 h hv aw)
  have bq : b ∈ q := by
    simp only [T,mem_insert,mem_singleton] at hx hy
    grind
  have sub' : q ⊆ {b,w} := by
    intro z hz
    have t := (mem_union.mp (sub hz)).resolve_right
      (no_extension G hq bq hv hb hw (unshared G hw wb) z hz)
    exact (mem_insert.mp t).resolve_left (fun e => aq (e ▸ hz))
  refine ⟨hq.1.1 bq hv bw,?_⟩
  intro z bz wz
  obtain ⟨t,tq,nt⟩ := escapes_neighbor G z q hq
  rcases mem_insert.mp (sub' tq) with e|e
  · exact nt (e.symm ▸ bz.symm)
  exact nt ((mem_singleton.mp e).symm ▸ wz.symm)

end E151Next.Frontier14.Six
#print axioms E151Next.Frontier14.Six.clique
#print axioms E151Next.Frontier14.Six.third
