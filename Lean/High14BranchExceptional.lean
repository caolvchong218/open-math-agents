import High14UpperBase
import HighSwapExceptional
import HighSwapPivots

namespace E151Next.Frontier14
open SimpleGraph Finset E151Bounded E151Next.HighSwap OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {u : Fin n}

private lemma exceptional_not_adj {u y : Fin n} (hy : y ∈ exceptional G u) : ¬ G.Adj u y :=
  (mem_filter.mp (mem_filter.mp hy).1).2.2.1

private lemma exceptional_unique {u y x w : Fin n} (hy : y ∈ exceptional G u)
    (xn : x ∈ N G u) (yx : G.Adj y x) (wn : w ∈ N G u) (yw : G.Adj y w) : x = w := by
  have hc : ((N G u).filter (G.Adj y)).card = 1 :=
    (mem_filter.mp (mem_filter.mp hy).1).2.2.2
  exact (card_le_one.mp hc.le) x (mem_filter.mpr ⟨xn,yx⟩) w (mem_filter.mpr ⟨wn,yw⟩)

private lemma exceptional_alone {u y : Fin n} (hy : y ∈ exceptional G u)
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


private lemma obstruction_pair (bad : ¬ G.cliqueTransversalNumber ≤ n - 14)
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

private lemma bare_few (bad : ¬ G.cliqueTransversalNumber ≤ n - 14)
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

private def share (u y z : Fin n) := ∃ x ∈ N G u, G.Adj y x ∧ G.Adj z x

private noncomputable def group (u y : Fin n) :=
  (exceptional G u).filter (share G u y)

private lemma self_group {y : Fin n} (hy : y ∈ exceptional G u) : y ∈ group G u y := by
  obtain ⟨x,hx,xy,_⟩ := (mem_filter.mp hy).2
  exact mem_filter.mpr ⟨hy,x,hx,xy.symm,xy.symm⟩

private lemma group_le (cover : ∀ (u v : Fin n) (C : Finset (Fin n)),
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

private lemma unshared {y z : Fin n} (hz : z ∈ exceptional G u)
    (no : z ∉ group G u y) : ¬ share G u y z :=
  fun h => no (mem_filter.mpr ⟨hz,h⟩)

private lemma share_symm {y z : Fin n} (h : share G u y z) : share G u z y := by
  obtain ⟨x,hx,hy,hz⟩ := h
  exact ⟨x,hx,hz,hy⟩

private lemma no_extension {q : Finset (Fin n)} (hq : G.IsBigMaximalClique q)
    {a b : Fin n} (ha : a ∈ q) (hb : b ∈ q)
    (ea : a ∈ exceptional G u) (eb : b ∈ exceptional G u)
    (ns : ¬ share G u a b) : ∀ w ∈ q, w ∉ N G u := by
  intro w hw wn
  have aw : a ≠ w := fun h => exceptional_not_adj G ea (h.symm ▸ (memN G).mp wn)
  have bw : b ≠ w := fun h => exceptional_not_adj G eb (h.symm ▸ (memN G).mp wn)
  exact ns ⟨w,wn,hq.1.1 ha hw aw,hq.1.1 hb hw bw⟩

private lemma forced_triple (bad : ¬ G.cliqueTransversalNumber ≤ n - 14)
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

private lemma bare_symm {a b : Fin n} (h : Bare G a b) : Bare G b a :=
  ⟨h.1.symm,fun z bz az => h.2 z az bz⟩

private lemma triple_safe (bad : ¬ G.cliqueTransversalNumber ≤ n - 14)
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

private theorem exceptional_core14 (bad : ¬ G.cliqueTransversalNumber ≤ n - 14)
    (cover : ∀ (u v : Fin n) (C : Finset (Fin n)),
      (∀ x y, G.Adj u x → ¬ G.Adj v x → G.Adj v y → ¬ G.Adj u y →
        G.Adj x y → x ∈ C ∨ y ∈ C) →
      (univ.filter fun x => (G.Adj u x ∨ G.Adj v x) ∧ x ∉ C).card < 14)
    (hd : (N G u).card = 11) : (exceptional G u).card ≤ 10 := by
  let E := exceptional G u
  let B (a : Fin n) := group G u a ∪ (E.filter (Bare G a))
  have small (a : Fin n) (ha : a ∈ E) : (B a).card ≤ 5 :=
    (card_union_le _ _).trans (Nat.add_le_add (group_le G cover hd ha) (bare_few G bad hd a))
  have self (a : Fin n) (ha : a ∈ E) : a ∈ B a := mem_union_left _ (self_group G ha)
  have safe {a c : Fin n} (hc : c ∈ E) (out : c ∉ B a) :
      G.Adj a c → ¬ share G u a c ∧ ¬ Bare G a c := by
    intro _
    exact ⟨unshared G hc (fun h => out (mem_union_left _ h)),
      fun p => out (mem_union_right _ (mem_filter.mpr ⟨hc,p⟩))⟩
  by_contra! large
  change 10 < E.card at large
  have find (A : Finset (Fin n)) (sz : A.card ≤ 10) : ∃ c ∈ E, c ∉ A := by
    by_contra! h
    exact large.not_ge ((card_le_card (show E ⊆ A from h)).trans sz)
  have third (a b : Fin n) (ha : a ∈ E) (hb : b ∈ E) :
      ∃ c ∈ E, c ∉ B a ∧ c ∉ B b := by
    obtain ⟨c,hc,hn⟩ := find (B a ∪ B b)
      ((card_union_le _ _).trans (Nat.add_le_add (small a ha) (small b hb)))
    exact ⟨c,hc,fun h => hn (mem_union_left _ h),fun h => hn (mem_union_right _ h)⟩
  have clique (a b : Fin n) (ha : a ∈ E) (hb : b ∈ E) (ab : a ≠ b) : G.Adj a b := by
    by_contra no
    obtain ⟨c,hc,nca,ncb⟩ := third a b ha hb
    have ac : a ≠ c := fun e => nca (e ▸ self a ha)
    have bc : b ≠ c := fun e => ncb (e ▸ self b hb)
    have hq := triple_safe G bad hd ha hb hc ab ac bc
      (fun h => (no h).elim) (safe hc nca) (safe hc ncb)
    exact no (hq.1.1 (by simp) (by simp) ab)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < E.card by omega)
  obtain ⟨b,hb,nba,_⟩ := third a a ha ha
  obtain ⟨c,hc,nca,ncb⟩ := third a b ha hb
  have ab : a ≠ b := fun e => nba (e ▸ self a ha)
  have ac : a ≠ c := fun e => nca (e ▸ self a ha)
  have bc : b ≠ c := fun e => ncb (e ▸ self b hb)
  have hq := triple_safe G bad hd ha hb hc ab ac bc (safe hb nba) (safe hc nca) (safe hc ncb)
  obtain ⟨v,hv,nv⟩ := find {a,b,c} (by simp [ab,ac,bc])
  obtain ⟨w,hw,nw⟩ := escapes_neighbor G v _ hq
  have we : w ∈ E := (show ({a,b,c} : Finset (Fin n)) ⊆ E from
    insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))) hw
  exact nw (clique v w hv we (fun e => nv (e.symm ▸ hw)))

theorem exceptional_eleven {U : Finset (Fin n)} (D : Data G U)
    (hd : (N G u).card = 11) : (exceptional G u).card ≤ 10 :=
  exceptional_core14 G D.fail D.cover hd

end E151Next.Frontier14
#print axioms E151Next.Frontier14.exceptional_eleven
