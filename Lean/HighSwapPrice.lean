import HighSwapPivots

namespace E151Next.HighSwap

open SimpleGraph Finset E151Bounded OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n d : ℕ} (G : SimpleGraph (Fin n))

private lemma inside {u y : Fin n} {q : Finset (Fin n)} (hq : G.IsBigMaximalClique q)
    (hsub : q ⊆ insert y (N G u)) :
    y ∈ q ∧ ∀ a ∈ q, a ≠ y → a ∈ W G u y := by
  have yq : y ∈ q := by
    obtain ⟨a,ha,na⟩ := escapes_neighbor G u q hq
    rcases mem_insert.mp (hsub ha) with rfl|an
    · exact ha
    exact (na ((memN G).mp an)).elim
  exact ⟨yq,fun a ha ay => mem_filter.mpr
    ⟨(mem_insert.mp (hsub ha)).resolve_left ay,hq.1.1 yq ha (Ne.symm ay)⟩⟩

/-- A clique on adding y consists of a bare edge or contains an edge
of the witness graph. -/
private lemma alternatives {u y : Fin n} {q : Finset (Fin n)}
    (hq : G.IsBigMaximalClique q) (hsub : q ⊆ insert y (N G u)) :
    (∃ a ∈ q, a ∈ W G u y ∧ Bare G y a) ∨
    (∃ a ∈ q, ∃ b ∈ q, a ∈ W G u y ∧ b ∈ W G u y ∧ G.Adj a b) := by
  obtain ⟨yq,here⟩ := inside G hq hsub
  have ne : (q.erase y).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem yq]
    have := hq.2
    omega
  obtain ⟨a,ha⟩ := ne
  obtain ⟨ay,aq⟩ := mem_erase.mp ha
  have aw := here a aq ay
  by_cases bare : Bare G y a
  · exact .inl ⟨a,aq,aw,bare⟩
  right
  by_contra miss
  apply bare
  refine ⟨(mem_filter.mp aw).2,?_⟩
  intro t yt at'
  obtain ⟨b,bq,nt⟩ := escapes_neighbor G t q hq
  have by' : b ≠ y := by rintro rfl; exact nt yt.symm
  have ab : a ≠ b := by rintro rfl; exact nt at'.symm
  exact miss ⟨a,aq,b,bq,aw,here b bq by',hq.1.1 aq bq ab⟩

private lemma dominant {u y x : Fin n} (xw : x ∈ W G u y)
    (full : ∀ a, ¬ Gap G u y x a) : Firm G u y x := by
  obtain ⟨_,yx⟩ := mem_filter.mp xw
  refine ⟨⟨yx,?_⟩,.inr full⟩
  intro q hq sub
  by_contra xq
  obtain ⟨a,aq,nxa⟩ := escapes_neighbor G x q hq
  have ay : a ≠ y := by rintro rfl; exact nxa yx.symm
  exact full a ⟨(inside G hq sub).2 a aq ay,fun e => xq (e ▸ aq),nxa⟩

private lemma firm_price {u y x : Fin n} (xn : x ∈ N G u) (hf : Firm G u y x) :
    2 ≤ ∑ a ∈ N G u, price G u y a := by
  have h : price G u y x ≤ ∑ a ∈ N G u, price G u y a :=
    single_le_sum (f := price G u y) (fun _ _ => Nat.zero_le _) xn
  simpa [price,hf] using h

private lemma pair_price {u y a b : Fin n} (an : a ∈ N G u) (bn : b ∈ N G u)
    (ab : a ≠ b) :
    price G u y a + price G u y b ≤ ∑ x ∈ N G u, price G u y x := by
  have sub : ({a,b} : Finset (Fin n)) ⊆ N G u :=
    insert_subset an (singleton_subset_iff.mpr bn)
  have h := sum_le_sum_of_subset (f := price G u y) sub
  simpa [ab] using h

private lemma no_bare_edge {u y : Fin n} (no : ((N G u).filter (Bare G y)).card = 0)
    {q : Finset (Fin n)} (hq : G.IsBigMaximalClique q) (sub : q ⊆ insert y (N G u)) :
    ∃ a ∈ q, ∃ b ∈ q, a ∈ W G u y ∧ b ∈ W G u y ∧ G.Adj a b := by
  rcases alternatives G hq sub with ⟨a,_,aw,ba⟩|pair
  · have pos : 0 < ((N G u).filter (Bare G y)).card :=
      card_pos.mpr ⟨a,mem_filter.mpr ⟨(mem_filter.mp aw).1,ba⟩⟩
    omega
  exact pair

private lemma one_bare_firm {u y : Fin n} (cy : c G u y ≤ 2)
    (one : ((N G u).filter (Bare G y)).card = 1) :
    2 ≤ ∑ a ∈ N G u, price G u y a := by
  obtain ⟨x,eq⟩ := card_eq_one.mp one
  have xb : x ∈ (N G u).filter (Bare G y) := eq.symm ▸ mem_singleton_self x
  obtain ⟨xn,xy⟩ := mem_filter.mp xb
  apply firm_price G xn
  refine ⟨⟨xy.1,?_⟩,.inl xy⟩
  intro q hq sub
  rcases alternatives G hq sub with ⟨a,aq,aw,ba⟩|⟨a,aq,b,bq,aw,bw,ab⟩
  · have : a ∈ (N G u).filter (Bare G y) := mem_filter.mpr ⟨(mem_filter.mp aw).1,ba⟩
    rw [eq,mem_singleton] at this
    exact this ▸ aq
  have pw : ({a,b} : Finset (Fin n)) = W G u y :=
    eq_of_subset_of_card_le (insert_subset aw (singleton_subset_iff.mpr bw))
      (by simpa [ab.ne] using (show (W G u y).card ≤ 2 from cy))
  have xw : x ∈ W G u y := mem_filter.mpr ⟨xn,xy.1⟩
  rw [← pw,mem_insert,mem_singleton] at xw
  rcases xw with rfl|rfl
  · exact aq
  exact bq

/-- With three witnesses forming one edge and an isolated vertex,
each endpoint of the edge is a loose pivot. -/
private lemma sparse_loose {u y a b w : Fin n}
    (no : ((N G u).filter (Bare G y)).card = 0)
    (aw : a ∈ W G u y) (ab : G.Adj a b) (na : ¬ G.Adj a w) (nb : ¬ G.Adj b w)
    (all : ∀ x ∈ W G u y, x = a ∨ x = b ∨ x = w) : Loose G u y a := by
  have isolated (x : Fin n) (hx : x ∈ W G u y) : ¬ G.Adj w x := by
    rcases all x hx with rfl|rfl|rfl
    · exact fun h => na h.symm
    · exact fun h => nb h.symm
    exact G.irrefl
  have gap (x : Fin n) (hx : Gap G u y a x) : x = w := by
    rcases (all x hx.1).resolve_left hx.2.1 with rfl|hw
    · exact (hx.2.2 ab).elim
    exact hw
  refine ⟨⟨(mem_filter.mp aw).2,?_⟩,fun x z gx gz => (gap x gx).trans (gap z gz).symm,?_⟩
  · intro q hq sub
    obtain ⟨s,sq,t,tq,sw,tw,st⟩ := no_bare_edge G no hq sub
    have sn : s ≠ w := by rintro rfl; exact isolated t tw st
    have tn : t ≠ w := by rintro rfl; exact isolated s sw st.symm
    rcases all s sw with rfl|hs|hs
    · exact sq
    · rcases all t tw with rfl|ht|ht
      · exact tq
      · exact (st.ne (hs.trans ht.symm)).elim
      exact (tn ht).elim
    exact (sn hs).elim
  · intro x hx z hz
    rw [gap x hx]
    exact isolated z hz

private lemma no_bare_pair (bad : ¬ G.cliqueTransversalNumber ≤ n - (d + 1))
    {u y : Fin n} (hd : (N G u).card = d) (hy : y ∈ outer G u)
    (no : ((N G u).filter (Bare G y)).card = 0) :
    ∃ a ∈ W G u y, ∃ b ∈ W G u y, G.Adj a b := by
  have yn : y ∉ N G u := fun h => (mem_filter.mp hy).2.2 ((memN G).mp h)
  obtain ⟨q,hq,sub⟩ := large_set G bad (insert y (N G u)) (by simp [yn,hd])
  obtain ⟨a,_,b,_,aw,bw,ab⟩ := no_bare_edge G no hq sub
  exact ⟨a,aw,b,bw,ab⟩

private lemma price_two {u y a b : Fin n}
    (aw : a ∈ W G u y) (bw : b ∈ W G u y) (ab : G.Adj a b)
    (cy : c G u y ≤ 2) :
    4 ≤ ∑ x ∈ N G u, price G u y x := by
  have pw : ({a,b} : Finset (Fin n)) = W G u y :=
    eq_of_subset_of_card_le (insert_subset aw (singleton_subset_iff.mpr bw))
      (by simpa [ab.ne] using (show (W G u y).card ≤ 2 from cy))
  have fa : Firm G u y a := by
    apply dominant G aw
    rintro x ⟨hw,xa,h⟩
    rw [← pw,mem_insert,mem_singleton] at hw
    exact h ((hw.resolve_left xa).symm ▸ ab)
  have fb : Firm G u y b := by
    apply dominant G bw
    rintro x ⟨hw,xb,h⟩
    rw [← pw,mem_insert,mem_singleton] at hw
    exact h ((hw.resolve_right xb).symm ▸ ab.symm)
  have h := pair_price G (y := y) (mem_filter.mp aw).1 (mem_filter.mp bw).1 ab.ne
  simpa [price,fa,fb] using h

private lemma price_three {u y a b : Fin n}
    (no : ((N G u).filter (Bare G y)).card = 0)
    (aw : a ∈ W G u y) (bw : b ∈ W G u y) (ab : G.Adj a b)
    (cy : c G u y ≤ 3) :
    2 ≤ ∑ x ∈ N G u, price G u y x := by
  by_cases ha : ∀ w, ¬ Gap G u y a w
  · exact firm_price G (mem_filter.mp aw).1 (dominant G aw ha)
  by_cases hb : ∀ w, ¬ Gap G u y b w
  · exact firm_price G (mem_filter.mp bw).1 (dominant G bw hb)
  push Not at ha hb
  obtain ⟨w,ww,wa,na⟩ := ha
  have wb : w ≠ b := by rintro rfl; exact na ab
  have pw : ({a,b,w} : Finset (Fin n)) = W G u y :=
    eq_of_subset_of_card_le (insert_subset aw (insert_subset bw (singleton_subset_iff.mpr ww)))
      (by simpa [ab.ne,Ne.symm wa,Ne.symm wb] using (show (W G u y).card ≤ 3 from cy))
  have all (x : Fin n) (hx : x ∈ W G u y) : x = a ∨ x = b ∨ x = w := by
    simpa only [← pw,mem_insert,mem_singleton] using hx
  obtain ⟨t,tw,tb,nb⟩ := hb
  have eq := ((all t tw).resolve_left (by rintro rfl; exact nb ab.symm)).resolve_left tb
  subst t
  have la := sparse_loose G no aw ab na nb all
  have lb := sparse_loose G no bw ab.symm nb na (fun x hx => by
    rcases all x hx with h|h|h
    · exact .inr (.inl h)
    · exact .inl h
    exact .inr (.inr h))
  have one {x : Fin n} (lx : Loose G u y x) : 1 ≤ price G u y x := by
    unfold price
    rw [if_pos lx]
    split <;> decide
  exact (Nat.add_le_add (one la) (one lb)).trans
    (pair_price G (mem_filter.mp aw).1 (mem_filter.mp bw).1 ab.ne)

/-- Every outside vertex costs four units after walks, bare final edges,
and the price of its pivots are combined. A single path gets one discount.
The displayed inequality is scaled by two to allow half-price pivots. -/
theorem price_row (bad : ¬ G.cliqueTransversalNumber ≤ n - (d + 1))
    {u y : Fin n} (hd : (N G u).card = d) (hy : y ∈ outer G u) :
    8 ≤ 2 * c G u y + 2 * ((N G u).filter (Bare G y)).card +
      (∑ x ∈ N G u, price G u y x) + (if y ∈ singles G u then 2 else 0) := by
  have pos : 1 ≤ c G u y := by
    have yn : y ∉ N G u := fun h => (mem_filter.mp hy).2.2 ((memN G).mp h)
    obtain ⟨q,hq,sub⟩ := large_set G bad (insert y (N G u)) (by simp [yn,hd])
    rcases alternatives G hq sub with ⟨a,_,aw,_⟩|⟨a,_,_,_,aw,_⟩ <;>
      exact card_pos.mpr ⟨a,aw⟩
  have disc : c G u y = 1 → y ∈ singles G u := by
    intro eq
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2.1,(mem_filter.mp hy).2.2,eq⟩
  by_cases no : ((N G u).filter (Bare G y)).card = 0
  · obtain ⟨a,aw,b,bw,ab⟩ := no_bare_pair G bad hd hy no
    have two : 2 ≤ c G u y := by
      by_contra! small
      have hc : (W G u y).card ≤ 1 := (show c G u y ≤ 1 by omega)
      exact ab.ne (card_le_one.mp hc a aw b bw)
    by_cases low : c G u y ≤ 2
    · have := price_two G aw bw ab low
      omega
    by_cases mid : c G u y ≤ 3
    · have := price_three G no aw bw ab mid
      omega
    omega
  by_cases low : c G u y ≤ 2
  · by_cases one : ((N G u).filter (Bare G y)).card = 1
    · have := one_bare_firm G low one
      by_cases h : c G u y = 1
      · rw [if_pos (disc h)]
        omega
      omega
    by_cases h : c G u y = 1
    · rw [if_pos (disc h)]
      omega
    omega
  omega

end E151Next.HighSwap
#print axioms E151Next.HighSwap.price_row
