import High14UpperSixBase

namespace E151Next.Frontier14.Six
open SimpleGraph Finset E151Bounded E151Next.HighSwap OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {u : Fin n} {U : Finset (Fin n)}

lemma group_two (D : Data G U) (hd : (N G u).card = 11)
    (big : 7 ≤ (exceptional G u).card) {x : Fin n} (hx : x ∈ exceptional G u) :
    (group G u x).card ≤ 2 := by
  by_contra! many
  obtain ⟨a,b,ha,hb,ab⟩ := one_lt_card_iff.mp (show 1 < (group G u x).card by omega)
  obtain ⟨c,hc,ca,cb⟩ : ∃ c ∈ group G u x, c ≠ a ∧ c ≠ b := by
    by_contra! none
    have sub : group G u x ⊆ {a,b} := by
      intro z hz
      simp only [mem_insert,mem_singleton]
      exact or_iff_not_imp_left.mpr (none z hz)
    exact many.not_ge ((card_le_card sub).trans (by simp [ab]))
  obtain ⟨w,hw,miss⟩ : ∃ w ∈ exceptional G u, w ∉ group G u x := by
    by_contra! none
    have sub : exceptional G u ⊆ group G u x := none
    have h := (card_le_card sub).trans (group_le G D.cover hd hx)
    omega
  obtain ⟨ae,xa⟩ := mem_filter.mp ha
  obtain ⟨be,xb⟩ := mem_filter.mp hb
  obtain ⟨ce,xc⟩ := mem_filter.mp hc
  have sab := trans G hx (share_symm G xa) xb
  have sac := trans G hx (share_symm G xa) xc
  have sbc := trans G hx (share_symm G xb) xc
  have na : w ∉ group G u a := by rwa [← mates G hx ae xa]
  have nb : w ∉ group G u b := by rwa [← mates G hx be xb]
  have nc : w ∉ group G u c := by rwa [← mates G hx ce xc]
  have eab := clique G D hd big ae be ab sab
  have eac := clique G D hd big ae ce ca.symm sac
  have ebc := clique G D hd big be ce cb.symm sbc
  have now := (third G D hd be ce hw cb.symm eab.symm eac.symm (share_symm G sab) nb nc).1
  have bw := (third G D hd ae be hw ab eac ebc sac na nb).2.resolve_left now
  have cw := (third G D hd ae ce hw ca.symm eab ebc.symm sab na nc).2.resolve_left now
  exact bw.2 c ebc cw.1.symm

/-- If a vertex has two bare neighbours in the exceptional set, the
three vertices formed by the neighbours and any mate are independent. -/
lemma small_fibre (D : Data G U) (hd : (N G u).card = 11)
    (big : 7 ≤ (exceptional G u).card) {x : Fin n} (hx : x ∈ exceptional G u) :
    (group G u x).card + ((exceptional G u).filter (Bare G x)).card ≤ 3 := by
  have hi := group_two G D hd big hx
  have cap := bare_few G D.fail hd x
  by_contra! large
  obtain ⟨a,b,ha,hb,ab⟩ := one_lt_card_iff.mp
    (show 1 < ((exceptional G u).filter (Bare G x)).card by omega)
  obtain ⟨c,hc,ne⟩ : ∃ c ∈ group G u x, c ≠ x := by
    by_contra! none
    have sub : group G u x ⊆ {x} := fun y hy => mem_singleton.mpr (none y hy)
    have le := card_le_card sub
    rw [card_singleton] at le
    omega
  obtain ⟨ae,xa⟩ := mem_filter.mp ha
  obtain ⟨be,xb⟩ := mem_filter.mp hb
  obtain ⟨ce,xc⟩ := mem_filter.mp hc
  have edge := clique G D hd big hx ce ne.symm xc
  have ac : a ≠ c := by
    rintro rfl
    obtain ⟨y,_,xy,ay⟩ := xc
    exact xa.2 y xy ay
  have bc : b ≠ c := by
    rintro rfl
    obtain ⟨y,_,xy,by'⟩ := xc
    exact xb.2 y xy by'
  have q := triple_safe G D.fail hd ae be ce ab ac bc
    (fun e => (xa.2 b xb.1 e).elim) (fun e => (xa.2 c edge e).elim)
    (fun e => (xb.2 c edge e).elim)
  exact xa.2 b xb.1 (q.1.1 (by simp) (by simp) ab)

/-- At degree eleven, at most six single paths can end on triangle edges. -/
theorem exceptional_six (D : Data G U) (hd : (N G u).card = 11) :
    (exceptional G u).card ≤ 6 := by
  by_contra! big
  have large : 7 ≤ (exceptional G u).card := big
  let E := exceptional G u
  let B (a : Fin n) := group G u a ∪ E.filter (Bare G a)
  have small (a : Fin n) (ha : a ∈ E) : (B a).card ≤ 3 :=
    (card_union_le _ _).trans (small_fibre G D hd large ha)
  have self (a : Fin n) (ha : a ∈ E) : a ∈ B a := mem_union_left _ (self_group G ha)
  have safe {a c : Fin n} (hc : c ∈ E) (out : c ∉ B a) :
      G.Adj a c → ¬ share G u a c ∧ ¬ Bare G a c := by
    intro _
    exact ⟨unshared G hc (fun h => out (mem_union_left _ h)),
      fun p => out (mem_union_right _ (mem_filter.mpr ⟨hc,p⟩))⟩
  change 6 < E.card at big
  have find (A : Finset (Fin n)) (sz : A.card ≤ 6) : ∃ c ∈ E, c ∉ A := by
    by_contra! h
    exact big.not_ge ((card_le_card (show E ⊆ A from h)).trans sz)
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
    have hq := triple_safe G D.fail hd ha hb hc ab ac bc
      (fun h => (no h).elim) (safe hc nca) (safe hc ncb)
    exact no (hq.1.1 (by simp) (by simp) ab)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < E.card by omega)
  obtain ⟨b,hb,nba,_⟩ := third a a ha ha
  obtain ⟨c,hc,nca,ncb⟩ := third a b ha hb
  have ab : a ≠ b := fun e => nba (e ▸ self a ha)
  have ac : a ≠ c := fun e => nca (e ▸ self a ha)
  have bc : b ≠ c := fun e => ncb (e ▸ self b hb)
  have hq := triple_safe G D.fail hd ha hb hc ab ac bc (safe hb nba) (safe hc nca) (safe hc ncb)
  obtain ⟨v,hv,nv⟩ := find {a,b,c} (by simp [ab,ac,bc])
  obtain ⟨w,hw,nw⟩ := escapes_neighbor G v _ hq
  have we : w ∈ E := (show ({a,b,c} : Finset (Fin n)) ⊆ E from
    insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))) hw
  exact nw (clique v w hv we (fun e => nv (e.symm ▸ hw)))


end E151Next.Frontier14.Six
#print axioms E151Next.Frontier14.Six.exceptional_six
