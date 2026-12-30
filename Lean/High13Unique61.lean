import High13Four61

namespace E151Next.NearFlow

open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U S T : Finset (Fin n)} {z x y : Fin n}

def Clean61 (T : Finset (Fin n)) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, ¬ Bare G x y

lemma insert61 (no : Clean61 G T) (nx : ∀ a ∈ T, ¬ Bare G x a) :
    Clean61 G (insert x T) := by
  intro a ha b hb ab
  rcases mem_insert.mp ha with rfl|at' <;> rcases mem_insert.mp hb with rfl|bt
  · exact ab.1.ne rfl
  · exact nx b bt ab
  · exact nx a at' (bare_reverse G ab)
  exact no a at' b bt ab

/-- A bare-independent triple in a degree-ten column has at most
one possible extension to a bare-independent four-set. -/
theorem unique_ext61 (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 10)
    (ts : T ⊆ active G U z) (three : T.card = 3) (no : Clean61 G T)
    (ss : S ⊆ active G U z) (fresh : ∀ a ∈ S, a ∉ T)
    (clean : ∀ a ∈ S, ∀ b ∈ T, ¬ Bare G a b) :
    S.card ≤ 1 := by
  apply card_le_one.mpr
  intro x xs y ys
  by_contra ne
  have xt := fresh x xs
  have yt := fresh y ys
  have nx := insert61 G no (clean x xs)
  have ny := insert61 G no (clean y ys)
  have sx := insert_subset (ss xs) ts
  have sy := insert_subset (ss ys) ts
  have xy : Bare G x y := by
    by_contra nc
    have sb := insert_subset (ss xs) sy
    have all := insert61 G ny (x := x) (by
      intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact nc
      exact clean x xs a ha)
    have b := card_le_card (into_pool G sb)
    rw [pool_card] at b
    have cap := b.trans (singles_two_local G D.fail hz (sb.trans (active_sub G)) all
      (fun _ h => active_clean G (sb h)) hd)
    rw [card_insert_of_notMem (show x ∉ insert y T by simp [ne,xt]),
      card_insert_of_notMem yt,three] at cap
    omega
  obtain ⟨xm,h,ht,_,xh⟩ := active_in G (ss xs)
  have xn := (mem_sdiff.mp xm).2
  have yh : (N G z).filter (G.Adj y) ≠ {h} := by
    intro e
    have hx : h ∈ (N G z).filter (G.Adj x) := by rw [xh]; simp
    have hy : h ∈ (N G z).filter (G.Adj y) := by rw [e]; simp
    exact xy.2 h (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have eqx : slot G (insert x T) z h = insert x (slot G T z h) := by
    ext a
    by_cases ax : a = x
    · subst a
      simp [slot,xn,xh]
    simp [slot,ax]
  have eqy : slot G (insert y T) z h = slot G T z h := by
    ext a
    by_cases ay : a = y
    · subst a
      simp [slot,yh]
    simp [slot,ay]
  have four (a : Fin n) (as' : a ∈ S) :
      4 ≤ (pool G U (insert a T) z).card := by
    apply le_trans _ (card_le_card (into_pool G (insert_subset (ss as') ts)))
    rw [card_insert_of_notMem (fresh a as'),three]
  have e := Four.saturated_pair G D.fail hz (sx.trans (active_sub G)) nx
    (fun _ h => active_clean G (sx h)) hd (four x xs) h ht (by rw [eqx]; exact insert_nonempty _ _)
  have notin : x ∉ slot G T z h := fun a => xt (mem_sdiff.mp (mem_filter.mp a).1).1
  rw [eqx,card_insert_of_notMem notin] at e
  have f := Four.saturated_pair G D.fail hz (sy.trans (active_sub G)) ny
    (fun _ h => active_clean G (sy h)) hd (four y ys) h ht
    (by rw [eqy]; exact card_pos.mp (by omega))
  rw [eqy] at f
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.unique_ext61
