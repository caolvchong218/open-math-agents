import High13SwapThreeBase

namespace E151Next.Outside.Labels

open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U V A B : Finset (Fin n)}
    {z h k : Fin n}

/-- Choose two out of three points. If they are adjacent, the
third one can extend any clique using them and one of a fixed
pair of outside points. -/
lemma choose_pair (B : Finset (Fin n)) (size : B.card = 3) (x y : Fin n) :
    ∃ b ∈ B, ∃ c ∈ B, b ≠ c ∧
      (G.Adj b c → ∃ r ∈ B, G.Adj r b ∧ G.Adj r c ∧
        (G.Adj x b → G.Adj x c → G.Adj x r) ∧
        (G.Adj y b → G.Adj y c → G.Adj y r)) := by
  by_cases pair : ∃ b ∈ B, ∃ c ∈ B, b ≠ c ∧ ¬ G.Adj b c
  · obtain ⟨b,hb,c,hc,bc,non⟩ := pair
    exact ⟨b,hb,c,hc,bc,fun edge => (non edge).elim⟩
  push Not at pair
  let bad (a : Fin n) := B.filter fun r => ¬ G.Adj a r ∧ ∀ w ∈ B, w ≠ r → G.Adj a w
  have small (a : Fin n) : (bad a).card ≤ 1 := by
    apply card_le_one.mpr
    intro b hb c hc
    obtain ⟨_,_,all⟩ := mem_filter.mp hb
    obtain ⟨cb,na,_⟩ := mem_filter.mp hc
    by_contra bc
    exact na (all c cb (Ne.symm bc))
  have free : (B \ (bad x ∪ bad y)).Nonempty := by
    apply sdiff_nonempty.mpr
    intro inc
    have := (card_le_card inc).trans (card_union_le _ _)
    have := small x
    have := small y
    omega
  obtain ⟨r,hr⟩ := free
  obtain ⟨rb,ok⟩ := mem_sdiff.mp hr
  have sz : (B.erase r).card = 2 := by rw [card_erase_of_mem rb,size]
  obtain ⟨b,c,hb,hc,bc⟩ := one_lt_card_iff.mp (show 1 < (B.erase r).card by omega)
  obtain ⟨br,bb⟩ := mem_erase.mp hb
  obtain ⟨cr,cb⟩ := mem_erase.mp hc
  have eq : ({b,c} : Finset (Fin n)) = B.erase r :=
    eq_of_subset_of_card_le (insert_subset hb (singleton_subset_iff.mpr hc)) (by simp [bc,sz])
  have good (a : Fin n) (safe : r ∉ bad a) (ab : G.Adj a b) (ac : G.Adj a c) :
      G.Adj a r := by
    by_contra ar
    apply safe
    refine mem_filter.mpr ⟨rb,ar,?_⟩
    intro w wb wr
    have h := mem_erase.mpr ⟨wr,wb⟩
    rw [← eq,mem_insert,mem_singleton] at h
    exact h.elim (fun e => e.symm ▸ ab) (fun e => e.symm ▸ ac)
  exact ⟨b,bb,c,cb,bc,fun _ =>
    ⟨r,rb,pair r rb b bb br.symm,pair r rb c cb cr.symm,
      good x (fun t => ok (mem_union_left _ t)),good y (fun t => ok (mem_union_right _ t))⟩⟩

/-- At deficit three, four single rows in one column force at
most two single rows in every other column. -/
theorem four_three (D : Three G U V z) (hh : h ∈ N G z ∩ U) (kk : k ∈ N G z ∩ U)
    (hk : h ≠ k) (large : (slot G V z h).card = 4) : (slot G V z k).card ≤ 2 := by
  by_contra! big
  obtain ⟨B,sb,small⟩ := exists_subset_card_eq (show 3 ≤ (slot G V z k).card by omega)
  obtain ⟨x,hx,y,hy,xy,nxy⟩ := large_not_clique G D hh kk hk (Subset.refl _) sb large small
  obtain ⟨b,hb,c,hc,bc,extend⟩ := choose_pair G B small x y
  let A := ({x,y} : Finset (Fin n))
  have sa : A ⊆ slot G V z h := insert_subset hx (singleton_subset_iff.mpr hy)
  have ind : ∀ v ∈ A, ∀ w ∈ A, ¬ G.Adj v w := by
    intro v hv w hw
    simp only [A,mem_insert,mem_singleton] at hv hw
    rcases hv with rfl|rfl <;> rcases hw with rfl|rfl
    · exact G.irrefl
    · exact nxy
    · exact fun h => nxy h.symm
    exact G.irrefl
  have safe := safe_independent G D hh sa ind
  have each (a : Fin n) (ha : a ∈ B) : Safe G (insert a (N G z ∪ A)) :=
    safe_single G D kk hk sa (sb ha) (Subset.refl _) safe
      (fun _ hv _ hw _ _ => ind _ hv _ hw)
  have dis := (slot_disjoint G V z h).mono (Subset.refl _) sa
  have fresh (a : Fin n) (ha : a ∈ B) : a ∉ N G z ∪ A := by
    intro m
    rcases mem_union.mp m with m|m
    · exact (mem_sdiff.mp (mem_filter.mp (sb ha)).1).2 m
    exact hk (slot_unique G (sa m) (sb ha))
  have cn := fresh c hc
  have bn : b ∉ insert c (N G z ∪ A) := by simp [bc,fresh b hb]
  have size : 13 ≤ (insert b (insert c (N G z ∪ A))).card := by
    rw [card_insert_of_notMem bn,card_insert_of_notMem cn,card_union_of_disjoint dis,D.hd]
    simp [A,xy]
  obtain ⟨q,hq,inc⟩ := large_set G (d := 12) D.bad _ size
  have bq : b ∈ q := by
    by_contra miss
    exact each c hc q hq fun _ a => (mem_insert.mp (inc a)).resolve_left (fun e => miss (e ▸ a))
  have cq : c ∈ q := by
    by_contra miss
    apply each b hb q hq
    intro a aq
    rcases mem_insert.mp (inc aq) with e|h
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem ((mem_insert.mp h).resolve_left (fun e => miss (e ▸ aq)))
  obtain ⟨r,hr,rb,rc,goodx,goody⟩ := extend (hq.1.1 bq cq bc)
  obtain ⟨a,aq,miss⟩ := escapes_neighbor G r q hq
  have ab : a ≠ b := by rintro rfl; exact miss rb
  have ac : a ≠ c := by rintro rfl; exact miss rc
  have ax := hq.1.1 aq bq ab
  have ay := hq.1.1 aq cq ac
  rcases mem_union.mp ((mem_insert.mp ((mem_insert.mp (inc aq)).resolve_left ab)).resolve_left ac)
    with an|aA
  · have e := slot_own G (sb hb) an ax.symm
    exact miss (e.symm ▸ slot_adj G (sb hr))
  simp only [A,mem_insert,mem_singleton] at aA
  rcases aA with rfl|rfl
  · exact miss (goodx ax ay).symm
  exact miss (goody ax ay).symm

theorem singles_three_local (bad : ¬ G.cliqueTransversalNumber ≤ n - 13) (zo : z ∉ U)
    (sub : V ⊆ U) (no : ∀ u ∈ V, ∀ v ∈ V, ¬ Bare G u v)
    (label : ∀ u ∈ V, ∀ v ∈ N G z ∩ U, ¬ Bare G u v)
    (hd : (N G z).card = 9) (ht : 2 ≤ (N G z ∩ U).card) :
    (∑ h ∈ N G z ∩ U, ((V \ N G z).filter (fun u => (N G z).filter (G.Adj u) = {h})).card) ≤
      3 * (N G z ∩ U).card := by
  let T := N G z ∩ U
  change (∑ h ∈ T, (slot G V z h).card) ≤ 3 * T.card
  by_cases ex : ∃ h ∈ T, (slot G V z h).card = 4
  · obtain ⟨h,hh,large⟩ := ex
    have D : Three G U V z := ⟨bad,zo,sub,no,label,hd⟩
    have point (k : Fin n) (hk : k ∈ T.erase h) : (slot G V z k).card ≤ 2 :=
      four_three G D hh (mem_of_mem_erase hk) (mem_erase.mp hk).1.symm large
    have le := sum_le_sum (s := T.erase h) point
    rw [sum_const,smul_eq_mul,card_erase_of_mem hh] at le
    rw [← add_sum_erase T _ hh,large]
    change 2 ≤ T.card at ht
    omega
  push Not at ex
  have point (j : Fin n) (hj : j ∈ T) : (slot G V z j).card ≤ 3 := by
    have a := slot_cap G (V := V) bad (mem_inter.mp hj).1
    have := ex j hj
    omega
  have le := sum_le_sum (s := T) point
  rwa [sum_const,smul_eq_mul,Nat.mul_comm T.card] at le

end E151Next.Outside.Labels
#print axioms E151Next.Outside.Labels.singles_three_local
