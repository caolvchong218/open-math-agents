import High13MinCore
import High13EightRules

namespace E151Next

open SimpleGraph Finset E151Bounded E151Bounded.Link11 OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (E : SimpleGraph (Fin n))

namespace EightLink

variable {S : Finset (Fin n)} {x y z : Fin n}

/-- The induced link is triangle-free and has no bipartition.
The distance-two bound also rules out three shared neighbours. -/
structure Local (S : Finset (Fin n)) : Prop where
  size : S.card = 8
  low : ∀ x ∈ S, 2 ≤ (S.filter (E.Adj x)).card
  tri : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, E.Adj x y → E.Adj x z → ¬ E.Adj y z
  notSplit : ∀ A B : Finset (Fin n), A ∪ B = S → Disjoint A B →
    (∀ x ∈ A, ∀ y ∈ A, ¬ E.Adj x y) → (∀ x ∈ B, ∀ y ∈ B, ¬ E.Adj x y) → False
  few : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ((S.filter (E.Adj x)).filter (E.Adj y)).card ≤ 2

theorem local_of_block {u : Fin n} (no : ¬ HasHit E) (min : ∀ D, D < E → HasHit D)
    (k4 : E.CliqueFree 4) (size : (N E u).card = 8)
    (few : ∀ x ∈ N E u, ∀ y ∈ N E u, x ≠ y →
      (((N E u).filter (E.Adj x)).filter (E.Adj y)).card ≤ 2) : Local E (N E u) := by
  have ne : (N E u).Nonempty := card_pos.mp (by omega)
  obtain ⟨R,sub,tf,blk⟩ := MinCore.blocked E no min ne
  obtain ⟨K,ks,_,sz,mix⟩ := mixed_core E R sub tf _ blk
  have e : K = N E u := eq_of_subset_of_card_le ks (size.le.trans sz)
  subst K
  refine ⟨size,fun x hx => mixed_degree E R sub (mix x hx),?_,?_,few⟩
  · intro x hx y hy z hz xy xz yz
    have ux := (memN E).mp hx
    have uy := (memN E).mp hy
    have uz := (memN E).mp hz
    have tri : E.IsNClique 3 {x,y,z} := is3Clique_iff.mpr ⟨x,y,z,xy,xz,yz,rfl⟩
    apply k4 {u,x,y,z}
    refine ⟨?_,?_⟩
    · rw [coe_insert]
      apply tri.isClique.insert
      intro w hw _
      simp only [mem_coe,mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl|rfl
      · exact ux
      · exact uy
      · exact uz
    · simp [ux.ne,uy.ne,uz.ne,xy.ne,xz.ne,yz.ne]
  · intro A B union _ left right
    apply blk
    have sa : A ⊆ N E u := union ▸ subset_union_left
    refine ⟨A,sa,fun _ hx _ hy _ red => left _ hx _ hy (sub red),?_⟩
    intro q hq hm
    left
    by_contra! none
    have qb : q ⊆ B := by
      intro w hw
      have e := hm.1.1 hw
      rw [← union] at e
      exact (mem_union.mp e).resolve_left (none w hw)
    obtain ⟨a,ha⟩ := hq
    obtain ⟨w,hw,aw,_⟩ := mix a (hm.1.1 ha)
    have cl : E.IsClique ((insert w q : Finset (Fin n)) : Set (Fin n)) := by
      rw [coe_insert]
      apply hm.1.2.insert
      intro b hb _
      by_cases h : a = b
      · exact h ▸ (sub aw).symm
      exact (right a (qb ha) b (qb hb) (hm.1.2 ha hb h)).elim
    have wq : w ∈ q := hm.2 ⟨insert_subset hw hm.1.1,cl⟩ (subset_insert _ _) (mem_insert_self _ _)
    exact right a (qb ha) w (qb wq) (sub aw)

lemma neighbour_indep (D : Local E S) (hx : x ∈ S) :
    ∀ a ∈ S.filter (E.Adj x), ∀ b ∈ S.filter (E.Adj x), ¬ E.Adj a b := by
  intro a ha b hb
  obtain ⟨ha,xa⟩ := mem_filter.mp ha
  obtain ⟨hb,xb⟩ := mem_filter.mp hb
  exact D.tri x hx a ha b hb xa xb

lemma edge_bound (D : Local E S) (hx : x ∈ S) (hy : y ∈ S) (xy : E.Adj x y) :
    (S.filter (E.Adj x)).card + (S.filter (E.Adj y)).card ≤ 7 := by
  let A := S.filter (E.Adj x)
  let B := S.filter (E.Adj y)
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro w hw hb
    obtain ⟨hw,xw⟩ := mem_filter.mp hw
    exact D.tri x hx y hy w hw xy xw (mem_filter.mp hb).2
  have inc : A ∪ B ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  by_contra! h
  have size : S.card ≤ (A ∪ B).card := by
    rw [card_union_of_disjoint dis,D.size]
    exact h
  exact D.notSplit A B (eq_of_subset_of_card_le inc size) dis
    (neighbour_indep E D hx) (neighbour_indep E D hy)

lemma cap (D : Local E S) (hx : x ∈ S) : (S.filter (E.Adj x)).card ≤ 5 := by
  have := D.low x hx
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (S.filter (E.Adj x)).card by omega)
  obtain ⟨hy,xy⟩ := mem_filter.mp hy
  have h := edge_bound E D hx hy xy
  have := D.low y hy
  omega

lemma apart (D : Local E S) (hx : x ∈ S) (hy : y ∈ S)
    (dx : 4 ≤ (S.filter (E.Adj x)).card) (dy : 4 ≤ (S.filter (E.Adj y)).card) :
    ¬ E.Adj x y := by
  intro xy
  have := edge_bound E D hx hy xy
  omega

private lemma degree_sum_side (D : Local E S) (hx : x ∈ S) (hy : y ∈ S)
    (non : ¬ E.Adj x y) (dx : (S.filter (E.Adj x)).card = 4)
    (sd : (S.filter (E.Adj x) \ S.filter (E.Adj y)).card = 2) :
    (∑ w ∈ S.filter (E.Adj x) \ S.filter (E.Adj y), (S.filter (E.Adj w)).card) ≤ 5 := by
  let A := S.filter (E.Adj x)
  let B := S.filter (E.Adj y)
  let T := (S \ A).erase y
  have yT : y ∈ S \ A := mem_sdiff.mpr ⟨hy,fun h => non (mem_filter.mp h).2⟩
  have tc : T.card = 3 := by
    unfold T A
    rw [card_erase_of_mem yT,card_sdiff_of_subset (filter_subset _ _),D.size,dx]
  have inc (w : Fin n) (hw : w ∈ A \ B) : S.filter (E.Adj w) ⊆ T := by
    obtain ⟨wa,wb⟩ := mem_sdiff.mp hw
    intro v hv
    obtain ⟨vs,wv⟩ := mem_filter.mp hv
    refine mem_erase.mpr ⟨?_,mem_sdiff.mpr ⟨vs,fun va => neighbour_indep E D hx w wa v va wv⟩⟩
    rintro rfl
    exact wb (mem_filter.mpr ⟨(mem_filter.mp wa).1,wv.symm⟩)
  have cap3 (w : Fin n) (hw : w ∈ A \ B) : (S.filter (E.Adj w)).card ≤ 3 :=
    (card_le_card (inc w hw)).trans tc.le
  change (A \ B).card = 2 at sd
  obtain ⟨a,b,ha,hb,ab⟩ := one_lt_card_iff.mp (show 1 < (A \ B).card by omega)
  have strict : ∃ w ∈ A \ B, (S.filter (E.Adj w)).card < 3 := by
    by_contra! tight
    have same (w : Fin n) (hw : w ∈ A \ B) : S.filter (E.Adj w) = T :=
      eq_of_subset_of_card_le (inc w hw) (tc.le.trans (tight w hw))
    have hcommon : (S.filter (E.Adj a)).filter (E.Adj b) = T := by
      rw [same a ha]
      apply filter_true_of_mem
      intro w hw
      rw [← same b hb] at hw
      exact (mem_filter.mp hw).2
    have hf := D.few a (mem_filter.mp (mem_sdiff.mp ha).1).1 b
      (mem_filter.mp (mem_sdiff.mp hb).1).1 ab
    rw [hcommon,tc] at hf
    omega
  have lt := sum_lt_sum (s := A \ B) cap3 strict
  rw [sum_const,smul_eq_mul,sd] at lt
  exact Nat.le_of_lt_succ lt

/-- Two nonadjacent heavy vertices have degree exactly four and
exactly two common neighbours. The other two neighbours on either
side cannot both attain degree three: they would have the same three
neighbours, violating the local common-neighbour bound. -/
theorem pair (D : Local E S) (hx : x ∈ S) (hy : y ∈ S) (xy : x ≠ y)
    (dx : 4 ≤ (S.filter (E.Adj x)).card) (dy : 4 ≤ (S.filter (E.Adj y)).card) :
    (S.filter (E.Adj x)).card = 4 ∧ (S.filter (E.Adj y)).card = 4 ∧
      (∑ w ∈ S, (S.filter (E.Adj w)).card) < 24 := by
  let A := S.filter (E.Adj x)
  let B := S.filter (E.Adj y)
  let f (w : Fin n) := (S.filter (E.Adj w)).card
  have non := apart E D hx hy dx dy
  have subA : A ⊆ S := filter_subset _ _
  have subB : B ⊆ S := filter_subset _ _
  have sub : A ∪ B ⊆ S := union_subset subA subB
  have xr : x ∈ S \ (A ∪ B) := by
    refine mem_sdiff.mpr ⟨hx,?_⟩
    intro h
    rcases mem_union.mp h with a|b
    · exact (mem_filter.mp a).2.ne rfl
    · exact non (mem_filter.mp b).2.symm
  have yr : y ∈ S \ (A ∪ B) := by
    refine mem_sdiff.mpr ⟨hy,?_⟩
    intro h
    rcases mem_union.mp h with a|b
    · exact non (mem_filter.mp a).2
    · exact (mem_filter.mp b).2.ne rfl
  have rem : 2 ≤ (S \ (A ∪ B)).card := one_lt_card_iff.mpr ⟨x,y,xr,yr,xy⟩
  have inter : (A ∩ B).card ≤ 2 := by
    refine le_trans (card_le_card ?_) (D.few x hx y hy xy)
    intro a ha
    exact mem_filter.mpr ⟨(mem_inter.mp ha).1,(mem_filter.mp (mem_inter.mp ha).2).2⟩
  have split := card_union_add_card_inter A B
  have rest := card_sdiff_of_subset sub
  have size := D.size
  change 4 ≤ A.card at dx
  change 4 ≤ B.card at dy
  have ac : A.card = 4 := by omega
  have bc : B.card = 4 := by omega
  have ic : (A ∩ B).card = 2 := by omega
  have rc : (S \ (A ∪ B)).card = 2 := by omega
  have sides : (A \ B).card = 2 ∧ (B \ A).card = 2 := by
    have h := card_sdiff_add_card_inter A B
    have g := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at g
    omega
  have a5 : (∑ w ∈ A \ B, f w) ≤ 5 := degree_sum_side E D hx hy non ac sides.1
  have b5 : (∑ w ∈ B \ A, f w) ≤ 5 :=
    degree_sum_side E D hy hx (fun e => non e.symm) bc sides.2
  have i4 : (∑ w ∈ A ∩ B, f w) ≤ 4 := by
    trans ∑ _w ∈ A ∩ B, (2 : ℕ)
    · apply sum_le_sum
      intro w hw
      obtain ⟨wa,wb⟩ := mem_inter.mp hw
      refine le_trans (card_le_card ?_) rc.le
      intro v hv
      obtain ⟨vs,wv⟩ := mem_filter.mp hv
      refine mem_sdiff.mpr ⟨vs,?_⟩
      intro h
      rcases mem_union.mp h with va|vb
      · exact neighbour_indep E D hx w wa v va wv
      · exact neighbour_indep E D hy w wb v vb wv
    · simp [ic]
  have r8 : (∑ w ∈ S \ (A ∪ B), f w) = 8 := by
    have eq : ({x,y} : Finset (Fin n)) = S \ (A ∪ B) :=
      eq_of_subset_of_card_le (insert_subset xr (singleton_subset_iff.mpr yr)) (by simp [xy,rc])
    rw [← eq,sum_pair xy]
    change A.card + B.card = 8
    omega
  have s1 : (∑ w ∈ S \ (A ∪ B), f w) + ∑ w ∈ A ∪ B, f w = ∑ w ∈ S, f w := sum_sdiff sub
  have s2 : (∑ w ∈ B \ A, f w) + ∑ w ∈ A, f w = ∑ w ∈ A ∪ B, f w := by
    have h := sum_sdiff (f := f) (show A ⊆ A ∪ B from subset_union_left)
    have eq : (A ∪ B) \ A = B \ A := by ext; simp; tauto
    rwa [eq] at h
  have s3 : (∑ w ∈ A \ B, f w) + ∑ w ∈ A ∩ B, f w = ∑ w ∈ A, f w := by
    have h := sum_sdiff (f := f) (show A ∩ B ⊆ A from inter_subset_left)
    have eq : A \ (A ∩ B) = A \ B := by ext; simp
    rwa [eq] at h
  refine ⟨ac,bc,?_⟩
  change (∑ w ∈ S, f w) < 24
  omega

end EightLink

theorem eight_rules {U : Finset (Fin n)} (no : ¬ HasHit E)
    (min : ∀ D, D < E → HasHit D) (k4 : E.CliqueFree 4)
    (size : ∀ u ∈ U, (N E u).card = 8)
    (few : ∀ u ∈ U, ∀ x ∈ N E u, ∀ y ∈ N E u, x ≠ y →
      (((N E u).filter (E.Adj x)).filter (E.Adj y)).card ≤ 2) : EightRules E U := by
  have loc (u : Fin n) (hu : u ∈ U) :=
    EightLink.local_of_block E no min k4 (size u hu) (few u hu)
  exact ⟨fun u hu _ hx => EightLink.cap E (loc u hu) hx,
    fun u hu _ hx _ hy => EightLink.apart E (loc u hu) hx hy,
    fun u hu _ hx _ hy => EightLink.pair E (loc u hu) hx hy⟩

end E151Next

#print axioms E151Next.eight_rules
