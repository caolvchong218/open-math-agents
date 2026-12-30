import High13SevenColumns
import High13OutsideJoint

namespace E151Next.Outside.SevenColumns

open SimpleGraph Finset E151Bounded HighSwap Labels Counting Joint OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U V : Finset (Fin n)} {z : Fin n}

/-- Remove rows with at least three witnesses, and rows incident
with an internal bare edge to a label. The excess and reserve pay
for the entire deleted set. -/
theorem trim (U : Finset (Fin n)) (z : Fin n) :
    ∃ L : Finset (Fin n), L.card ≤ over G U z + reserve G U z ∧
      (∀ x ∈ U \ N G z, x ∉ L → c G z x ≤ 2) ∧
      (∀ x ∈ U, x ∉ L → ∀ v ∈ N G z ∩ U, ¬ Bare G x v) ∧
      (∀ x ∈ U, c G z x ≤ 2 → (∀ v ∈ N G z ∩ U, ¬ Bare G x v) → x ∉ L) := by
  let A := (U \ N G z).filter (fun x => 2 < c G z x)
  let B := (N G z ∩ U).biUnion (fun v => (N G v ∩ U).filter (Bare G v))
  have bd : A.card ≤ over G U z := by
    have le : (∑ _x ∈ A, (1 : ℕ)) ≤ ∑ x ∈ A, (c G x z - 2) := by
      apply sum_le_sum
      intro x hx
      have lt := (mem_filter.mp hx).2
      rw [cc G x z]
      omega
    rw [sum_const,smul_eq_mul,mul_one] at le
    exact le.trans (sum_le_sum_of_subset (filter_subset _ _))
  have be : B.card ≤ reserve G U z := card_biUnion_le
  refine ⟨A ∪ B,(card_union_le _ _).trans (Nat.add_le_add bd be),?_,?_,?_⟩
  · intro x hx nx
    by_contra! big
    exact nx (mem_union_left _ (mem_filter.mpr ⟨hx,big⟩))
  · intro x hx nx v hv br
    exact nx (mem_union_right _ (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr
      ⟨mem_inter.mpr ⟨(memN G).mpr br.1.symm,hx⟩,bare_reverse G br⟩⟩))
  intro x _ cap clean hx
  rcases mem_union.mp hx with h|h
  · exact (not_lt_of_ge cap) (mem_filter.mp h).2
  obtain ⟨v,hv,vx⟩ := mem_biUnion.mp h
  exact clean v hv (bare_reverse G (mem_filter.mp vx).2)

/-- The strict column estimate survives one bad row. We work with
two chosen labels and at least seven neighbours per label. -/
theorem critical_two (bad : ¬ G.cliqueTransversalNumber ≤ n - 13)
    (zo : z ∉ U) (sub : V ⊆ U) (clean : ∀ x ∈ V, ∀ y ∈ U, ¬ Bare G x y)
    (regular : ∀ x ∈ U, 8 ≤ (N G x ∩ U).card)
    (hd : (N G z).card = 11) (ht : 2 ≤ (N G z ∩ U).card)
    (hs : singlesAt G U V z = 2) (zero : contacts G U z = 0) :
    2 ≤ over G U z + reserve G U z := by
  by_contra! small
  obtain ⟨L,sz,cap,low,keep⟩ := trim G U z
  have out (v : Fin n) (hv : v ∈ N G z ∩ U) : Bare G z v := clean_bare G hv zero
  obtain ⟨h,hh,sz'⟩ := (singles_one_local G bad zo sub
    (fun x hx y hy => clean x hx y (sub hy))
    (fun x hx y hy => clean x hx y (mem_inter.mp hy).2) hd).2 hs
  obtain ⟨a,b,ab,eq⟩ := Finset.card_eq_two.mp sz'
  have av : a ∈ slot G V z h := by unfold slot; rw [eq]; simp
  have bv : b ∈ slot G V z h := by unfold slot; rw [eq]; simp
  have rem : 0 < ((N G z ∩ U).erase h).card := by rw [card_erase_of_mem hh]; omega
  obtain ⟨k,hk⟩ := card_pos.mp rem
  obtain ⟨kh,kin⟩ := mem_erase.mp hk
  let W := insert h (insert k ((U \ N G z) \ L))
  have caseW {x : Fin n} (hx : x ∈ W) :
      x = h ∨ x = k ∨ (x ∈ U \ N G z ∧ x ∉ L) := by
    simpa only [W,mem_insert,mem_sdiff] using hx
  have wu : W ⊆ U := insert_subset (mem_inter.mp hh).2
    (insert_subset (mem_inter.mp kin).2 (sdiff_subset.trans sdiff_subset))
  have pair : N G z ∩ W = {h,k} := by
    ext x
    constructor
    · intro hx
      obtain ⟨xn,xw⟩ := mem_inter.mp hx
      rcases caseW xw with e|e|⟨xo,_⟩
      · simp [e]
      · simp [e]
      exact ((mem_sdiff.mp xo).2 xn).elim
    intro hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with e|e <;> subst x
    · exact mem_inter.mpr ⟨(mem_inter.mp hh).1,mem_insert_self _ _⟩
    exact mem_inter.mpr ⟨(mem_inter.mp kin).1,mem_insert_of_mem (mem_insert_self _ _)⟩
  have seven (v : Fin n) (hv : v ∈ N G z ∩ U) : 7 ≤ (N G v ∩ W).card := by
    have inc : N G v ∩ U ⊆ (N G v ∩ W) ∪ L := by
      intro x hx
      obtain ⟨vx,xu⟩ := mem_inter.mp hx
      by_cases xl : x ∈ L
      · exact mem_union_right _ xl
      have xn : x ∉ N G z := fun e => (out v hv).2 x ((memN G).mp e) ((memN G).mp vx)
      exact mem_union_left _ (mem_inter.mpr ⟨vx,mem_insert_of_mem (mem_insert_of_mem
        (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨xu,xn⟩,xl⟩))⟩)
    have le := (regular v (mem_inter.mp hv).2).trans ((card_le_card inc).trans (card_union_le _ _))
    omega
  have preserve {x : Fin n} (hx : x ∈ slot G V z h) : x ∈ slot G W z h := by
    obtain ⟨xm,e⟩ := mem_filter.mp hx
    obtain ⟨xv,xn⟩ := mem_sdiff.mp xm
    have bound : c G z x ≤ 2 := by unfold c; rw [e,card_singleton]; decide
    have xl := keep x (sub xv) bound (fun y hy => clean x xv y (mem_inter.mp hy).2)
    have xw : x ∈ W := mem_insert_of_mem (mem_insert_of_mem
      (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨sub xv,xn⟩,xl⟩))
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨xw,xn⟩,e⟩
  have incl : N G z ∩ W ⊆ N G z ∩ U := inter_subset_inter (Subset.refl _) wu
  have wd {x : Fin n} (xw : x ∈ W) (xn : x ∉ N G z) : x ∉ L := by
    rcases caseW xw with e|e|p
    · exact (xn (e.symm ▸ (mem_inter.mp hh).1)).elim
    · exact (xn (e.symm ▸ (mem_inter.mp kin).1)).elim
    exact p.2
  refine Setup.impossible (G := G) (U := W) (z := z) (h := h) (k := k) (a := a) (b := b)
    ⟨bad,fun zw => zo (wu zw),?_,?_,?_,hd,pair,kh.symm,seven h hh,seven k kin,
      fun v hv => out v (incl hv),preserve av,preserve bv,ab,?_⟩
  · intro x xw v hv br
    have xn : x ∉ N G z := fun e => (out v (incl hv)).2 x ((memN G).mp e) br.1.symm
    exact low x (wu xw) (wd xw xn) v (incl hv) br
  · exact fun y hy => clean a (mem_sdiff.mp (mem_filter.mp av).1).1 y (wu hy)
  · exact fun y hy => clean b (mem_sdiff.mp (mem_filter.mp bv).1).1 y (wu hy)
  intro x hx
  obtain ⟨xw,xn⟩ := mem_sdiff.mp hx
  exact cap x (mem_sdiff.mpr ⟨wu xw,xn⟩) (wd xw xn)

end E151Next.Outside.SevenColumns
#print axioms E151Next.Outside.SevenColumns.critical_two
