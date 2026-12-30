import Erdos151Through46

/- Four matched pairs. The projected graph misses one pair CD. Of the
four initial choices on AB, each extension vertex C or D obstructs at
most as many choices as its smaller incidence count with A and B. -/
namespace E151Next

open Finset
open scoped Classical

namespace PairExtension

variable (Q : SimpleGraph (Fin 4 × Bool))

noncomputable def links (i j : Fin 4) : Finset (Bool × Bool) :=
  univ.filter fun p => Q.Adj (i,p.1) (j,p.2)

noncomputable def blocked (i j k : Fin 4) : Finset (Bool × Bool) :=
  univ.filter fun p => ∀ c : Bool, Q.Adj (i,p.1) (k,c) ∨ Q.Adj (j,p.2) (k,c)

private lemma flip_le (s t : Finset (Bool × Bool))
    (f : ∀ p ∈ s, p.swap ∈ t) : s.card ≤ t.card := by
  apply card_le_card_of_injOn Prod.swap f
  intro a _ b _ h
  simpa using congrArg Prod.swap h

private lemma links_sym (i j : Fin 4) : (links Q i j).card = (links Q j i).card := by
  apply Nat.le_antisymm
  all_goals
    apply flip_le
    intro p hp
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.symm⟩

private lemma block_swap (i j k : Fin 4) :
    (blocked Q i j k).card ≤ (blocked Q j i k).card := by
  apply flip_le
  intro p hp
  exact mem_filter.mpr ⟨mem_univ _,fun c => Or.symm ((mem_filter.mp hp).2 c)⟩

variable (thin : ∀ i j a b c, Q.Adj (i,a) (j,b) → Q.Adj (i,a) (j,c) → b = c)
include thin

private lemma links_two (i j : Fin 4) : (links Q i j).card ≤ 2 := by
  have h : (links Q i j).card ≤ (univ : Finset Bool).card := by
    apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
    rintro ⟨a,b⟩ hp ⟨a',b'⟩ hq h
    change a = a' at h
    subst a'
    exact Prod.ext rfl (thin i j a b b' (mem_filter.mp hp).2 (mem_filter.mp hq).2)
  simpa using h

private lemma block_le (i j k : Fin 4) :
    (blocked Q i j k).card ≤ (links Q i k).card := by
  have both (p : Bool × Bool) (hp : p ∈ blocked Q i j k) :
      ∃ c : Bool, Q.Adj (i,p.1) (k,c) ∧ Q.Adj (j,p.2) (k,!c) := by
    have h := (mem_filter.mp hp).2
    rcases h false with hf|hf <;> rcases h true with ht|ht
    · exact absurd (thin i k p.1 false true hf ht) (by decide)
    · exact ⟨false,hf,ht⟩
    · exact ⟨true,ht,hf⟩
    · exact absurd (thin j k p.2 false true hf ht) (by decide)
  choose! c hc using both
  refine card_le_card_of_injOn (fun p => (p.1, c p)) ?_ ?_
  · intro p hp
    apply mem_filter.mpr
    exact ⟨mem_univ _, (hc p hp).1⟩
  · intro p hp q hq h
    change p ∈ blocked Q i j k at hp
    change q ∈ blocked Q i j k at hq
    simp only [Prod.mk.injEq] at h
    have b := (hc p hp).2.symm
    rw [h.2] at b
    exact Prod.ext h.1 (thin k j _ _ _ b (hc q hq).2.symm)

omit thin

private lemma link_sum :
    (∑ x, (univ.filter (Q.Adj x)).card) = ∑ i, ∑ j, (links Q i j).card := by
  simp only [links, card_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  exact sum_comm

private lemma expand_four (f : Fin 4 → ℕ) :
    (∑ i, f i) = f 0 + (f 1 + (f 2 + f 3)) := by
  have univ4 : (univ : Finset (Fin 4)) = {0,1,2,3} := by decide
  rw [univ4, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]


include thin
private lemma extend (i j k l : Fin 4)
    (hd : i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l)
    (hc : ∀ t : Fin 4, t = i ∨ t = j ∨ t = k ∨ t = l)
    (miss : (links Q k l).card = 0)
    (bound : (links Q i j).card + (links Q i k).card + (links Q i l).card +
      (links Q j k).card + (links Q j l).card ≤ 5) :
    ∃ f : Fin 4 → Bool, ∀ i j, ¬ Q.Adj (i, f i) (j, f j) := by
  have a := links_two Q thin i j
  have b := block_le Q thin i j k
  have c := (block_swap Q i j k).trans (block_le Q thin j i k)
  have d := block_le Q thin i j l
  have e := (block_swap Q i j l).trans (block_le Q thin j i l)
  have good : ∃ p : Bool × Bool, p ∉ links Q i j ∪ blocked Q i j k ∪ blocked Q i j l := by
    by_contra! bad
    have h : (univ : Finset (Bool × Bool)) ⊆ links Q i j ∪ blocked Q i j k ∪ blocked Q i j l :=
      fun p _ => bad p
    have h' := (card_le_card h).trans (card_union_le _ _)
    have h'' := card_union_le (links Q i j) (blocked Q i j k)
    rw [show (univ : Finset (Bool × Bool)).card = 4 by decide] at h'
    omega
  obtain ⟨⟨u,v⟩,hp⟩ := good
  simp only [links, blocked, mem_union, mem_filter, mem_univ, true_and, not_or] at hp
  obtain ⟨⟨huv,hk⟩,hl⟩ := hp
  obtain ⟨w, hkw⟩ := not_forall.mp hk
  obtain ⟨z, hlz⟩ := not_forall.mp hl
  obtain ⟨huw,hvw⟩ := not_or.mp hkw
  obtain ⟨huz,hvz⟩ := not_or.mp hlz
  have hwz : ¬ Q.Adj (k,w) (l,z) := by
    intro h
    have ht : (w,z) ∈ links Q k l := mem_filter.mpr ⟨mem_univ _,h⟩
    exact (card_pos.mpr ⟨_,ht⟩).ne' miss
  obtain ⟨hij,hik,hil,hjk,hjl,hkl⟩ := hd
  let f : Fin 4 → Bool := fun t => if t = i then u else if t = j then v else if t = k then w else z
  have fi : f i = u := by simp [f]
  have fj : f j = v := by simp [f,hij.symm]
  have fk : f k = w := by simp [f,hik.symm,hjk.symm]
  have fl : f l = z := by simp [f,hil.symm,hjl.symm,hkl.symm]
  refine ⟨f,?_⟩
  intro x y
  rcases hc x with hx | hx | hx | hx <;> rcases hc y with hy | hy | hy | hy <;>
    rw [hx,hy] <;> simp only [fi,fj,fk,fl]
  all_goals first | exact Q.irrefl | assumption | (intro h; exact absurd h.symm (by assumption))

end PairExtension

open PairExtension


/-- A symmetric relation on four binary choices, with at most five edges and
matching incidence between each two choices, permits an independent transversal. -/
theorem four_pairs (Q : SimpleGraph (Fin 4 × Bool))
    (no : ∀ i b c, ¬ Q.Adj (i,b) (i,c))
    (thin : ∀ i j a b c, Q.Adj (i,a) (j,b) → Q.Adj (i,a) (j,c) → b = c)
    (size : (∑ x, (univ.filter (Q.Adj x)).card) ≤ 10) :
    ∃ f : Fin 4 → Bool, ∀ i j, ¬ Q.Adj (i, f i) (j, f j) := by
  have self (i : Fin 4) : (links Q i i).card = 0 := by
    simp [links, no]
  rw [link_sum] at size
  simp only [expand_four, self, links_sym Q 1 0, links_sym Q 2 0, links_sym Q 2 1,
    links_sym Q 3 0, links_sym Q 3 1, links_sym Q 3 2] at size
  by_cases h23 : (links Q 2 3).card = 0
  · exact extend Q thin 0 1 2 3 (by decide) (by decide) h23 (by omega)
  by_cases h13 : (links Q 1 3).card = 0
  · apply extend Q thin 0 2 1 3 (by decide) (by decide) h13
    rw [links_sym Q 2 1]
    omega
  by_cases h12 : (links Q 1 2).card = 0
  · apply extend Q thin 0 3 1 2 (by decide) (by decide) h12
    rw [links_sym Q 3 1, links_sym Q 3 2]
    omega
  by_cases h03 : (links Q 0 3).card = 0
  · apply extend Q thin 1 2 0 3 (by decide) (by decide) h03
    rw [links_sym Q 1 0, links_sym Q 2 0]
    omega
  by_cases h02 : (links Q 0 2).card = 0
  · apply extend Q thin 1 3 0 2 (by decide) (by decide) h02
    rw [links_sym Q 1 0, links_sym Q 3 0, links_sym Q 3 2]
    omega
  apply extend Q thin 2 3 0 1 (by decide) (by decide) (by omega)
  rw [links_sym Q 2 0, links_sym Q 2 1, links_sym Q 3 0, links_sym Q 3 1]
  omega

end E151Next
#print axioms E151Next.four_pairs
