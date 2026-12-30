import Erdos151Through46

namespace E151Next

open SimpleGraph Finset E151Bounded OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- The three global conditions on a saturated counterexample at threshold eleven. -/
structure DegreeData : Prop where
  diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w
  cover : ∀ (u v : Fin n) (C : Finset (Fin n)),
    (∀ x y, G.Adj u x → ¬ G.Adj v x → G.Adj v y → ¬ G.Adj u y →
      G.Adj x y → x ∈ C ∨ y ∈ C) →
    (univ.filter fun x => (G.Adj u x ∨ G.Adj v x) ∧ x ∉ C).card < 11
  deg : ∀ v, (N G v).card < 11

noncomputable def links (U : Finset (Fin n)) (u : Fin n) :=
  (U.filter (G.Adj u)).filter fun x => ∃ y ∈ U.filter (G.Adj u), G.Adj x y

noncomputable def defect (u : Fin n) :=
  ∑ x ∈ N G u, (10 - (N G x).card)

noncomputable def excess (u : Fin n) :=
  ∑ y ∈ outer G u, (c G u y - 2)

noncomputable def linkSum (u : Fin n) :=
  ∑ x ∈ N G u, c G u x

noncomputable def cost (u : Fin n) :=
  (linkSum G u - 18) + excess G u + defect G u

structure CoreData (U : Finset (Fin n)) : Prop where
  ne : U.Nonempty
  eight : ∀ u ∈ U, 8 ≤ (links G U u).card
  sum : ∀ u ∈ U, 18 ≤ linkSum G u

variable {U : Finset (Fin n)} {u x : Fin n}

lemma links_sub (U : Finset (Fin n)) (u : Fin n) : links G U u ⊆ N G u :=
  (filter_subset _ _).trans (filter_subset_filter _ (subset_univ _))

lemma links_core (U : Finset (Fin n)) (u : Fin n) : links G U u ⊆ U :=
  (filter_subset _ _).trans (filter_subset _ _)

lemma defect_le (hx : x ∈ N G u) : 10 - (N G x).card ≤ defect G u :=
  single_le_sum (f := fun y => 10 - (N G y).card) (fun _ _ => Nat.zero_le _) hx

lemma cost_ge : defect G u ≤ cost G u := Nat.le_add_left _ _

lemma budget11 (H : DegreeData G) (u : Fin n) :
    2*n + (N G u).card^2 + linkSum G u + excess G u + defect G u ≤
      2 + 22 * (N G u).card :=
  budget G (h := 11) H.cover H.diam H.deg u

lemma all_min_degree (H : DegreeData G) (hn : 47 ≤ n) (u : Fin n) :
    6 ≤ (N G u).card ∧ (50 ≤ n → 7 ≤ (N G u).card) := by
  have hb := budget11 G H u
  by_cases hd : (N G u).card ≤ 6
  · interval_cases h : (N G u).card <;> omega
  · omega

lemma core_degree (H : DegreeData G) (K : CoreData G U) (hu : u ∈ U) :
    8 ≤ (N G u).card ∧ (N G u).card ≤ 10 :=
  ⟨(K.eight u hu).trans (card_le_card (links_sub G U u)), Nat.le_of_lt_succ (H.deg u)⟩

lemma core_budget (H : DegreeData G) (K : CoreData G U) (hu : u ∈ U) :
    2*n + (N G u).card^2 + 16 + cost G u ≤ 22 * (N G u).card := by
  have hb := budget11 G H u
  have hs := K.sum u hu
  unfold cost
  omega

lemma degree8_budget (H : DegreeData G) (K : CoreData G U) (hu : u ∈ U)
    (hd : (N G u).card = 8) : 2*n + cost G u ≤ 96 := by
  have hb := core_budget G H K hu
  rw [hd] at hb
  omega

lemma degree9_budget (H : DegreeData G) (K : CoreData G U) (hu : u ∈ U)
    (hd : (N G u).card = 9) : 2*n + cost G u ≤ 101 := by
  have hb := core_budget G H K hu
  rw [hd] at hb
  omega

lemma degree10_budget (H : DegreeData G) (K : CoreData G U) (hu : u ∈ U)
    (hd : (N G u).card = 10) : 2*n + cost G u ≤ 104 := by
  have hb := core_budget G H K hu
  rw [hd] at hb
  omega

lemma core_range (H : DegreeData G) (K : CoreData G U) (hu : u ∈ U) :
    2*n + cost G u ≤ 104 ∧ (49 ≤ n → 9 ≤ (N G u).card) ∧
      (51 ≤ n → (N G u).card = 10) := by
  obtain ⟨h8,h10⟩ := core_degree G H K hu
  have r8 := degree8_budget G H K hu
  have r9 := degree9_budget G H K hu
  have r10 := degree10_budget G H K hu
  omega

theorem order_le_52 (H : DegreeData G) (K : CoreData G U) : n ≤ 52 := by
  obtain ⟨v,hv⟩ := K.ne
  have := (core_range G H K hv).1
  omega

/-- If the budget has no slack, every neighbour is of maximum degree
and every vertex outside the closed neighbourhood has at most two witnesses. -/
lemma exact_case (H : DegreeData G) (K : CoreData G U) (hu : u ∈ U)
    (hz : cost G u = 0) :
    linkSum G u = 18 ∧ (∀ v ∈ N G u, (N G v).card = 10) ∧
      (∀ y ∈ outer G u, c G u y ≤ 2) := by
  have hs := K.sum u hu
  unfold cost at hz
  refine ⟨by omega, ?_, ?_⟩
  · intro v hv
    have := H.deg v
    have h := defect_le G hv
    omega
  · intro y hy
    have he : c G u y - 2 ≤ excess G u :=
      single_le_sum (f := fun w => c G u w - 2) (fun _ _ => Nat.zero_le _) hy
    omega

theorem degree8_at_48 (H : DegreeData G) (K : CoreData G U) (hu : u ∈ U)
    (hn : 48 ≤ n) (hd : (N G u).card = 8) :
    n = 48 ∧ linkSum G u = 18 ∧ (∀ v ∈ N G u, (N G v).card = 10) ∧
      (∀ y ∈ outer G u, c G u y ≤ 2) := by
  have hb := degree8_budget G H K hu hd
  exact ⟨by omega, exact_case G H K hu (by omega)⟩

theorem all_at_52 (H : DegreeData G) (K : CoreData G U) (hu : u ∈ U) (hn : 52 ≤ n) :
    n = 52 ∧ (N G u).card = 10 ∧ linkSum G u = 18 ∧
      (∀ v ∈ N G u, (N G v).card = 10) ∧ (∀ y ∈ outer G u, c G u y ≤ 2) := by
  obtain ⟨hb,_,hd⟩ := core_range G H K hu
  exact ⟨by omega, hd (by omega), exact_case G H K hu (by omega)⟩

lemma links_shortfall (H : DegreeData G) (u : Fin n) (S : Finset (Fin n))
    (_hS : S ⊆ N G u) :
    (S.filter fun x => (N G x).card ≠ 10).card ≤ ∑ x ∈ S, (10 - (N G x).card) := by
  have hs : (S.filter fun x => (N G x).card ≠ 10).card =
      ∑ x ∈ S, if (N G x).card ≠ 10 then 1 else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  rw [hs]
  apply sum_le_sum
  intro v _
  have := H.deg v
  split <;> omega

lemma full_links (H : DegreeData G) (K : CoreData G U) (hu : u ∈ U) :
    8 ≤ ((links G U u).filter fun x => (N G x).card = 10).card + defect G u := by
  have hs := links_sub G U u
  have hl : ((links G U u).filter fun x => (N G x).card ≠ 10).card ≤ defect G u :=
    (links_shortfall G H u _ hs).trans
      (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _))
  have he := card_filter_add_card_filter_not (s := links G U u)
    (fun x => (N G x).card = 10)
  exact (K.eight u hu).trans (he.symm.trans_le (Nat.add_le_add le_rfl hl))

/-- All orders under consideration force at least one full-degree vertex
inside the core, since even a degree-nine vertex can lose at most seven
degrees among its neighbours at order 47. -/
theorem full_exists (H : DegreeData G) (K : CoreData G U) (hn : 47 ≤ n) :
    ∃ u ∈ U, (N G u).card = 10 := by
  obtain ⟨v,hv⟩ := K.ne
  by_cases h : (N G v).card = 10
  · exact ⟨v,hv,h⟩
  have hl := full_links G H K hv
  have hd := core_degree G H K hv
  have hb8 := degree8_budget G H K hv
  have hb9 := degree9_budget G H K hv
  have hc := cost_ge G (u := v)
  have hp : 0 < ((links G U v).filter fun x => (N G x).card = 10).card := by omega
  obtain ⟨w,hw⟩ := card_pos.mp hp
  obtain ⟨hwL,hw10⟩ := mem_filter.mp hw
  exact ⟨w,links_core G U v hwL,hw10⟩

end E151Next
#print axioms E151Next.full_exists
#print axioms E151Next.degree8_at_48
#print axioms E151Next.all_at_52
