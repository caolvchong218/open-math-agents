import High13Outside
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace E151Next.Outside

open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {A B U : Finset (Fin n)}

/-- The set contains no maximal clique of the ambient graph of size at least two. -/
def Safe (A : Finset (Fin n)) : Prop :=
  ∀ q, G.IsBigMaximalClique q → q ⊆ A → False

lemma neighbourhood {x : Fin n} (sub : A ⊆ N G x) : Safe G A := by
  intro q hq sq
  obtain ⟨w,wq,nxw⟩ := escapes_neighbor G x q hq
  exact nxw ((memN G).mp (sub (sq wq)))

lemma join (ha : Safe G A) (hb : Safe G B)
    (apart : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) : Safe G (A ∪ B) := by
  intro q hq sq
  by_cases sa : q ⊆ A
  · exact ha q hq sa
  obtain ⟨b,bq,ba⟩ := not_subset.mp sa
  have bb := (mem_union.mp (sq bq)).resolve_left ba
  apply hb q hq
  intro a aq
  refine (mem_union.mp (sq aq)).resolve_left ?_
  intro aa
  have ab : a ≠ b := fun h => ba (h ▸ aa)
  exact apart a aa b bb (hq.1.1 aq bq ab)

private lemma one (x : Fin n) : Safe G {x} := by
  intro q hq sq
  have h := card_le_card sq
  rw [card_singleton] at h
  have := hq.2
  omega

/-- The small Ramsey recurrence works directly with safe subsets:
neighbourhoods supply one branch and non-neighbours supply the other. -/
def Ramsey (k m : ℕ) : Prop :=
  ∀ A : Finset (Fin n), m ≤ A.card → ∃ T ⊆ A, k ≤ T.card ∧ Safe G T

private lemma step {k m p : ℕ} (ind : Ramsey G k m)
    (arith : ∀ A : Finset (Fin n), p ≤ A.card →
      (∀ x ∈ A, (N G x ∩ A).card ≤ k) →
      ∃ x ∈ A, m + (N G x ∩ A).card < A.card) : Ramsey G (k+1) p := by
  intro A size
  by_cases hi : ∃ x ∈ A, k + 1 ≤ (N G x ∩ A).card
  · obtain ⟨x,_,hx⟩ := hi
    exact ⟨_,inter_subset_right,hx,neighbourhood G inter_subset_left⟩
  push Not at hi
  obtain ⟨x,hx,lt⟩ := arith A size (fun v hv => Nat.le_of_lt_succ (hi v hv))
  let S := (A \ N G x).erase x
  have big : m ≤ S.card := by
    have part := card_sdiff_add_card_inter A (N G x)
    rw [inter_comm] at part
    unfold S
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨hx,fun h => ((memN G).mp h).ne rfl⟩)]
    omega
  obtain ⟨T,sub,sz,safe⟩ := ind S big
  have xn : x ∉ T := fun h => (mem_erase.mp (sub h)).1 rfl
  refine ⟨{x} ∪ T,union_subset (singleton_subset_iff.mpr hx)
    (sub.trans (erase_subset _ _ |>.trans sdiff_subset)),?_,join G (one G x) safe ?_⟩
  · rw [singleton_union,card_insert_of_notMem xn]
    omega
  intro a ha b hb ab
  obtain rfl : a = x := mem_singleton.mp ha
  exact (mem_sdiff.mp (mem_of_mem_erase (sub hb))).2 ((memN G).mpr ab)

private lemma sum_even (A : Finset (Fin n)) :
    ∃ m : ℕ, (∑ x ∈ A, (N G x ∩ A).card) = 2*m := by
  let D : SimpleGraph (Fin n) := {
    Adj := fun x y => x ∈ A ∧ y ∈ A ∧ G.Adj x y
    symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
    loopless := ⟨fun _ h => h.2.2.ne rfl⟩ }
  have e (x : Fin n) (hx : x ∈ A) : (N G x ∩ A).card = D.degree x := by
    rw [← D.card_neighborFinset_eq_degree]
    congr 1
    ext y
    simp [D,hx,memN,and_comm]
  refine ⟨D.edgeFinset.card,?_⟩
  rw [sum_congr rfl e,← D.sum_degrees_eq_twice_card_edges]
  apply sum_subset (subset_univ _)
  intro x _ hx
  rw [← D.card_neighborFinset_eq_degree]
  apply card_eq_zero.mpr
  ext y
  simp [D,hx]

theorem ramsey_three : Ramsey G 3 6 := by
  have base : Ramsey G 1 1 := by
    intro A h
    obtain ⟨x,hx⟩ := card_pos.mp h
    exact ⟨{x},singleton_subset_iff.mpr hx,by simp,one G x⟩
  have two : Ramsey G 2 3 := by
    apply step G base
    intro A h le
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
    have := le x hx
    exact ⟨x,hx,by omega⟩
  apply step G two
  intro A h le
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  have := le x hx
  exact ⟨x,hx,by omega⟩

theorem ramsey_four : Ramsey G 4 9 := by
  apply step G (ramsey_three G)
  intro A h le
  by_contra! none
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  have size : A.card = 9 := by
    have := none x hx
    have := le x hx
    omega
  have eq (v : Fin n) (hv : v ∈ A) : (N G v ∩ A).card = 3 := by
    have := none v hv
    have := le v hv
    omega
  obtain ⟨m,hm⟩ := sum_even G A
  rw [sum_congr rfl eq,sum_const,smul_eq_mul,size] at hm
  omega

theorem ramsey_five : Ramsey G 5 14 := by
  apply step G (ramsey_four G)
  intro A h le
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  have := le x hx
  exact ⟨x,hx,by omega⟩

noncomputable def clearSet (U A : Finset (Fin n)) :=
  (Uᶜ).filter fun z => ∀ x ∈ A, ¬ G.Adj x z

noncomputable def outsideShort (U : Finset (Fin n)) (x : Fin n) :=
  4 - (N G x ∩ Uᶜ).card

noncomputable def repeats (A : Finset (Fin n)) (z : Fin n) :=
  (N G z ∩ A).card - 1

noncomputable def burden (U A : Finset (Fin n)) :=
  (∑ x ∈ A, outsideShort G U x) + ∑ z ∈ Uᶜ, repeats G A z

theorem clear_small {k m : ℕ} (bad : ¬ G.cliqueTransversalNumber ≤ n - 13)
    (ar : Ramsey G k m) (sub : A ⊆ U) (safe : Safe G A)
    (size : 13 ≤ A.card+k) : (clearSet G U A).card < m := by
  by_contra! large
  obtain ⟨T,st,ts,ht⟩ := ar _ large
  have dis : Disjoint A T :=
    disjoint_left.mpr fun x hx tx => mem_compl.mp (mem_filter.mp (st tx)).1 (sub hx)
  have total : 12 + 1 ≤ (A ∪ T).card := by
    rw [card_union_of_disjoint dis]
    omega
  obtain ⟨q,hq,sq⟩ := large_set G (d := 12) bad _ total
  exact join G safe ht (fun a ha _ hb => (mem_filter.mp (st hb)).2 a ha) q hq sq

lemma edge_sum (A B : Finset (Fin n)) :
    (∑ x ∈ A, (N G x ∩ B).card) = ∑ y ∈ B, (N G y ∩ A).card := by
  have e (x : Fin n) (T : Finset (Fin n)) :
      (N G x ∩ T).card = ∑ y ∈ T, if G.Adj x y then 1 else 0 := by
    rw [← card_filter]
    apply congrArg Finset.card
    ext y
    simp [memN,and_comm]
  simp only [e]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [G.adj_comm]

lemma split_degree (U : Finset (Fin n)) (x : Fin n) :
    (N G x ∩ Uᶜ).card + (N G x ∩ U).card = (N G x).card := by
  have h : N G x ∩ Uᶜ = N G x \ (N G x ∩ U) := by ext; simp
  rw [h,card_sdiff_of_subset inter_subset_left]
  exact Nat.sub_add_cancel (card_le_card inter_subset_left)

lemma inner_eight (K : CoreData G U) {x : Fin n} (hx : x ∈ U) :
    8 ≤ (N G x ∩ U).card :=
  (K.eight x hx).trans (card_le_card fun _ h =>
    mem_inter.mpr ⟨links_sub G U x h,links_core G U x h⟩)

lemma outside_four (deg : ∀ x, (N G x).card ≤ 12) (K : CoreData G U)
    {x : Fin n} (hx : x ∈ U) :
    outsideShort G U x + (N G x ∩ Uᶜ).card = 4 := by
  have := split_degree G U x
  have := inner_eight G K hx
  have := deg x
  unfold outsideShort
  omega

lemma burden_identity (deg : ∀ x, (N G x).card ≤ 12) (K : CoreData G U)
    (sub : A ⊆ U) :
    n + burden G U A = 4*A.card + U.card + (clearSet G U A).card := by
  have rows := sum_congr (s₁ := A) rfl (fun _ hx => outside_four G deg K (sub hx))
  rw [sum_add_distrib,sum_const,smul_eq_mul,edge_sum] at rows
  have col (z : Fin n) (hz : z ∈ Uᶜ) :
      1 + repeats G A z =
        (N G z ∩ A).card + if ∀ x ∈ A, ¬ G.Adj x z then 1 else 0 := by
    unfold repeats
    split
    next none =>
      have h : N G z ∩ A = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨zn,ha⟩ := mem_inter.mp hx
        exact none x ha ((memN G).mp zn).symm
      simp [h]
    next hit =>
      push Not at hit
      obtain ⟨x,hx,xz⟩ := hit
      have pos : 0 < (N G z ∩ A).card :=
        card_pos.mpr ⟨x,mem_inter.mpr ⟨(memN G).mpr xz.symm,hx⟩⟩
      omega
  have cols := sum_congr (s₁ := Uᶜ) rfl col
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_add_distrib,← card_filter] at cols
  rw [card_compl,Fintype.card_fin] at cols
  have sz := card_le_univ U
  rw [Fintype.card_fin] at sz
  unfold burden clearSet
  omega

theorem eight_cost (hn : n = 62) (bad : ¬ G.cliqueTransversalNumber ≤ n - 13)
    (deg : ∀ x, (N G x).card ≤ 12) (K : CoreData G U)
    (sub : A ⊆ U) (safe : Safe G A) (size : A.card = 8) :
    17 + burden G U A ≤ U.card := by
  have := clear_small G bad (ramsey_five G) sub safe (by omega)
  have := burden_identity G deg K sub
  omega

theorem nine_cost (hn : n = 62) (bad : ¬ G.cliqueTransversalNumber ≤ n - 13)
    (deg : ∀ x, (N G x).card ≤ 12) (K : CoreData G U)
    (sub : A ⊆ U) (safe : Safe G A) (size : A.card = 9) :
    18 + burden G U A ≤ U.card := by
  have := clear_small G bad (ramsey_four G) sub safe (by omega)
  have := burden_identity G deg K sub
  omega

end E151Next.Outside

#print axioms E151Next.Outside.eight_cost
#print axioms E151Next.Outside.nine_cost
