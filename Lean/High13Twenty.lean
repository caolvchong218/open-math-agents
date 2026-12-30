import High13Nineteen
import High13SmallCore

namespace E151Next.Outside

open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

private lemma local19 (hn : n = 62) (bad : ¬ G.cliqueTransversalNumber ≤ n - 13)
    (deg : ∀ x, (N G x).card ≤ 12) (K : CoreData G U) (size : U.card = 19)
    (x : Fin n) (hx : x ∈ U) : burden G U (N G x ∩ U) ≤ 2 := by
  have ss := cost_one G hn bad deg K hx
  have hi := outside_four G deg K hx
  have sp := split_degree G U x
  have lo := inner_eight G K hx
  have cap := deg x
  have safe : Safe G (N G x ∩ U) := neighbourhood G inter_subset_left
  by_cases e : (N G x ∩ U).card = 8
  · have := eight_cost G hn bad deg K inter_subset_right safe e
    omega
  by_cases h : (N G x ∩ U).card = 9
  · have := nine_cost G hn bad deg K inter_subset_right safe h
    omega
  have := clear_small G bad (ramsey_three G) inter_subset_right safe (by omega)
  have := burden_identity G deg K (show N G x ∩ U ⊆ U from inter_subset_right)
  omega

private lemma regular19 (hn : n = 62) (bad : ¬ G.cliqueTransversalNumber ≤ n - 13)
    (deg : ∀ x, (N G x).card ≤ 12) (K : CoreData G U) (size : U.card = 19)
    (common : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∃ z ∈ U, G.Adj u z ∧ G.Adj v z) :
    (∀ u ∈ U, (N G u ∩ U).card = 8 ∧ (N G u ∩ Uᶜ).card = 4) ∧
      33 ≤ ∑ x ∈ U, ∑ z ∈ Uᶜ, repeats G (N G x ∩ U) z := by
  have cap := sum_le_sum (s := U) (local19 G hn bad deg K size)
  unfold burden at cap
  rw [sum_add_distrib,sum_const,smul_eq_mul,size] at cap
  have out := sum_congr (s₁ := U) rfl (fun _ hx => outside_four G deg K hx)
  rw [sum_add_distrib,sum_const,smul_eq_mul,edge_sum,size] at out
  have short := short_total G K
  have rp := sum_le_sum (s := Uᶜ) (fun z _ => common_repeats G common z)
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_compl,Fintype.card_fin,size,sum_comm] at rp
  refine ⟨?_,by omega⟩
  intro u hu
  have p : outsideShort G U u ≤ ∑ x ∈ U, outsideShort G U x :=
    single_le_sum (f := outsideShort G U) (fun _ _ => Nat.zero_le _) hu
  have := outside_four G deg K hu
  have := split_degree G U u
  have := inner_eight G K hu
  have := deg u
  omega

private lemma add_safe (two : ∀ u ∈ U, ∀ v ∈ U, G.Adj u v →
    2 ≤ ((N G u ∩ U).filter (G.Adj v)).card)
    {a b : Fin n} (hb : b ∈ U)
    (few : ((N G a ∩ U).filter (G.Adj b)).card ≤ 1) :
    Safe G (insert b (N G a ∩ U)) := by
  intro q hq sub
  have bq : b ∈ q := by
    by_contra nb
    apply neighbourhood G (x := a) (A := N G a ∩ U) inter_subset_left q hq
    intro x hx
    exact (mem_insert.mp (sub hx)).resolve_left (fun e => nb (e ▸ hx))
  have here (x : Fin n) (hx : x ∈ q) (xb : x ≠ b) :
      x ∈ (N G a ∩ U).filter (G.Adj b) :=
    mem_filter.mpr ⟨(mem_insert.mp (sub hx)).resolve_left xb,hq.1.1 bq hx xb.symm⟩
  have ne : (q.erase b).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem bq]
    have := hq.2
    omega
  obtain ⟨x,hx⟩ := ne
  obtain ⟨xb,xq⟩ := mem_erase.mp hx
  have xm := here x xq xb
  have xu := (mem_inter.mp (mem_filter.mp xm).1).2
  have bx := (mem_filter.mp xm).2
  obtain ⟨t,ht⟩ := card_pos.mp ((show 0 < 2 by decide).trans_le (two b hb x xu bx))
  obtain ⟨ht,xt⟩ := mem_filter.mp ht
  have bt := (memN G).mp (mem_inter.mp ht).1
  obtain ⟨w,wq,ntw⟩ := escapes_neighbor G t q hq
  have wb : w ≠ b := by rintro rfl; exact ntw bt.symm
  have eq : w = x := card_le_one.mp few w (here w wq wb) x xm
  exact ntw (eq.symm ▸ xt.symm)

private noncomputable def mass (U : Finset (Fin n)) (a : Fin n) :=
  ∑ z ∈ Uᶜ, repeats G (N G a ∩ U) z

private lemma rich (hn : n = 62) (bad : ¬ G.cliqueTransversalNumber ≤ n - 13)
    (deg : ∀ x, (N G x).card ≤ 12) (K : CoreData G U) (size : U.card = 19)
    (reg : ∀ u ∈ U, (N G u ∩ U).card = 8)
    (two : ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → 2 ≤ ((N G u ∩ U).filter (G.Adj v)).card)
    {a : Fin n} (ha : a ∈ U) (sat : 2 ≤ mass G U a)
    (b : Fin n) (hb : b ∈ U) :
    2 ≤ ((N G a ∩ U).filter (G.Adj b)).card := by
  by_cases adj : G.Adj a b
  · exact two a ha b hb adj
  by_contra! few
  have bn : b ∉ N G a ∩ U := fun h => adj ((memN G).mp (mem_inter.mp h).1)
  have safe := add_safe G two hb (a := a) (by omega)
  have h := nine_cost G hn bad deg K (insert_subset hb inter_subset_right) safe
    (by rw [card_insert_of_notMem bn,reg a ha])
  have le : mass G U a ≤ ∑ z ∈ Uᶜ, repeats G (insert b (N G a ∩ U)) z := by
    apply sum_le_sum
    intro z _
    exact Nat.sub_le_sub_right (card_le_card (inter_subset_inter (Subset.refl _) (subset_insert _ _))) 1
  unfold burden at h
  omega

private lemma rich_repeats {z a : Fin n} (ha : a ∈ N G z ∩ U)
    (many : ∀ b ∈ U, 2 ≤ ((N G a ∩ U).filter (G.Adj b)).card) :
    2 * (N G z ∩ U).card ≤ 2 + ∑ x ∈ U, repeats G (N G x ∩ U) z := by
  let J := (N G z ∩ U).erase a
  let X := N G a ∩ U
  have low : 2 * J.card ≤ ∑ x ∈ X, (N G x ∩ J).card := by
    rw [edge_sum]
    trans ∑ _b ∈ J, (2 : ℕ)
    · simp [Nat.mul_comm]
    apply sum_le_sum
    intro b hb
    have e : N G b ∩ X = (N G a ∩ U).filter (G.Adj b) := by
      ext x
      simp [X,memN,and_comm]
    rw [e]
    exact many b (mem_inter.mp (mem_of_mem_erase hb)).2
  have upper : (∑ x ∈ X, (N G x ∩ J).card) ≤ ∑ x ∈ U, repeats G (N G x ∩ U) z := by
    refine le_trans ?_ (sum_le_sum_of_subset (show X ⊆ U from inter_subset_right)
      (f := fun x => repeats G (N G x ∩ U) z))
    apply sum_le_sum
    intro x hx
    have ax := (memN G).mp (mem_inter.mp hx).1
    have am : a ∈ N G z ∩ (N G x ∩ U) := mem_inter.mpr
      ⟨(mem_inter.mp ha).1, mem_inter.mpr ⟨(memN G).mpr ax.symm,(mem_inter.mp ha).2⟩⟩
    have e : N G x ∩ J = (N G z ∩ (N G x ∩ U)).erase a := by
      ext y
      simp only [J,mem_inter,mem_erase]
      tauto
    unfold repeats
    rw [e,card_erase_of_mem am]
  have sz : J.card + 1 = (N G z ∩ U).card := card_erase_add_one ha
  omega

private lemma weak_column
    (common : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∃ z ∈ U, G.Adj u z ∧ G.Adj v z)
    (many : ∀ a ∈ U, 2 ≤ mass G U a → ∀ b ∈ U, 2 ≤ ((N G a ∩ U).filter (G.Adj b)).card)
    (z : Fin n) :
    2 * (N G z ∩ U).card ≤ 2 + (∑ x ∈ U, repeats G (N G x ∩ U) z) +
      ∑ a ∈ N G z ∩ U, (2 - mass G U a) := by
  by_cases high : ∃ a ∈ N G z ∩ U, 2 ≤ mass G U a
  · obtain ⟨a,ha,big⟩ := high
    exact (rich_repeats G ha (many a (mem_inter.mp ha).2 big)).trans (Nat.le_add_right _ _)
  push Not at high
  have rem : (N G z ∩ U).card ≤ ∑ a ∈ N G z ∩ U, (2 - mass G U a) := by
    trans ∑ _a ∈ N G z ∩ U, (1 : ℕ)
    · simp
    exact sum_le_sum fun a ha => by have := high a ha; omega
  have := common_repeats G common z
  omega

private lemma weighted_cut {f : Fin n → ℕ} (reg : ∀ u ∈ U, (N G u ∩ Uᶜ).card = 4) :
    (∑ z ∈ Uᶜ, ∑ u ∈ N G z ∩ U, f u) = 4 * ∑ u ∈ U, f u := by
  have e (x : Fin n) (A : Finset (Fin n)) : N G x ∩ A = A.filter (G.Adj x) := by
    ext y
    simp [memN,and_comm]
  simp only [e,sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro u hu
  trans ∑ z ∈ Uᶜ, if G.Adj u z then f u else 0
  · exact sum_congr rfl fun z _ => by rw [G.adj_comm]
  rw [← sum_filter,sum_const,smul_eq_mul,← e,reg u hu]

/-- At order nineteen the few vertices which can be extended to
a safe nine-set cannot account for the missing repetitions. -/
theorem core_twenty (hn : n = 62) (bad : ¬ G.cliqueTransversalNumber ≤ n - 13)
    (deg : ∀ x, (N G x).card ≤ 12) (K : CoreData G U)
    (common : U.card ≤ 19 → ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
      ∃ z ∈ U, G.Adj u z ∧ G.Adj v z)
    (two : (∀ x ∈ U, (N G x ∩ U).card = 8) → ∀ u ∈ U, ∀ v ∈ U,
      G.Adj u v → 2 ≤ ((N G u ∩ U).filter (G.Adj v)).card) : 20 ≤ U.card := by
  have lower := core_nineteen G hn bad deg K (fun h => common (by omega))
  by_contra! small
  have size : U.card = 19 := by omega
  have all := common size.le
  obtain ⟨reg,low⟩ := regular19 G hn bad deg K size all
  have inside (u : Fin n) (hu : u ∈ U) := (reg u hu).1
  have outside (u : Fin n) (hu : u ∈ U) := (reg u hu).2
  have many (a : Fin n) (ha : a ∈ U) := rich G hn bad deg K size inside (two inside) ha
  have pair := sum_le_sum (s := Uᶜ) (fun z _ => weak_column G all many z)
  have cut : (∑ z ∈ Uᶜ, (N G z ∩ U).card) = 76 := by
    rw [edge_sum,sum_congr rfl outside,sum_const,smul_eq_mul,size]
  have value (x : Fin n) (hx : x ∈ U) :
      (2 - mass G U x) + mass G U x = 2 := by
    have := local19 G hn bad deg K size x hx
    unfold burden at this
    unfold mass
    omega
  have values := sum_congr (s₁ := U) rfl value
  rw [sum_add_distrib,sum_const,smul_eq_mul,size] at values
  rw [← mul_sum,cut,sum_add_distrib,weighted_cut G outside,sum_add_distrib,
    sum_const,smul_eq_mul,card_compl,Fintype.card_fin,size,sum_comm] at pair
  unfold mass at values pair
  omega


/-- The support set delivered by high13_min_core has at least twenty
vertices in a sixty-two vertex counterexample. -/
theorem minimal_twenty (E : SimpleGraph (Fin n)) (hn : n = 62)
    (bad : ¬ G.cliqueTransversalNumber ≤ n - 13)
    (deg : ∀ x, (N G x).card ≤ 12) (K : CoreData G U)
    (sub : E ≤ G) (no : ¬ HasHit E) (minimal : ∀ D, D < E → HasHit D)
    (inside : ∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ links G U u)
    (out : ∀ v ∉ U, N E v = ∅) : 20 ≤ U.card := by
  have inc (u : Fin n) (hu : u ∈ U) : 8 ≤ (N E u).card ∧ N E u ⊆ U :=
    ⟨(inside u hu).1,(inside u hu).2.trans (links_core G U u)⟩
  refine core_twenty G hn bad deg K ?_ (small_two E G sub no minimal inc)
  intro size u hu v hv ne
  obtain ⟨x,hx,ux,vx⟩ := small_common E no minimal size inc out hu hv ne
  exact ⟨x,hx,sub ux,sub vx⟩

end E151Next.Outside

#print axioms E151Next.Outside.core_twenty
#print axioms E151Next.Outside.minimal_twenty
