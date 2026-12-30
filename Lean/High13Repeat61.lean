import High13Twenty
import High13ActiveBound61

namespace E151Next.Outside.Repeats61
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U A : Finset (Fin n)}

theorem eight_cost (hn : n = 61) (bad : ¬ G.cliqueTransversalNumber ≤ n - 13)
    (deg : ∀ x, (N G x).card ≤ 12) (K : CoreData G U)
    (sub : A ⊆ U) (safe : Safe G A) (size : A.card = 8) :
    16 + burden G U A ≤ U.card := by
  have := clear_small G bad (ramsey_five G) sub safe (by omega)
  have := burden_identity G deg K sub
  omega

theorem nine_cost (hn : n = 61) (bad : ¬ G.cliqueTransversalNumber ≤ n - 13)
    (deg : ∀ x, (N G x).card ≤ 12) (K : CoreData G U)
    (sub : A ⊆ U) (safe : Safe G A) (size : A.card = 9) :
    17 + burden G U A ≤ U.card := by
  have := clear_small G bad (ramsey_four G) sub safe (by omega)
  have := burden_identity G deg K sub
  omega

theorem cost_one (hn : n = 61) (bad : ¬ G.cliqueTransversalNumber ≤ n - 13)
    (deg : ∀ x, (N G x).card ≤ 12) (K : CoreData G U)
    {x : Fin n} (hx : x ∈ U) : 16 + outsideShort G U x ≤ U.card := by
  obtain ⟨u,hu⟩ := card_pos.mp ((show 0 < 8 by decide).trans_le (inner_eight G K hx))
  obtain ⟨xu,hu⟩ := mem_inter.mp hu
  have xn : x ∈ N G u ∩ U :=
    mem_inter.mpr ⟨(memN G).mpr ((memN G).mp xu).symm,hx⟩
  have big : 7 ≤ ((N G u ∩ U).erase x).card := by
    rw [card_erase_of_mem xn]
    have := inner_eight G K hu
    omega
  obtain ⟨S,hs,sz⟩ := exists_subset_card_eq big
  have xnS : x ∉ S := fun h => (mem_erase.mp (hs h)).1 rfl
  have inc : insert x S ⊆ N G u ∩ U := insert_subset xn (hs.trans (erase_subset _ _))
  have h := eight_cost G hn bad deg K (inc.trans inter_subset_right)
    (neighbourhood G (inc.trans inter_subset_left)) (by rw [card_insert_of_notMem xnS,sz])
  have le : outsideShort G U x ≤ ∑ y ∈ insert x S, outsideShort G U y :=
    single_le_sum (f := outsideShort G U) (fun _ _ => Nat.zero_le _) (mem_insert_self _ _)
  unfold burden at h
  omega

private lemma local61 (hn : n = 61) (bad : ¬ G.cliqueTransversalNumber ≤ n - 13)
    (deg : ∀ x, (N G x).card ≤ 12) (K : CoreData G U) (size : U.card ≤ 18)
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

private lemma rich (hn : n = 61) (bad : ¬ G.cliqueTransversalNumber ≤ n - 13)
    (deg : ∀ x, (N G x).card ≤ 12) (K : CoreData G U) (size : U.card = 18)
    (reg : ∀ u ∈ U, (N G u ∩ U).card = 8)
    (two : ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → 2 ≤ ((N G u ∩ U).filter (G.Adj v)).card)
    {a : Fin n} (ha : a ∈ U) (sat : 2 ≤ burden G U (N G a ∩ U))
    (b : Fin n) (hb : b ∈ U) :
    2 ≤ ((N G a ∩ U).filter (G.Adj b)).card := by
  by_cases adj : G.Adj a b
  · exact two a ha b hb adj
  by_contra! few
  have bn : b ∉ N G a ∩ U := fun h => adj ((memN G).mp (mem_inter.mp h).1)
  have safe := add_safe G two hb (a := a) (by omega)
  have h := nine_cost G hn bad deg K (insert_subset hb inter_subset_right) safe
    (by rw [card_insert_of_notMem bn,reg a ha])
  have le : burden G U (N G a ∩ U) ≤ burden G U (insert b (N G a ∩ U)) := by
    unfold burden
    refine Nat.add_le_add (sum_le_sum_of_subset (subset_insert _ _)) ?_
    apply sum_le_sum
    intro z _
    exact Nat.sub_le_sub_right (card_le_card (inter_subset_inter (Subset.refl _) (subset_insert _ _))) 1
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
    (many : ∀ a ∈ U, 2 ≤ burden G U (N G a ∩ U) → ∀ b ∈ U, 2 ≤ ((N G a ∩ U).filter (G.Adj b)).card)
    (z : Fin n) :
    2 * (N G z ∩ U).card ≤ 2 + (∑ x ∈ U, repeats G (N G x ∩ U) z) +
      ∑ a ∈ N G z ∩ U, (2 - burden G U (N G a ∩ U)) := by
  by_cases high : ∃ a ∈ N G z ∩ U, 2 ≤ burden G U (N G a ∩ U)
  · obtain ⟨a,ha,big⟩ := high
    exact (rich_repeats G ha (many a (mem_inter.mp ha).2 big)).trans (Nat.le_add_right _ _)
  push Not at high
  have rem : (N G z ∩ U).card ≤ ∑ a ∈ N G z ∩ U, (2 - burden G U (N G a ∩ U)) := by
    trans ∑ _a ∈ N G z ∩ U, (1 : ℕ)
    · simp
    exact sum_le_sum fun a ha => by have := high a ha; omega
  have := common_repeats G common z
  omega

private lemma weighted_cut {f : Fin n → ℕ} (reg : ∀ u ∈ U, (N G u ∩ Uᶜ).card ≤ 4) :
    (∑ z ∈ Uᶜ, ∑ u ∈ N G z ∩ U, f u) ≤ 4 * ∑ u ∈ U, f u := by
  have e (x : Fin n) (A : Finset (Fin n)) : N G x ∩ A = A.filter (G.Adj x) := by
    ext y
    simp [memN,and_comm]
  simp only [e,sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro u hu
  calc
   _ = ∑ z ∈ Uᶜ, if G.Adj u z then f u else 0 := sum_congr rfl fun z _ => by rw [G.adj_comm]
   _ ≤ _ := by
    rw [← sum_filter,sum_const,smul_eq_mul,← e]
    exact Nat.mul_le_mul_right _ (reg u hu)

theorem minimal_nineteen61 (E : SimpleGraph (Fin n)) (hn : n = 61)
    (bad : ¬ G.cliqueTransversalNumber ≤ n - 13)
    (deg : ∀ x, (N G x).card ≤ 12) (K : CoreData G U)
    (sub : E ≤ G) (no : ¬ HasHit E) (minimal : ∀ D, D < E → HasHit D)
    (inside : ∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ links G U u)
    (out : ∀ v ∉ U, N E v = ∅) : 19 ≤ U.card := by
  have inc (u : Fin n) (hu : u ∈ U) : 8 ≤ (N E u).card ∧ N E u ⊆ U :=
    ⟨(inside u hu).1,(inside u hu).2.trans (links_core G U u)⟩
  by_contra! low
  have size : U.card ≤ 18 := by omega
  have common : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∃ z ∈ U, G.Adj u z ∧ G.Adj v z := by
    intro u hu v hv ne
    obtain ⟨x,hx,ux,vx⟩ := small_common E no minimal (by omega) inc out hu hv ne
    exact ⟨x,hx,sub ux,sub vx⟩
  obtain ⟨u,hu⟩ := K.ne
  have below := cost_one G hn bad deg K hu
  have cost := local61 G hn bad deg K size
  have cap := sum_le_sum (s := U) cost
  rw [sum_const,smul_eq_mul] at cap
  have flow := sum_congr (s₁ := U) rfl (fun _ hx => outside_four G deg K hx)
  rw [sum_add_distrib,sum_const,smul_eq_mul,edge_sum] at flow
  have short := short_total G K
  have rp := sum_le_sum (s := Uᶜ) (fun z _ => common_repeats G common z)
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_compl,Fintype.card_fin,sum_comm] at rp
  have beq : (∑ x ∈ U, burden G U (N G x ∩ U)) =
      (∑ x ∈ U, ∑ v ∈ N G x ∩ U, outsideShort G U v) +
      ∑ x ∈ U, ∑ z ∈ Uᶜ, repeats G (N G x ∩ U) z := by
    unfold burden
    rw [sum_add_distrib]
  have size' : U.card = 18 := by
    by_contra ne
    have sm : U.card ≤ 17 := by omega
    have cost1 (x : Fin n) (hx : x ∈ U) : burden G U (N G x ∩ U) ≤ 1 := by
      have ss := cost_one G hn bad deg K hx
      have hi := outside_four G deg K hx
      have sp := split_degree G U x
      have lo := inner_eight G K hx
      have c := deg x
      have safe : Safe G (N G x ∩ U) := neighbourhood G inter_subset_left
      by_cases e : (N G x ∩ U).card = 8
      · have := eight_cost G hn bad deg K inter_subset_right safe e
        omega
      have := nine_cost G hn bad deg K inter_subset_right safe (by omega)
      omega
    have le := sum_le_sum (s := U) cost1
    rw [sum_const,smul_eq_mul] at le
    omega
  have reg (x : Fin n) (hx : x ∈ U) : (N G x ∩ U).card = 8 := by
    have p : outsideShort G U x ≤ ∑ y ∈ U, outsideShort G U y :=
      single_le_sum (f := outsideShort G U) (fun _ _ => Nat.zero_le _) hx
    have hi := outside_four G deg K hx
    have sp := split_degree G U x
    have lo := inner_eight G K hx
    have c := deg x
    by_contra ne
    have safe : Safe G (N G x ∩ U) := neighbourhood G inter_subset_left
    have r := nine_cost G hn bad deg K inter_subset_right safe (by omega)
    have rest := sum_le_sum (s := U.erase x) (fun y hy => cost y (mem_of_mem_erase hy))
    rw [sum_const,smul_eq_mul,card_erase_of_mem hx] at rest
    rw [← add_sum_erase U (fun y => burden G U (N G y ∩ U)) hx] at beq
    omega
  have two := small_two E G sub no minimal inc reg
  have many (x : Fin n) (hx : x ∈ U) := rich G hn bad deg K size' reg two hx
  have pair := sum_le_sum (s := Uᶜ) (fun z _ => weak_column G common many z)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,card_compl,
    Fintype.card_fin,sum_comm (s := Uᶜ) (t := U)] at pair
  have pay := weighted_cut G (U := U) (f := fun x => 2 - burden G U (N G x ∩ U))
    (fun x hx => by have := outside_four G deg K hx; omega)
  have vals := sum_congr (s₁ := U) rfl (fun x hx =>
    Nat.sub_add_cancel (cost x hx))
  rw [sum_add_distrib,sum_const,smul_eq_mul] at vals
  omega

end E151Next.Outside.Repeats61
#print axioms E151Next.Outside.Repeats61.minimal_nineteen61
