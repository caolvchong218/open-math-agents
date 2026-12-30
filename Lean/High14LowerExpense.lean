import High14Upper74Pay26
import High14LowerCharge
namespace E151Next.Frontier14.Slope.Clear
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Joint

open E151Next.Outside.Labels
lemma six_revenue (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card ≤ 22)
    {u : Fin n} (hu : u ∈ U) : 6 * cross G Uᶜ u ≤ revenue G U u := by
  let H := (N G u ∩ U).filter fun x => 12 ≤ (N G x).card
  let L := (N G u ∩ U).filter fun x => ¬12 ≤ (N G x).card
  have part : H.card + L.card = (N G u ∩ U).card :=
    card_filter_add_card_filter_not (fun x => 12 ≤ (N G x).card)
  have small : L.card ≤ 2 := by
    by_contra! big
    obtain ⟨A,al,size⟩ := exists_subset_card_eq (show 3 ≤ L.card from big)
    have cap := Sharp.eight_cost14 G D hu (al.trans (filter_subset _ _)) (by omega)
    have low (v : Fin n) (hv : v ∈ A) : 2 ≤ short14 G U v := by
      obtain ⟨vm,vlo⟩ := mem_filter.mp (al hv)
      have e := inner_eight G D.core (mem_inter.mp vm).2
      have d := split_degree G U v
      unfold short14
      omega
    have tot := sum_le_sum low
    rw [sum_const,smul_eq_mul,size] at tot
    omega
  have k := inner_eight G D.core hu
  have six : 6 ≤ H.card := by omega
  unfold revenue
  rw [← sum_filter,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul six (cross_bound75 G D hu)


private def masked (U : Finset (Fin n)) (h u : Fin n) : Prop :=
  ¬ (11 ≤ (N G u).card ∧ h ∈ links G U u)

noncomputable def shadow (U : Finset (Fin n)) (u : Fin n) :=
  if 11 ≤ (N G u).card then gap G U u else (N G u ∩ U).card

private lemma shadow_eq (U : Finset (Fin n)) (u : Fin n) :
    ∑ h ∈ N G u ∩ U, (if masked G U h u then 1 else 0) = shadow G U u := by
  rw [← card_filter]
  unfold masked shadow
  split
  next high =>
    unfold gap
    congr 1
    ext x
    simp [high]
  next low =>
    simp [low]

/-- Raw single paths that bypass the active-row count are charged to
the source and its intermediary. Each intermediary has at most five
neighbours outside the support. -/
lemma shadow_bound (D : Data G U) :
    (∑ z ∈ Uᶜ, singlesAt G U U z) ≤
      (∑ z ∈ Uᶜ, (active G U z).card) + 5*(∑ u ∈ U, shadow G U u) := by
  let X := fun h => (N G h ∩ U).filter (fun u => masked G U h u)
  have point (z : Fin n) :
      singlesAt G U U z ≤ (active G U z).card + ∑ h ∈ N G z ∩ U, (X h).card := by
    have inc : pool G U U z ⊆ active G U z ∪ (N G z ∩ U).biUnion X := by
      intro u hu
      obtain ⟨h,hn,us⟩ := mem_biUnion.mp hu
      obtain ⟨m,eq⟩ := mem_filter.mp us
      by_cases hit : 11 ≤ (N G u).card ∧ h ∈ links G U u
      · exact mem_union_left _ (mem_filter.mpr ⟨m,hit.1,h,hit.2,eq⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨h,hn,mem_filter.mpr
        ⟨mem_inter.mpr ⟨(memN G).mpr (slot_adj G us).symm,(mem_sdiff.mp m).1⟩,hit⟩⟩)
    change (∑ h ∈ N G z ∩ U, ((U \ N G z).filter
      (fun u => (N G z).filter (G.Adj u) = {h})).card) ≤ _
    rw [← pool_card]
    exact (card_le_card inc).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have all := sum_le_sum (s := Uᶜ) (fun z _ => point z)
  rw [sum_add_distrib,reverse_edges G Uᶜ U (fun _ h => (X h).card)] at all
  have count : (∑ h ∈ U, (X h).card) = ∑ u ∈ U, shadow G U u := by
    unfold X
    simp only [card_filter]
    rw [reverse_edges G U U (fun h u => if masked G U h u then 1 else 0)]
    exact sum_congr rfl fun u _ => shadow_eq G U u
  rw [← count,mul_sum]
  refine all.trans (Nat.add_le_add_left (sum_le_sum ?_) _)
  intro h hh
  rw [sum_const,smul_eq_mul]
  have := outside_five G (fun u => Nat.le_of_lt_succ (D.degree u)) D.core hh
  exact Nat.mul_le_mul_right _ (by omega)


private lemma payment (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card ≤ 22)
    (J : Clear G U) (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) {u : Fin n} (hu : u ∈ U) :
    2 * gross G U u + 2 * (received G U u).card + 5 * cross G Uᶜ u + bonus G U u +
      5 * shadow G U u ≤
      68 + 4 * ((N G u ∩ U).card * (13 - (N G u).card)) + 2 * (sends G U u).card + revenue G U u := by
  have rin := Slope.received_le G D u
  rw [zero G J hu,zero_mul] at rin
  rw [Nat.eq_zero_of_le_zero rin]
  have rev := six_revenue G D hn hm hu
  unfold shadow
  by_cases hi : 12 ≤ (N G u).card
  · have h := high_budget75 G D hu hi
    rw [if_pos (by omega : 11 ≤ (N G u).card)]
    omega
  have b : bonus G U u = 0 := by unfold bonus; rw [if_neg hi]
  have h := low_budget G D point hu
  have k := inner_eight G D.core hu
  have l := D.core.eight u hu
  have g := gap_card G U u
  have sub := card_le_card (show N G u ∩ U ⊆ N G u from inter_subset_left)
  have dlow : 8 ≤ (N G u).card := k.trans sub
  have dup : (N G u).card ≤ 11 := by omega
  interval_cases (N G u).card <;> norm_num at * <;> omega

theorem cash (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card ≤ 22) (J : Clear G U)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) :
    2 * (∑ z ∈ Uᶜ, (2*((13 - (N G z).card)*(N G z ∩ U).card) +
      spill G U z + contacts G U z)) + 7 * (∑ z ∈ Uᶜ, cross G U z) +
      5 * (∑ u ∈ U, shadow G U u) ≤
      20 * U.card + 2 * (∑ z ∈ Uᶜ, (received G U z).card) := by
  have hi := sum_le_sum (s := U) fun _ hu => payment G D hn (by omega) J point hu
  unfold gross at hi
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at hi ⊢
  have sf := sf_flip14 G U
  have rev := bonus_sum G U
  have cross := cross_flip14 G U
  have spill := spill_eq G U
  have inc := income_balance75 G U
  have eq : (∑ z ∈ Uᶜ, (13 - (N G z).card)*(N G z ∩ U).card) =
      ∑ z ∈ Uᶜ, (N G z ∩ U).card*(13 - (N G z).card) :=
    sum_congr rfl (fun z _ => Nat.mul_comm _ _)
  omega



/-- For supports of size 21 or 22 the obstruction must contain an
internal edge lying in no triangle of the ambient graph. -/
theorem obstruction (D : Frontier14.Data G U) (hn : n = 74)
    (hm : U.card = 21 ∨ U.card = 22)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) :
    ¬ Clear G U := by
  intro J
  have budget := cash G D hn (by omega) J lower point
  have walk := walk14 G D
  have cut := cut_short14 G D
  have size : (Uᶜ).card + U.card = 74 := by simp [hn]
  have loss := shadow_bound G D
  have inc := sum_le_sum (s := Uᶜ) (fun z _ => card_le_card (received_sub G U z))
  have cols := sum_le_sum (s := Uᶜ) (fun z hz =>
    charge21 G D J (by omega) (mem_compl.mp hz))
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at cols budget
  rcases hm with m|m <;> rw [m] at walk <;> omega

end E151Next.Frontier14.Slope.Clear
#print axioms E151Next.Frontier14.Slope.Clear.shadow_bound
#print axioms E151Next.Frontier14.Slope.Clear.cash
#print axioms E151Next.Frontier14.Slope.Clear.obstruction
