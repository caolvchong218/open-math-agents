import High14LowerColumnFour
namespace E151Next.Frontier14.Slope.Patch.Narrow
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside E151Next.Outside.Joint
open E151Next.Outside.Counting E151Next.Outside.Labels
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}



/-- A single deficient vertex saves more than the remaining slack
in the second weighting.  The factor 80 applies to both kinds of
vertex, whether or not it is incident with the matching. -/
private lemma sharp_local (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 21)
    {u : Fin n} (hu : u ∈ U) (hi : 12 ≤ (N G u).card)
    (ki : (N G u ∩ U).card = 8 + bareCore G U u) (li : (links G U u).card = 8) :
    3 * (2 * gross G U u + 2 * (received G U u).card + 5 * cross G Uᶜ u + bonus G U u +
      veil G U u + invoice G U u + (∑ z ∈ Uᶜ, toll G U u z)) +
      2 * (∑ z ∈ N G u ∩ Uᶜ, sideCost G U z * bareCore G U u) +
      veil G U u + 4 * bareCore G U u + 80 * (13 - (N G u).card) ≤
    3 * (68 + 4 * ((N G u ∩ U).card * (13 - (N G u).card)) + 2 * (sends G U u).card +
      revenue G U u + 6 * short14 G U u + 3 * bareCore G U u) +
      4 * ((N G u ∩ Uᶜ).card * bareCore G U u) + 4 * square14 G U u := by
  have rev := Clear.six_revenue G D hn (by omega) hu
  have h := high_budget75 G D hu hi
  have st := starts_le G D u
  have rin := Slope.received_le G D u
  have d := D.degree u
  have g := gap_card G U u
  have cap := match_cap G D hn hm.le hu
  have sl := split_degree G U u
  have tl : (∑ z ∈ Uᶜ, toll G U u z) = 0 := by simp [toll,li]
  rw [li] at st
  unfold veil Clear.shadow invoice square14 short14
  rw [if_pos (by omega : 11 ≤ (N G u).card),ki,tl]
  by_cases zero : bareCore G U u = 0
  · simp only [zero,zero_mul,mul_zero,sum_const_zero] at rin ⊢
    interval_cases (N G u).card <;> norm_num <;> omega
  have b1 : bareCore G U u = 1 := by omega
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < bareCore G U u by omega)
  obtain ⟨vm,br⟩ := mem_filter.mp hv
  have vu := (mem_inter.mp vm).2
  have side := (partner_cost G D hn hm hu vu br).2
  have pv := (partner_inner G D hn hm.le vu hu (bare_reverse G br)).2.2
  have deposit : 1 ≤ ∑ x ∈ N G u ∩ U, short14 G U x :=
    pv.trans (single_le_sum (f := short14 G U) (fun _ _ => Nat.zero_le _) vm)
  simp only [b1,one_mul,mul_one] at rin ⊢
  have ge : gap G U u = 1 := by omega
  rw [ge]
  by_cases full : (N G u).card = 13
  · have a := card_le_card (received_sub G U u)
    have f := active_empty (U := U) G D full
    rw [if_pos full] at side
    have len : (N G u ∩ Uᶜ).card = 4 := by omega
    rw [full,len]
    norm_num
    omega
  rw [if_neg full] at side
  have len : (N G u ∩ Uᶜ).card = 3 := by omega
  rw [show (N G u).card = 12 by omega,len]
  norm_num
  omega

private lemma sharper (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 21)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (reg : ∀ u ∈ U, (N G u ∩ U).card = 8 + bareCore G U u ∧ (links G U u).card = 8)
    (defi : (∑ u ∈ U, (13 - (N G u).card)) ≤ 1) :
    3 * (2 * (∑ z ∈ Uᶜ, (2*((13 - (N G z).card)*(N G z ∩ U).card) +
      spill G U z + contacts G U z)) + 7 * (∑ z ∈ Uᶜ, cross G U z) +
      (∑ u ∈ U, veil G U u) +
      (∑ z ∈ Uᶜ, (2*duty G U z + sideCost G U z * rough G U z)) +
      (∑ u ∈ U, ∑ z ∈ Uᶜ, toll G U u z)) +
      2 * (∑ z ∈ Uᶜ, sideCost G U z * rough G U z) +
      (∑ u ∈ U, veil G U u) + 4 * (∑ u ∈ U, bareCore G U u) +
      80 * (∑ u ∈ U, (13 - (N G u).card)) ≤
    3 * (20 * U.card + 2 * (∑ z ∈ Uᶜ, (received G U z).card) +
      6 * (∑ u ∈ U, short14 G U u) + 3 * (∑ u ∈ U, bareCore G U u)) +
      4 * (∑ z ∈ Uᶜ, rough G U z) + 4 * (∑ u ∈ U, square14 G U u) := by
  have dh (u : Fin n) (hu : u ∈ U) : 12 ≤ (N G u).card := by
    have a : 13 - (N G u).card ≤ ∑ v ∈ U, (13 - (N G v).card) :=
      single_le_sum (f := fun v => 13 - (N G v).card) (fun _ _ => Nat.zero_le _) hu
    omega
  have hi := sum_le_sum (s := U) (fun u hu => sharp_local G D hn hm hu (dh u hu)
    (reg u hu).1 (reg u hu).2)
  unfold gross at hi
  have inv := flip_invoice G U
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at hi inv ⊢
  have sf := sf_flip14 G U
  have rev := bonus_sum G U
  have cross := cross_flip14 G U
  have spill := spill_eq G U
  have inc := income_balance75 G U
  have eq : (∑ z ∈ Uᶜ, (13 - (N G z).card)*(N G z ∩ U).card) =
      ∑ z ∈ Uᶜ, (N G z ∩ U).card*(13 - (N G z).card) :=
    sum_congr rfl (fun z _ => Nat.mul_comm _ _)
  have inv2 : (∑ z ∈ Uᶜ, sideCost G U z * rough G U z) =
      ∑ u ∈ U, ∑ z ∈ N G u ∩ Uᶜ, sideCost G U z * bareCore G U u := by
    unfold rough
    simp only [mul_sum]
    rw [reverse_edges G Uᶜ U (fun z u => sideCost G U z * bareCore G U u)]
  have r : (∑ z ∈ Uᶜ, rough G U z) = ∑ u ∈ U, (N G u ∩ Uᶜ).card * bareCore G U u := by
    unfold rough
    rw [reverse_edges G Uᶜ U (fun _ u => bareCore G U u)]
    simp only [sum_const,smul_eq_mul]
  rw [inv2,r]
  omega

set_option maxHeartbeats 800000 in
theorem profile_full (D : Frontier14.Data G U) (hn : n = 74)
    (hm : U.card = 21)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u)
    (W : NearFlow.Witness22 G U) :
    (∑ u ∈ U, short14 G U u) = 4 ∧
      ∀ u ∈ U, (N G u).card = 13 ∧ (N G u ∩ U).card = 8 + bareCore G U u ∧
        (links G U u).card = 8 := by
  obtain ⟨four,_,reg,defi⟩ := profile21 G D hn hm lower point W
  have budget := sharper G D hn hm lower reg defi
  have eqd := sum_congr (s₁ := U) (f := fun x => short14 G U x)
    (g := fun x => bareCore G U x + (13-(N G x).card)) rfl (by
      intro x hx
      have := outside_five G (fun x => Nat.le_of_lt_succ (D.degree x)) D.core hx
      have := split_degree G U x
      have := D.degree x
      have := (reg x hx).1
      omega)
  rw [sum_add_distrib,four] at eqd
  have walk := walk14 G D
  have cut := cut_short14 G D
  have size : (Uᶜ).card = 53 := by
    have h : (Uᶜ).card + U.card = n := by simp
    omega
  have loss := shadow_fine G D
  have inc := sum_le_sum (s := Uᶜ) (fun z _ => card_le_card (received_sub G U z))
  have cols := sum_le_sum (s := Uᶜ) (fun z hz => slender G D hn hm W (mem_compl.mp hz))
  have eq : (∑ z ∈ Uᶜ, ∑ u ∈ U, toll G U u z) = ∑ u ∈ U, ∑ z ∈ Uᶜ, toll G U u z := sum_comm
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,eq,hm,size] at cols budget cut
  simp only [hm,size] at walk
  have ps : (∑ u ∈ U, short14 G U u) = 4 := by omega
  refine ⟨ps,?_⟩
  intro u hu
  have a : 13 - (N G u).card ≤ ∑ v ∈ U, (13 - (N G v).card) :=
    single_le_sum (f := fun v => 13 - (N G v).card) (fun _ _ => Nat.zero_le _) hu
  have := D.degree u
  exact ⟨by omega,reg u hu⟩

end E151Next.Frontier14.Slope.Patch.Narrow
#print axioms E151Next.Frontier14.Slope.Patch.Narrow.profile_full
