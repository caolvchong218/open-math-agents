import High14LowerFine
namespace E151Next.Frontier14.Slope.Patch
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside E151Next.Outside.Joint
open E151Next.Outside.Counting E151Next.Outside.Labels
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

lemma deposit_pair (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 21)
    {u v : Fin n} (hu : u ∈ U) (hv : v ∈ U) (br : Bare G u v) :
    (∑ x ∈ U, bareCore G U x) ≤ 3 + rough G U u + rough G U v := by
  let A := N G u ∩ U
  let B := N G v ∩ U
  have sub : A ∪ B ⊆ U := union_subset inter_subset_right inter_subset_right
  have dis : Disjoint A B := Finset.disjoint_left.mpr fun w wa wb =>
    br.2 w ((memN G).mp (mem_inter.mp wa).1) ((memN G).mp (mem_inter.mp wb).1)
  have c : A.card = 9 := (partner_inner G D hn hm.le hu hv br).1
  have d : B.card = 9 := (partner_inner G D hn hm.le hv hu (bare_reverse G br)).1
  have l := sum_le_sum (s := U \ (A ∪ B)) (f := bareCore G U) (g := fun _ => (1:ℕ))
    fun _ h => match_cap G D hn hm.le (mem_sdiff.mp h).1
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub,card_union_of_disjoint dis,hm,c,d] at l
  have eq := sum_sdiff (f := bareCore G U) sub
  rw [sum_union dis] at eq
  change _ ≤ 3 + (∑ x ∈ A, bareCore G U x) + ∑ x ∈ B, bareCore G U x
  omega

/-- Each matched pair has disjoint neighbourhoods covering eighteen
vertices. The combined number of bare neighbours therefore grows
quadratically in the number of matched vertices. -/
lemma deposits (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 21) :
    3 * (∑ x ∈ U, bareCore G U x) ≤
      10 + (∑ x ∈ U, bareCore G U x * rough G U x) := by
  let T (x : Fin n) := (N G x ∩ U).filter (Bare G x)
  let B := ∑ x ∈ U, bareCore G U x
  have eq (x : Fin n) : (T x).card = bareCore G U x := rfl
  have both (x : Fin n) (hx : x ∈ U) :
      bareCore G U x * B ≤ 3 * bareCore G U x + bareCore G U x * rough G U x +
        ∑ y ∈ T x, rough G U y := by
    have total := sum_le_sum (s := T x) (f := fun _ => B)
      (g := fun y => 3 + rough G U x + rough G U y) fun _ m =>
      deposit_pair G D hn hm hx (mem_inter.mp (mem_filter.mp m).1).2 (mem_filter.mp m).2
    rw [sum_const,smul_eq_mul,sum_add_distrib,sum_const,smul_eq_mul,eq,
      Nat.mul_add,Nat.mul_comm _ 3] at total
    exact total
  have flip : (∑ x ∈ U, ∑ y ∈ T x, rough G U y) =
      ∑ x ∈ U, bareCore G U x * rough G U x := by
    unfold T
    simp only [sum_filter]
    rw [reverse_edges G U U (fun x y => if Bare G x y then rough G U y else 0)]
    apply sum_congr rfl
    intro x _
    have sy (y : Fin n) : Bare G y x ↔ Bare G x y :=
      ⟨fun b => bare_reverse G b,fun b => bare_reverse G b⟩
    simp only [sy,← sum_filter,sum_const,smul_eq_mul,bareCore]
  have total := sum_le_sum both
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← mul_sum,flip] at total
  change B * B ≤ 3 * B + _ + _ at total
  change 3 * B ≤ _
  by_cases low : B ≤ 4 <;> nlinarith

private lemma plain_payment (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card ≤ 22)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) {u : Fin n} (hu : u ∈ U) (b0 : bareCore G U u = 0) :
    2 * gross G U u + 2 * (received G U u).card + 5 * cross G Uᶜ u + bonus G U u +
      5 * Clear.shadow G U u ≤
      68 + 4 * ((N G u ∩ U).card * (13 - (N G u).card)) + 2 * (sends G U u).card + revenue G U u := by
  have rin := Slope.received_le G D u
  rw [b0,zero_mul] at rin
  rw [Nat.eq_zero_of_le_zero rin]
  have rev := Clear.six_revenue G D hn hm hu
  unfold Clear.shadow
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


lemma covered_payment (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 21)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) {u : Fin n} (hu : u ∈ U) :
    2 * gross G U u + 2 * (received G U u).card + 5 * cross G Uᶜ u + bonus G U u +
      veil G U u + invoice G U u + bareCore G U u * rough G U u ≤
      68 + 4 * ((N G u ∩ U).card * (13 - (N G u).card)) + 2 * (sends G U u).card +
      revenue G U u + 6 * short14 G U u + 3 * bareCore G U u := by
  by_cases z : bareCore G U u = 0
  · have h := plain_payment G D hn (by omega) point hu z
    have : invoice G U u = 0 := by simp [invoice,z]
    have p := (nine_profile G D hn hm.le hu).2.1
    have le : veil G U u ≤ 5*Clear.shadow G U u := by
      rw [Nat.mul_comm 5]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [z,zero_mul]
    omega
  have b1 : bareCore G U u = 1 := by
    have := match_cap G D hn hm.le hu
    omega
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < bareCore G U u by omega)
  obtain ⟨vm,br⟩ := mem_filter.mp hv
  have vu := (mem_inter.mp vm).2
  obtain ⟨ku,lu,pu⟩ := partner_inner G D hn hm.le hu vu br
  obtain ⟨hi,side⟩ := partner_cost G D hn hm hu vu br
  have pv := (partner_inner G D hn hm.le vu hu (bare_reverse G br)).2.2
  have deposit : 1 ≤ ∑ x ∈ N G u ∩ U, short14 G U x :=
    pv.trans (single_le_sum (f := short14 G U) (fun _ _ => Nat.zero_le _) vm)
  have rebate : rough G U u ≤ ∑ x ∈ N G u ∩ U, short14 G U x := by
    apply sum_le_sum
    intro x xm
    have xu := (mem_inter.mp xm).2
    by_cases x0 : bareCore G U x = 0
    · omega
    obtain ⟨y,ym⟩ := card_pos.mp (show 0 < bareCore G U x by omega)
    have cap := match_cap G D hn hm.le xu
    have small := (partner_inner G D hn hm.le xu (mem_inter.mp (mem_filter.mp ym).1).2
      (mem_filter.mp ym).2).2.2
    omega
  have rin := Slope.received_le G D u
  have rev := Clear.six_revenue G D hn (by omega) hu
  have h := high_budget75 G D hu hi
  have g := gap_card G U u
  have st := starts_le G D u
  have d := D.degree u
  rw [lu] at st
  rw [b1] at rin
  unfold veil Clear.shadow invoice
  rw [if_pos (by omega : 11 ≤ (N G u).card),ku,b1]
  simp only [mul_one,one_mul]
  have ge : gap G U u = 1 := by omega
  rw [ge]
  by_cases full : (N G u).card = 13
  · have a := card_le_card (received_sub G U u)
    have f := active_empty (U := U) G D full
    rw [if_pos full] at side
    omega
  rw [if_neg full] at side
  omega

theorem covered_cash (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 21)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) :
    2 * (∑ z ∈ Uᶜ, (2*((13 - (N G z).card)*(N G z ∩ U).card) +
      spill G U z + contacts G U z)) + 7 * (∑ z ∈ Uᶜ, cross G U z) +
      (∑ u ∈ U, veil G U u) +
      (∑ z ∈ Uᶜ, (2*duty G U z + sideCost G U z * rough G U z)) ≤
      20 * U.card + 2 * (∑ z ∈ Uᶜ, (received G U z).card) +
      6 * (∑ u ∈ U, short14 G U u) + 10 := by
  have hi := sum_le_sum (s := U) fun _ hu => covered_payment G D hn hm point hu
  unfold gross at hi
  have inv := flip_invoice G U
  have dep := deposits G D hn hm
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at hi inv ⊢
  have sf := sf_flip14 G U
  have rev := bonus_sum G U
  have cross := cross_flip14 G U
  have spill := spill_eq G U
  have inc := income_balance75 G U
  have eq : (∑ z ∈ Uᶜ, (13 - (N G z).card)*(N G z ∩ U).card) =
      ∑ z ∈ Uᶜ, (N G z ∩ U).card*(13 - (N G z).card) :=
    sum_congr rfl (fun z _ => Nat.mul_comm _ _)
  omega






end E151Next.Frontier14.Slope.Patch
#print axioms E151Next.Frontier14.Slope.Patch.covered_cash
