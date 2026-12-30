import High13Swap24Pay
import High13StrongColumn

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


private lemma near_overflow24 (D : Data G U) {u : Fin n} (hd : (N G u).card = 11) :
    linkSum G u + 2 * shortfall G u + 7 * (links G U u).card + triangleLoss G U u +
      (∑ y ∈ outer G u, (c G u y + ((N G u).filter (Bare G y)).card - 4)) ≤
        71 + (singles G u).card + 4 * (63 - n) := by
  have h1 := near_overflow G (d := 11) D.fail D.diam hd
    (fun _ hx => weak_price_column G (d := 11) D.fail hd hx)
  have h2 := outside_walks G u
  have h3 := bare_identity G u
  have h4 := triangle_loss_eq G D.core u
  have sz : (outer G u).card + (N G u).card + 1 = n := by
    have := outside_size G u (mem_univ u)
    rw [card_univ,Fintype.card_fin] at this
    exact this
  have hi : (∑ x ∈ N G u, (N G x).card) + shortfall G u = 132 := by
    unfold shortfall
    rw [← sum_add_distrib]
    trans ∑ _x ∈ N G u, (12 : ℕ)
    · exact sum_congr rfl fun x _ => Nat.add_sub_of_le (Nat.lt_succ_iff.mp (D.degree x))
    simp [hd]
  omega

set_option maxHeartbeats 1500000 in
private lemma balance24 (D : Data G U) {u : Fin n} (hu : u ∈ U) :
    2 * (linkSum G u + inflow G U u) + penalty G U u +
      (if (N G u).card = 11 then
        2 * (∑ y ∈ outer G u, (c G u y + ((N G u).filter (Bare G y)).card - 4)) else 0) ≤
      48 + 8 * (63 - n) + 2 * outflow G U u := by
  by_cases hd : (N G u).card = 11
  · have splitDef : outerDef G U u + insideDef G U u = shortfall G u :=
      sum_sdiff (links_sub G U u)
    have aux := low_charge G (U := U) u
    obtain ⟨i1,i2⟩ := incoming G D u
    have h8 := D.core.eight u hu
    have hk := card_le_card (links_sub G U u)
    have ho := high_out G D hd (by decide)
    have ex := exceptional_general G (d := 11) D.fail u hd
    have need := near_overflow24 G D hd
    simp only [penalty,hd,le_refl,if_true,show ¬ (11:ℕ) = 12 by decide,if_false]
    omega
  rw [if_neg hd,add_zero]
  exact balance G D hu


theorem overflow_cost24 (D : Data G U) (hn : n = 61)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u) :
    (∑ u ∈ U, extraCost G U u) + 2 * (∑ u ∈ U, ((links G U u).card - 8)) +
      2 * (∑ z ∈ Uᶜ, contacts G U z) ≤ 16 * U.card := by
  have total : (∑ u ∈ U, inflow G U u) = ∑ u ∈ U, outflow G U u := by
    unfold inflow outflow
    rw [sum_comm]
  have h := sum_le_sum (s := U) (fun u hu => balance24 G D hu)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,total] at h
  rw [show 63 - n = 2 by omega] at h
  unfold extraCost extra
  rw [sum_add_distrib,cost_sum]
  omega

lemma cross_diff (U : Finset (Fin n)) :
    (∑ z ∈ Uᶜ, (contacts G U z - cross G U z)) + (∑ z ∈ Uᶜ, cross G U z) =
      ∑ z ∈ Uᶜ, contacts G U z := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  apply Nat.sub_add_cancel
  unfold cross contacts
  rw [card_filter]
  apply sum_le_sum
  intro u hu
  split
  next non =>
    apply card_pos.mpr
    by_contra none
    exact non ⟨(memN G).mp (mem_inter.mp hu).1,
      fun y zy uy => none ⟨y,mem_filter.mpr ⟨(memN G).mpr uy,zy⟩⟩⟩
  exact Nat.zero_le _

set_option maxHeartbeats 1200000 in
theorem budget24 (D : Data G U) (hn : n = 61) (hm : U.card = 24)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u) :
    (∑ z ∈ Uᶜ, rate61 G z * (N G z ∩ U).card) +
    (∑ z ∈ Uᶜ, ∑ u ∈ active G U z, alpha61 G U u) +
    4 * (∑ z ∈ Uᶜ, spill G U z) + (∑ z ∈ Uᶜ, tariffPlus G U z) +
    4 * (∑ z ∈ Uᶜ, (contacts G U z - cross G U z)) +
    16 * (∑ u ∈ U, outsideShort G U u) ≤
      32 * U.card + 4 * (∑ z ∈ Uᶜ, (active G U z).card) := by
  have h := sum_le_sum (s := U) (fun _ hu => cost24 G D hn hm hu)
  have b := overflow_cost24 G D hn lower
  have a := active_mass24 G D
  have t := cross_tax24 G D hn hm
  have s := rate_sum61 G U
  have i := cut_incoming G U
  have dc := cross_diff G U
  unfold spend24 at h
  simp only [sum_add_distrib,← mul_sum] at h
  rw [spill_eq]
  omega

theorem upper23_61 (D : Data G U) (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (hn : n = 61) : U.card ≤ 23 := by
  have init : 24 * U.card ≤ ∑ u ∈ U, linkSum G u := by omega
  have up := upper24_61 G D init hn
  by_contra! big
  have hm : U.card = 24 := by omega
  have a := sum_le_sum (s := Uᶜ) fun _ hz => strong_col G D init hn (mem_compl.mp hz)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at a
  have b := budget24 G D hn hm lower
  have t := cut_eq G (fun x => Nat.le_of_lt_succ (D.degree x)) D.core
  have z : (Uᶜ).card + U.card = n := by simp
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.upper23_61
