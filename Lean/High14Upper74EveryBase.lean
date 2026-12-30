import High14Upper74PatchPay
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Labels E151Next.Outside.Joint E151Next.Outside.Global
namespace Every
variable {u z : Fin n}

noncomputable def fee (U : Finset (Fin n)) (u : Fin n) :=
  if bareCore G U u = 0 then 0 else
  if 2 ≤ bareCore G U u ∧ 4 ≤ ∑ x ∈ N G u ∩ U, short14 G U x then 6 else 4

noncomputable def toll (U : Finset (Fin n)) (z : Fin n) :=
  if (N G z ∩ U).card ≤ 1 then 0 else
    if (N G z ∩ U).card = 2 ∧ (N G z).card = 13 then 10 else 12

noncomputable def levy (U : Finset (Fin n)) (z : Fin n) :=
  ∑ v ∈ N G z ∩ U, if 2 ≤ bareCore G U v then toll G U z else 0

noncomputable def weight (U : Finset (Fin n)) (z : Fin n) :=
  24 * ((N G z ∩ U).card * (13 - (N G z).card)) +
  (12 * spill G U z + 60 * cross G U z + 12 * (contacts G U z - cross G U z) +
    (∑ u ∈ received G U z, fee G U u) + levy G U z)

noncomputable def taxes (U : Finset (Fin n)) (u : Fin n) :=
  ∑ z ∈ N G u ∩ Uᶜ, if 2 ≤ bareCore G U u then toll G U z else 0

lemma marked_le (D : Frontier14.Data G U) (hu : u ∈ U) :
    bareCore G U u ≤ short14 G U u := by
  have b := bare_gap G U u
  have a := gap_card G U u
  have e := D.core.eight u hu
  have d := D.degree u
  have k := split_degree G U u
  unfold short14
  omega

lemma span (D : Frontier14.Data G U) (hu : u ∈ U) :
    10 * (∑ z ∈ Uᶜ, c G u z) + 10 * (∑ x ∈ N G u ∩ U, short14 G U x) + taxes G U u ≤
      50 * (N G u ∩ U).card + 120 * (N G u ∩ Uᶜ).card := by
  rw [csum]
  let f (x : Fin n) := ((Uᶜ).filter (G.Adj x)).card
  have eq (x : Fin n) : f x = (N G x ∩ Uᶜ).card := by
    unfold f
    apply congrArg Finset.card
    ext v
    simp [memN,and_comm]
  have core (x : Fin n) (hx : x ∈ N G u ∩ U) : f x + short14 G U x = 5 := by
    rw [eq,add_comm]
    exact outside_five G (fun y => Nat.le_of_lt_succ (D.degree y)) D.core (mem_inter.mp hx).2
  have outer (x : Fin n) (hx : x ∈ N G u ∩ Uᶜ) :
      10 * f x + (if 2 ≤ bareCore G U u then toll G U x else 0) ≤ 120 := by
    have ux := (memN G).mp (mem_inter.mp hx).1
    have one := card_pos.mpr (show (N G x ∩ U).Nonempty from
      ⟨u,mem_inter.mpr ⟨(memN G).mpr ux.symm,hu⟩⟩)
    have d := D.degree x
    have k := split_degree G U x
    rw [eq]
    unfold toll
    split_ifs <;> omega
  have first := sum_congr rfl core
  have second := sum_le_sum outer
  rw [sum_add_distrib,sum_const,smul_eq_mul] at first second
  rw [← mul_sum] at second
  have part : (∑ x ∈ N G u ∩ U, f x) + (∑ x ∈ N G u ∩ Uᶜ, f x) = ∑ x ∈ N G u, f x := by
    have eq : N G u ∩ Uᶜ = N G u \ U := by ext x; simp
    rw [eq]
    exact sum_inter_add_sum_sdiff (N G u) U f
  unfold taxes
  change 10 * (∑ x ∈ N G u, f x) + _ + _ ≤ _
  omega


lemma price (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card ≤ 24) (hu : u ∈ U)
    (hd : (N G u).card = 13) (big : bareCore G U u = 2) :
    (sends G U u).card * fee G U u + taxes G U u ≤ 62 := by
  have ub := span G D hu
  have lb := exterior_lower G D hu
  have a := Patch.weight G D hu
  have k := ten G D hn (by omega) hu
  have eight := D.core.eight u hu
  have low := bare_gap G U u
  have gap := gap_card G U u
  have split := split_degree G U u
  have sz : (Uᶜ).card + U.card = n := by simp
  have bound := send_cap74 G D u
  rw [hd] at lb bound
  unfold fee
  split_ifs <;> omega

lemma charge (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card ≤ 24) (hu : u ∈ U) :
    (sends G U u).card * fee G U u + taxes G U u ≤
      if bareCore G U u = 0 then 0 else
      if bareCore G U u = 1 then (sends G U u).card * 4 else
      if (N G u).card = 13 then 62 else
        (sends G U u).card * 6 + (N G u ∩ Uᶜ).card * 12 := by
  have k := ten G D hn (by omega) hu
  have eight := D.core.eight u hu
  have low := bare_gap G U u
  have gap := gap_card G U u
  by_cases zero : bareCore G U u = 0
  · simp [fee,taxes,zero]
  by_cases one : bareCore G U u = 1
  · simp [fee,taxes,one]
  rw [if_neg zero,if_neg one]
  split
  · next hd => exact price G D hn hm hu hd (by omega)
  apply Nat.add_le_add (Nat.mul_le_mul_left _ (show fee G U u ≤ 6 by unfold fee; split_ifs <;> omega))
  have h := sum_le_sum (s := N G u ∩ Uᶜ)
    (f := fun z => if 2 ≤ bareCore G U u then toll G U z else 0)
    (g := fun _ => 12) (by intro _ _; unfold toll; split_ifs <;> omega)
  rw [sum_const,smul_eq_mul] at h
  exact h


abbrev Regular (U : Finset (Fin n)) (u : Fin n) : Prop :=
  (N G u).card = 13 ∧ (links G U u).card = 8 ∧ bareCore G U u ≤ 1 ∧
    (N G u ∩ U).card = 8 + bareCore G U u ∧
    (bareCore G U u = 1 → (sends G U u).card = 8)

open Trim

set_option maxHeartbeats 4000000 in
private lemma arith (d l k r b g m i o x y w j f : ℕ)
    (h8 : 8 ≤ l) (hl : l + g = k) (hb : b ≤ g) (hd : r + k = d) (maxi : d < 14)
    (ten : k ≤ 10 ∧ (d ≤ 11 → k ≤ 9))
    (o1 : o ≤ l * (14 - d)) (o2 : d < 11 → o = 0)
    (i1 : i ≤ b * (14 - d)) (i2 : d = 13 → i = 0) (i3 : d = 12 → i ≤ 2)
    (rev : 36*x ≤ 6*y+15*j) (small : d < 12 → w = 0)
    (fee : f ≤ if b = 0 then 0 else if b = 1 then o*4 else if d = 13 then 62 else o*6+r*12)
    (low : 4*74 + m + 2*d^2 ≤ 56*d - 16)
    (eleven : d = 11 → 4*74 + m + 3*(l-8) ≤ 340 + o)
    (high : 12 ≤ d → 2*(4*74 + m + 8*(l-8) + 7*g + b) + w ≤ 2*(330 + o)) :
    12*m + 12*i + 64*(5-r) + f + 36*x + 6*w + 15*(k*(if d = 11 ∧ k = 8 then 1 else 0)) +
      (if d = 13 ∧ l = 8 ∧ b ≤ 1 ∧ k = 8+b ∧ (b = 1 → o = 8) then 0 else 1) ≤
      408 + 12*(l-8) + 24*(k*(13-d)) + 12*o + 6*y + 15*j := by
  have hmin : 8 ≤ d := by omega
  have hmax : b ≤ 2 := by omega
  interval_cases d <;> interval_cases b <;> norm_num at * <;> first | omega | (split_ifs <;> omega)

theorem payment (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card ≤ 24)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) {u : Fin n} (hu : u ∈ U) :
    12 * gross G U u + 12 * (received G U u).card + 64 * short14 G U u +
      ((sends G U u).card * fee G U u + taxes G U u) +
      36 * cross G Uᶜ u + 6 * bonus G U u + 15 * ((N G u ∩ U).card * unit G U u) +
      (if Regular G U u then 0 else 1) ≤
      408 + 12 * ((links G U u).card - 8) + 24 * ((N G u ∩ U).card * (13 - (N G u).card)) +
      12 * (sends G U u).card + 6 * revenue G U u + 15 * helpers G U u := by
  have sub := card_le_card (received_sub G U u)
  have h0 (e : (N G u).card = 13) : (received G U u).card = 0 := by
    have := active_empty G D e
    omega
  have h1 (e : (N G u).card = 12) := sub.trans (active_one G D e)
  have small (e : (N G u).card < 12) : bonus G U u = 0 := by
    unfold bonus
    rw [if_neg (not_le.mpr e)]
  have noSend (e : (N G u).card < 11) : (sends G U u).card = 0 := by
    have t := starts_empty G (U := U) u e
    have p : sends G U u ⊆ starts G U u :=
      fun z hz => mem_filter.mpr ⟨mem_univ _,received_sub G U z (mem_filter.mp hz).2⟩
    have := card_le_card p
    omega
  unfold Regular unit
  refine arith _ _ _ _ _ (gap G U u) _ _ _ _ _ _ _ _
    (D.core.eight u hu) ((Nat.add_comm _ _).trans (gap_card G U u))
    (bare_gap G U u) (split_degree G U u) (D.degree u) (ten_profile G D hn (by omega) hu)
    (send_cap74 G D u) noSend (received_le G D u) h0 h1
    (help G D hn hm hu) small (charge G D hn hm hu) ?_ ?_ ?_
  · have h := low_budget G D point hu
    omega
  · intro e
    have h := eleven_budget74 G D point hu e
    omega
  · intro e
    have h := high_budget75 G D hu e
    omega


end Every
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.Every.payment
