import High14Upper74TrimRevenue
import High14Upper74TrimColumn
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Joint
namespace Trim

set_option maxHeartbeats 5000000 in
private lemma pay_arith (d l k r b g m i o t x y w j : ℕ)
    (h8 : 8 ≤ l) (hl : l + g = k) (hb : b ≤ g) (hd : r + k = d) (maxi : d < 14)
    (ten : k ≤ 10 ∧ (d ≤ 11 → k ≤ 9))
    (o1 : o ≤ l * (14 - d)) (o2 : d < 11 → o = 0)
    (i1 : i ≤ b * (14 - d)) (i2 : d = 13 → i = 0)
    (i3 : d = 12 → i ≤ 2)
    (t1 : t ≤ o) (t2 : l = 8 → t ≤ 2*(14-d)) (rev : 36*x ≤ 6*y+15*j) (small : d < 12 → w = 0)
    (low : 4*74 + m + 2*d^2 ≤ 56*d - 16)
    (eleven : d = 11 → 4*74 + m + 3*(l-8) ≤ 340 + o)
    (high : 12 ≤ d → 2*(4*74 + m + 8*(l-8) + 7*g + b) + w ≤ 2*(330 + o)) :
    12*m + 12*i + 54*(5-r) + r * taxTrim b +
      (o * (if b = 0 then 0 else if b = 1 ∧ d = 13 then 4 else 6) +
        t * (if b = 1 ∧ d = 13 then 2 else 0)) +
      36*x + 6*w + 15*(k*(if d = 11 ∧ k = 8 then 1 else 0)) ≤
      408 + 12*(l-8) + 24*(k*(13-d)) + 12*o + 6*y + 15*j := by
  have hmin : 8 ≤ d := by omega
  have hmax : b ≤ 2 := by omega
  interval_cases d <;> interval_cases b <;> norm_num [taxTrim] at * <;> first | omega | (split_ifs <;> omega)

theorem payment (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card ≤ 24) (hs : Hubs G U)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) {u : Fin n} (hu : u ∈ U) :
    12 * gross G U u + 12 * (received G U u).card + 54 * short14 G U u +
      (N G u ∩ Uᶜ).card * taxTrim (bareCore G U u) + paid G U u +
      36 * cross G Uᶜ u + 6 * bonus G U u + 15 * ((N G u ∩ U).card * unit G U u) ≤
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
  unfold paid rate addOn unit
  refine pay_arith _ _ _ _ _ (gap G U u) _ _ _ (special G U u).card _ _ _ _
    (D.core.eight u hu) ((Nat.add_comm _ _).trans (gap_card G U u))
    (bare_gap G U u) (split_degree G U u) (D.degree u) (ten_profile G D hn (by omega) hu)
    (send_cap74 G D u) noSend (received_le G D u) h0 h1
    (card_le_card (filter_subset _ _)) (hs u hu) (help G D hn hm hu) small ?_ ?_ ?_
  · have h := low_budget G D point hu
    omega
  · intro e
    have h := eleven_budget74 G D point hu e
    omega
  · intro e
    have h := high_budget75 G D hu e
    omega

set_option maxHeartbeats 1600000 in
theorem budget (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card ≤ 24) (hs : Hubs G U)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) :
    (∑ z ∈ Uᶜ, weightTrim G U z) + 54 * (∑ u ∈ U, short14 G U u) ≤
      120 * U.card + 12 * (∑ z ∈ Uᶜ, (received G U z).card) := by
  have hi := sum_le_sum (s := U) fun _ hu => payment G D hn hm hs point hu
  unfold gross at hi
  unfold weightTrim extraTrim
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at hi ⊢
  have help_eq := help_flip G U
  have sf := sf_flip14 G U
  have rev := bonus_sum G U
  have cross := cross_flip14 G U
  have ext := NearFlow.cross_diff G U
  have spill := spill_eq G U
  have inc := income_balance75 G U
  have fee := fees G U
  have tax : (∑ z ∈ Uᶜ, ∑ h ∈ N G z ∩ U, taxTrim (bareCore G U h)) =
      ∑ u ∈ U, (N G u ∩ Uᶜ).card * taxTrim (bareCore G U u) := by
    rw [reverse_edges G Uᶜ U (fun _ h => taxTrim (bareCore G U h))]
    simp only [sum_const,smul_eq_mul]
  omega

end Trim
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.Trim.budget
