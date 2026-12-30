import High14Upper75Local
import High14Upper75Cost

namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

set_option maxHeartbeats 5300000 in
private lemma pay_arith (d l k r b g m a i f o x y w : ℕ)
    (h8 : 8 ≤ l) (hl : l + g = k) (hb : b ≤ g) (hd : r + k = d) (maxi : d < 14)
    (a1 : a ≤ l * (14 - d)) (a2 : d < 11 → a = 0)
    (i1 : i ≤ b * (14 - d)) (i2 : d = 13 → i = 0)
    (i3 : d = 12 → i ≤ 2) (i4 : d = 11 → 48*i ≤ 48*b + 144 + f)
    (cut : x ≤ r) (rev : 12 ≤ d ∨ 10 ≤ k → x ≤ y) (small : d < 12 → w = 0)
    (low : 4*75 + m + 2*d^2 ≤ 56*d - 16)
    (eleven : d = 11 → 4*75 + m + 3*(l-8) ≤ 344 + o)
    (high : 12 ≤ d → 2*(4*75 + m + 8*(l-8) + 7*g + b) + w ≤ 2*(330 + o)) :
    48*m + 48*i + 120*(5-r) + 12*(r*(4*b-5)) + a * rate b + 24*x + 24*w + 8*(r * (if b = 1 then 1 else 0)) ≤
      1440 + 48*(l-8) + 96*(k*(13-d)) + 48*o + f + 24*y := by
  have hmin : 8 ≤ d := by omega
  have hmax : b ≤ 5 := by omega
  interval_cases d <;> interval_cases b <;> norm_num [rate] at * <;> omega

theorem payment75 (D : Frontier14.Data G U) (hn : n = 75)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) {u : Fin n} (hu : u ∈ U) :
    48 * gross G U u + 48 * (received G U u).card + 120 * short14 G U u +
      12 * ((N G u ∩ Uᶜ).card * (4 * bareCore G U u - 5)) + own G U u +
      24 * cross G Uᶜ u + 24 * bonus G U u +
      8 * ((N G u ∩ Uᶜ).card * (if bareCore G U u = 1 then 1 else 0)) ≤
      1440 + 48 * ((links G U u).card - 8) + 96 * ((N G u ∩ U).card * (13 - (N G u).card)) +
      48 * (sends G U u).card + fees G U u + 24 * revenue G U u := by
  have sub := card_le_card (received_sub G U u)
  have h0 (e : (N G u).card = 13) : (received G U u).card = 0 := by
    have := active_empty G D e
    omega
  have h1 (e : (N G u).card = 12) := sub.trans (active_one G D e)
  have cut : cross G Uᶜ u ≤ (N G u ∩ Uᶜ).card := card_le_card (filter_subset _ _)
  have small (e : (N G u).card < 12) : bonus G U u = 0 := by
    unfold bonus
    rw [if_neg (not_le.mpr e)]
  refine pay_arith _ _ _ _ _ (gap G U u) _ _ _ _ _ _ _ _
    (D.core.eight u hu) ((Nat.add_comm _ _).trans (gap_card G U u))
    (bare_gap G U u) (split_degree G U u) (D.degree u) (starts_le G D u)
    (starts_empty G u) (received_le G D u) h0 h1 (fun h => internal_two G D h)
    cut (fun e => revenue_bound G D hn hu e) small ?_ ?_ ?_
  · have h := low_budget G D point hu
    omega
  · intro e
    have h := eleven_budget G D point hu e
    omega
  · intro e
    have h := high_budget75 G D hu e
    omega

end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.payment75
