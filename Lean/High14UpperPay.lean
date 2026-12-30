import High14UpperLocal

namespace E151Next.Frontier14
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

set_option maxHeartbeats 2000000 in
private lemma pay_arith (n d l k r b g m a i f o : ℕ)
    (h8 : 8 ≤ l) (hl : l + g = k) (hb : b ≤ g) (hd : r + k = d) (maxi : d < 14)
    (a1 : a ≤ l * (14 - d)) (a2 : d < 12 → a = 0)
    (i1 : i ≤ b * (14 - d)) (i2 : d = 13 → i = 0)
    (i3 : d = 12 ∨ d = 11 → 2*i ≤ 4*(13-d) + f)
    (low : 4*n + m + 2*d^2 ≤ 56*d - 16)
    (high : 12 ≤ d → 4*n + m + 8*(l-8) + 7*g + b ≤ 330 + o) :
    6*m + 6*i + 10*(5-r) + 3*(r*(2*b-3)) + 3*(a*b) ≤
      6*(330-4*n) + 6*(l-8) + 12*(k*(13-d)) + 6*o + 3*f := by
  have hmin : 8 ≤ d := by omega
  have hmax : b ≤ 5 := by omega
  interval_cases d <;> interval_cases b <;> norm_num at * <;> omega

theorem payment (D : Frontier14.Data G U)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) {u : Fin n} (hu : u ∈ U) :
    6 * gross G U u + 6 * (received G U u).card + 10 * (5 - (N G u ∩ Uᶜ).card) +
      3 * ((N G u ∩ Uᶜ).card * surcharge G U u) + 3 * own G U u ≤
    6 * (330 - 4*n) + 6 * ((links G U u).card - 8) + 12 * ((N G u ∩ U).card * (13 - (N G u).card)) +
      6 * (sends G U u).card + 3 * fees G U u := by
  refine pay_arith n _ _ _ _ _ (gap G U u) _ _ _ _ _
    (D.core.eight u hu) ((Nat.add_comm _ _).trans (gap_card G U u))
    (bare_gap G U u) (split_degree G U u) (D.degree u) (starts_le G D u)
    (starts_empty G u) (received_le G D u) ?_ (fun h => incoming_two G D h)
    (low_budget G D point hu) (fun h => high_budget G D hu h)
  · intro h
    have he := active_empty14 G D h
    have hsub := card_le_card (received_sub G U u)
    omega
end E151Next.Frontier14
#print axioms E151Next.Frontier14.payment
