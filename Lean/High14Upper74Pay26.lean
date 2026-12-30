import High14Upper74Peel
import High14Upper74Pay
import High14LowerSharp
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


namespace Slope26

/-- Any five low-degree core neighbours would exhaust ten units of
deficiency, exceeding the Ramsey allowance for a core of order 26. -/
lemma four_revenue (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card ≤ 26)
    {u : Fin n} (hu : u ∈ U) : 4 * cross G Uᶜ u ≤ revenue G U u := by
  let H := (N G u ∩ U).filter fun x => 12 ≤ (N G x).card
  let L := (N G u ∩ U).filter fun x => ¬12 ≤ (N G x).card
  have part : H.card + L.card = (N G u ∩ U).card :=
    card_filter_add_card_filter_not (fun x => 12 ≤ (N G x).card)
  have small : L.card ≤ 4 := by
    by_contra! big
    obtain ⟨A,al,size⟩ := exists_subset_card_eq (show 5 ≤ L.card from big)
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
  have four : 4 ≤ H.card := by omega
  unfold revenue
  rw [← sum_filter,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul four (cross_bound75 G D hu)

set_option maxHeartbeats 6400000 in
private lemma pay_arith26 (d l k r b g m t i f o x y w : ℕ)
    (h8 : 8 ≤ l) (hl : l + g = k) (hb : b ≤ g) (hd : r + k = d) (maxi : d < 14)
    (o1 : o ≤ l * (14 - d)) (o2 : d < 11 → o = 0)
    (t1 : t ≤ o) (t2 : b ≠ 0 → t = 0) (t3 : l = 8 → t ≤ 2*(14-d))
    (i1 : i ≤ b * (14 - d)) (i2 : d = 13 → i = 0)
    (i3 : d = 12 → i ≤ 2) (i4 : d = 11 → 12*i ≤ 48 + f)
    (cut : x ≤ r) (rev : 4*x ≤ y) (small : d < 12 → w = 0)
    (low : 4*74 + m + 2*d^2 ≤ 56*d - 16)
    (eleven : d = 11 → 4*74 + m + 3*(l-8) ≤ 340 + o)
    (high : 12 ≤ d → 2*(4*74 + m + 8*(l-8) + 7*g + b) + w ≤ 2*(330 + o)) :
    48*m + 51*i + 192*(5-r) + 4*(r * tax74 b) + 4*(o * rate74 b + 2*t) + 96*x + 24*w ≤
      1656 + 48*(l-8) + 96*(k*(13-d)) + 51*o + 4*f + 24*y := by
  have hmin : 8 ≤ d := by omega
  have hmax : b ≤ 5 := by omega
  interval_cases d <;> interval_cases b <;> norm_num [rate74,tax74] at * <;> omega

theorem payment (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card ≤ 26) (hubs : Hubs74 G U)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) {u : Fin n} (hu : u ∈ U) :
    48 * gross G U u + 51 * (received G U u).card + 192 * short14 G U u +
      4 * ((N G u ∩ Uᶜ).card * tax74 (bareCore G U u)) + 4 * perSource G U u +
      96 * cross G Uᶜ u + 24 * bonus G U u ≤
      1656 + 48 * ((links G U u).card - 8) + 96 * ((N G u ∩ U).card * (13 - (N G u).card)) +
      51 * (sends G U u).card + 4 * (∑ v ∈ received G U u, fee74 G U u v) + 24 * revenue G U u := by
  have sub := card_le_card (received_sub G U u)
  have h0 (e : (N G u).card = 13) : (received G U u).card = 0 := by
    have := active_empty G D e
    omega
  have h1 (e : (N G u).card = 12) := sub.trans (active_one G D e)
  have cut : cross G Uᶜ u ≤ (N G u ∩ Uᶜ).card := card_le_card (filter_subset _ _)
  have small (e : (N G u).card < 12) : bonus G U u = 0 := by
    unfold bonus
    rw [if_neg (not_le.mpr e)]
  have noSend (e : (N G u).card < 11) : (sends G U u).card = 0 := by
    have t := starts_empty G (U := U) u e
    have p : sends G U u ⊆ starts G U u :=
      fun z hz => mem_filter.mpr ⟨mem_univ _,received_sub G U z (mem_filter.mp hz).2⟩
    have := card_le_card p
    omega
  have off (e : bareCore G U u ≠ 0) : (hotStarts G U u).card = 0 := by simp [hotStarts,e]
  refine pay_arith26 _ _ _ _ _ (gap G U u) _ _ _ _ _ _ _ _
    (D.core.eight u hu) ((Nat.add_comm _ _).trans (gap_card G U u))
    (bare_gap G U u) (split_degree G U u) (D.degree u) (send_cap74 G D u) noSend
    (card_le_card (filter_subset _ _)) off (hubs u hu)
    (received_le G D u) h0 h1 (fun h => BarePaths.eleven G D h)
    cut (four_revenue G D hn hm hu) small ?_ ?_ ?_
  · have h := low_budget G D point hu
    omega
  · intro e
    have h := eleven_budget74 G D point hu e
    omega
  · intro e
    have h := high_budget75 G D hu e
    omega

end Slope26
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.Slope26.payment
