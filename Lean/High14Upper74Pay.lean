import High14Upper74Fees
import High14UpperSix

namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

lemma eleven_budget74 (D : Frontier14.Data G U)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) {u : Fin n}
    (hu : u ∈ U) (hd : (N G u).card = 11) :
    4*n + gross G U u + 3*((links G U u).card-8) ≤ 340 + (sends G U u).card := by
  have hb : 2*n + (N G u).card ^ 2 + linkSum G u + excess G u + shortfall G u ≤
      2 + 28 * (N G u).card := budget G (h := 14) D.cover D.diam D.degree u
  have hs := Slope.singles_bound G D hu (by omega)
  have hm := reach G D.diam u
  rw [csum G u univ] at hm
  have ds := degsum G D u
  have comb : 2*n + linkSum G u + excess G u + shortfall G u ≤
      2 + 14*11 + (singles G u).card := by
    rw [hd] at ds hm
    change (∑ x ∈ N G u, (univ.filter (G.Adj x)).card) + shortfall G u = 11 * 13 at ds
    unfold linkSum excess
    omega
  have ex := Six.exceptional_six G D hd
  have le := card_le_card (links_sub G U u)
  have h8 := D.core.eight u hu
  have se := low_spill G hu
  have hp := point u hu
  rw [hd] at hb hs
  unfold gross
  omega

/-- A full-degree core vertex has at least three core neighbours
of degree twelve or thirteen, or else its shortfall is too large. -/
lemma full_rev74 (D : Frontier14.Data G U) (hn : n = 74) {u : Fin n} (hu : u ∈ U)
    (hd : (N G u).card = 13) : 3 * cross G Uᶜ u ≤ revenue G U u := by
  let H := (N G u ∩ U).filter fun x => 12 ≤ (N G x).card
  let L := (N G u ∩ U).filter fun x => ¬12 ≤ (N G x).card
  have part : H.card + L.card = (N G u ∩ U).card :=
    card_filter_add_card_filter_not (fun x => 12 ≤ (N G x).card)
  have s : 2 * L.card ≤ shortfall G u := by
    have low (v : Fin n) (hv : v ∈ L) : 2 ≤ 13 - (N G v).card := by
      have := (mem_filter.mp hv).2
      omega
    have t := sum_le_sum low
    rw [sum_const,smul_eq_mul,Nat.mul_comm] at t
    exact t.trans (sum_le_sum_of_subset ((filter_subset _ _).trans inter_subset_left))
  have three : 3 ≤ H.card := by
    have t := D.strong u hu
    have k := inner_eight G D.core hu
    have b := high_budget75 G D hu (by omega)
    have cap := send_cap74 G D u
    rw [hd] at cap
    have ok := D.core.eight u hu
    unfold gross at b
    omega
  unfold revenue
  rw [← sum_filter,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul three (cross_bound75 G D hu)

set_option maxHeartbeats 6400000 in
private lemma pay_arith74 (d l k r b g m t i f o x y w : ℕ)
    (h8 : 8 ≤ l) (hl : l + g = k) (hb : b ≤ g) (hd : r + k = d) (maxi : d < 14)
    (o1 : o ≤ l * (14 - d)) (o2 : d < 11 → o = 0)
    (t1 : t ≤ o) (t2 : b ≠ 0 → t = 0) (t3 : l = 8 → t ≤ 2*(14-d))
    (i1 : i ≤ b * (14 - d)) (i2 : d = 13 → i = 0)
    (i3 : d = 12 → i ≤ 2) (i4 : d = 11 → 10*i ≤ 48 + f)
    (cut : x ≤ r) (rev : d = 13 → 3*x ≤ y) (small : d < 12 → w = 0)
    (low : 4*74 + m + 2*d^2 ≤ 56*d - 16)
    (eleven : d = 11 → 4*74 + m + 3*(l-8) ≤ 340 + o)
    (high : 12 ≤ d → 2*(4*74 + m + 8*(l-8) + 7*g + b) + w ≤ 2*(330 + o)) :
    12*m + 12*i + 42*(5-r) + r * tax74 b + (o * rate74 b + 2*t) + 18*x + 6*w ≤
      414 + 12*(l-8) + 24*(k*(13-d)) + 12*o + f + 6*y := by
  have hmin : 8 ≤ d := by omega
  have hmax : b ≤ 5 := by omega
  interval_cases d <;> interval_cases b <;> norm_num [rate74,tax74] at * <;> omega

theorem payment74 (D : Frontier14.Data G U) (hn : n = 74) (hubs : Hubs74 G U)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) {u : Fin n} (hu : u ∈ U) :
    12 * gross G U u + 12 * (received G U u).card + 42 * short14 G U u +
      (N G u ∩ Uᶜ).card * tax74 (bareCore G U u) + perSource G U u +
      18 * cross G Uᶜ u + 6 * bonus G U u ≤
      414 + 12 * ((links G U u).card - 8) + 24 * ((N G u ∩ U).card * (13 - (N G u).card)) +
      12 * (sends G U u).card + (∑ v ∈ received G U u, fee74 G U u v) + 6 * revenue G U u := by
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
  refine pay_arith74 _ _ _ _ _ (gap G U u) _ _ _ _ _ _ _ _
    (D.core.eight u hu) ((Nat.add_comm _ _).trans (gap_card G U u))
    (bare_gap G U u) (split_degree G U u) (D.degree u) (send_cap74 G D u) noSend
    (card_le_card (filter_subset _ _)) off (hubs u hu)
    (received_le G D u) h0 h1 (fun h => greedy74 G D h)
    cut (fun e => full_rev74 G D hn hu e) small ?_ ?_ ?_
  · have h := low_budget G D point hu
    omega
  · intro e
    have h := eleven_budget74 G D point hu e
    omega
  · intro e
    have h := high_budget75 G D hu e
    omega

end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.payment74
