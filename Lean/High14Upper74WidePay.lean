import High14Upper74WideOwn
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Joint E151Next.Outside.Counting
namespace Wide
open E151Next.NearFlow.Press22
variable {a h k z : Fin n}

open E151Next.Outside.Labels
open E151Next.Frontier14.Slope.Patch (veil)

lemma five_revenue (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 23)
    {u : Fin n} (hu : u ∈ U) : 5 * cross G Uᶜ u ≤ revenue G U u := by
  let H := (N G u ∩ U).filter fun x => 12 ≤ (N G x).card
  let L := (N G u ∩ U).filter fun x => ¬12 ≤ (N G x).card
  have part : H.card + L.card = (N G u ∩ U).card :=
    card_filter_add_card_filter_not (fun x => 12 ≤ (N G x).card)
  have small : L.card ≤ 3 := by
    by_contra! big
    obtain ⟨A,al,size⟩ := exists_subset_card_eq (show 4 ≤ L.card from big)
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
  have six : 5 ≤ H.card := by omega
  unfold revenue
  rw [← sum_filter,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul six (cross_bound75 G D hu)



set_option maxHeartbeats 5000000 in
private lemma crude (d l k r b g m i o x y w f s : ℕ)
    (h8 : 8 ≤ l) (hl : l + g = k) (hb : b ≤ g) (hd : r + k = d) (maxi : d < 14)
    (ten : k ≤ 10 ∧ (d ≤ 11 → k ≤ 9))
    (s1 : s ≤ l * (14-d)) (s2 : d < 11 → s = 0)
    (i1 : i ≤ b * (14 - d)) (i2 : d = 13 → i = 0) (i3 : d = 12 → i ≤ 2)
    (rev : 5*x ≤ y) (small : d < 12 → w = 0)
    (fee : f ≤ if b = 0 then 0 else if b = 1 then s*3+4*(14-d)+r*3
      else if d = 13 then s*8+10 else s*8+r*12)
    (low : 4*74 + m + 2*d^2 ≤ 56*d - 16)
    (eleven : d = 11 → 4*74 + m + 3*(l-8) ≤ 340 + o)
    (high : 12 ≤ d → 2*(4*74 + m + 8*(l-8) + 7*g + b) + w ≤ 2*(330 + o)) :
    32*m + 32*i + 8*f + 80*x + 16*w + 15*((if 11 ≤ d then g else k) * (14-d)) ≤
      1088 + 32*(l-8) + 64*(k*(13-d)) + 32*o + 16*y + 87*(5-r) := by
  have hmin : 8 ≤ d := by omega
  have hmax : b ≤ 2 := by omega
  interval_cases d <;> interval_cases b <;> norm_num at * <;> first | omega | (split_ifs <;> omega)

theorem payment (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 23)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) {u : Fin n} (hu : u ∈ U) :
    32 * gross G U u + 32 * (received G U u).card + 8 * ownCost G U u +
      80 * cross G Uᶜ u + 16 * bonus G U u + 15 * veil G U u ≤
      1088 + 32 * ((links G U u).card - 8) + 64 * ((N G u ∩ U).card * (13 - (N G u).card)) +
      32 * (sends G U u).card + 16 * revenue G U u + 87 * short14 G U u := by
  have sub := card_le_card (received_sub G U u)
  have h0 (e : (N G u).card = 13) : (received G U u).card = 0 := by
    have := active_empty G D e
    omega
  have h1 (e : (N G u).card = 12) := sub.trans (active_one G D e)
  have small (e : (N G u).card < 12) : bonus G U u = 0 := by
    unfold bonus
    rw [if_neg (not_le.mpr e)]
  unfold veil Clear.shadow
  refine crude _ _ _ _ _ (gap G U u) _ _ _ _ _ _ _ _
    (D.core.eight u hu) ((Nat.add_comm _ _).trans (gap_card G U u))
    (bare_gap G U u) (split_degree G U u) (D.degree u) (ten_profile G D hn (by omega) hu)
    (starts_le G D u) (starts_empty G u) (received_le G D u) h0 h1
    (five_revenue G D hn hm hu) small (costs G D hn hm hu) ?_ ?_ ?_
  · have h := low_budget G D point hu
    omega
  · intro e
    have h := eleven_budget74 G D point hu e
    omega
  · intro e
    have h := high_budget75 G D hu e
    omega

set_option maxHeartbeats 1600000 in
theorem budget (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 23)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) :
    32 * (∑ z ∈ Uᶜ, (2*((13 - (N G z).card)*(N G z ∩ U).card) +
      spill G U z + contacts G U z)) + 112 * (∑ z ∈ Uᶜ, cross G U z) +
      15 * (∑ u ∈ U, veil G U u) + 8 * (∑ z ∈ Uᶜ, cost G U z) ≤
      320 * U.card + 32 * (∑ z ∈ Uᶜ, (received G U z).card) +
      87 * (∑ u ∈ U, short14 G U u) := by
  have hi := sum_le_sum (s := U) fun _ hu => payment G D hn hm point hu
  unfold gross at hi
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at hi ⊢
  have sf := sf_flip14 G U
  have rev := bonus_sum G U
  have cross := cross_flip14 G U
  have spill := spill_eq G U
  have inc := income_balance75 G U
  have c := paid G U
  have eq : (∑ z ∈ Uᶜ, (13 - (N G z).card)*(N G z ∩ U).card) =
      ∑ z ∈ Uᶜ, (N G z ∩ U).card*(13 - (N G z).card) :=
    sum_congr rfl (fun z _ => Nat.mul_comm _ _)
  omega

end Wide
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.Wide.budget
