import High14Upper74BendDouble
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Joint E151Next.Outside.Counting
namespace Bend
open Wide
open E151Next.NearFlow.Press22
variable {a b h k z : Fin n}

open E151Next.Outside.Labels
open E151Next.Frontier14.Slope.Patch (veil)


lemma leave_cost (bu : b ∈ U) :
    (∑ x ∈ U.erase b, bareCore G (U.erase b) x) + 2 * bareCore G U b ≤
      ∑ x ∈ U, bareCore G U x := by
  let F := (N G b ∩ U).filter (Bare G b)
  have inc (x : Fin n) (hx : x ∈ U.erase b) :
      bareCore G (U.erase b) x + (if x ∈ F then 1 else 0) ≤ bareCore G U x := by
    have ii : ((N G x ∩ U.erase b).filter (Bare G x)) ⊆
        ((N G x ∩ U).filter (Bare G x)) := by
      intro y hy
      obtain ⟨m,r⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp m).1,
        mem_of_mem_erase (mem_inter.mp m).2⟩,r⟩
    split
    next xm =>
      have ba := (mem_filter.mp xm).2
      refine card_lt_card ⟨ii,?_⟩
      intro sub
      have bm := sub (mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr ba.1.symm,bu⟩,bare_reverse G ba⟩)
      exact notMem_erase _ _ (mem_inter.mp (mem_filter.mp bm).1).2
    rw [Nat.add_zero]
    exact card_le_card ii
  have eq : ((U.erase b).filter fun x => x ∈ F) = F := by
    ext x
    exact mem_filter.trans ⟨fun p => p.2,fun m => ⟨mem_erase.mpr
      ⟨(mem_filter.mp m).2.1.ne.symm,(mem_inter.mp (mem_filter.mp m).1).2⟩,m⟩⟩
  have tot := sum_le_sum inc
  rw [sum_add_distrib,← card_filter,eq] at tot
  have eq' := sum_erase_add _ (bareCore G U) bu
  have size : F.card = bareCore G U b := rfl
  omega

lemma no_warm (five : (∑ x ∈ U, bareCore G U x) ≤ 5) (au : a ∈ U)
    (hl : h ∈ links G U a) : ¬ warm G U a h := by
  intro hot
  have hcap := Single.rough_cap G five a
  have floor := Single.spoke_floor G au ((memN G).mp (links_sub G U a hl))
  have := hot.2
  omega

lemma special_cost (five : (∑ x ∈ U, bareCore G U x) ≤ 5) (au : a ∈ U)
    (red : bareCore G U a ≤ 1) :
    ownCost G U a ≤
      if bareCore G U a = 0 then 0 else
        (starts G U a).card * 3 + (N G a ∩ Uᶜ).card * 3 := by
  have hot (z : Fin n) : ¬ (bareCore G U a = 1 ∧ ∃ h ∈ links G U a,
      (N G z).filter (G.Adj a) = {h} ∧ warm G U a h) := by
    rintro ⟨_,h,hl,_,hw⟩
    exact no_warm G five au hl hw
  have low : ¬ 2 ≤ bareCore G U a := by omega
  unfold ownCost fee tariff
  simp only [if_neg low,if_neg (hot _),Nat.add_zero,sum_const,smul_eq_mul]
  rcases (show bareCore G U a = 0 ∨ bareCore G U a = 1 by omega) with v|v <;> simp [v]

set_option maxHeartbeats 5000000 in
private lemma crude (d l k r b g m i o x y w f s : ℕ)
    (h8 : 8 ≤ l) (hl : l + g = k) (hb : b ≤ g) (hd : r + k = d) (maxi : d < 14)
    (ten : k ≤ 10 ∧ (d ≤ 11 → k ≤ 9))
    (s1 : s ≤ l * (14-d)) (s2 : d < 11 → s = 0)
    (i1 : i ≤ b * (14 - d)) (i2 : d = 13 → i = 0) (i3 : d = 12 → i ≤ 2)
    (rev : 5*x ≤ y) (small : d < 12 → w = 0)
    (one : b ≤ 1) (fee : f ≤ if b = 0 then 0 else s*3+r*3)
    (low : 4*74 + m + 2*d^2 ≤ 56*d - 16)
    (eleven : d = 11 → 4*74 + m + 3*(l-8) ≤ 340 + o)
    (high : 12 ≤ d → 2*(4*74 + m + 8*(l-8) + 7*g + b) + w ≤ 2*(330 + o)) :
    40*b + 144*(5-r-b) + 32*m + 32*i + 8*f + 80*x + 16*w + 15*((if 11 ≤ d then g else k) * (14-d)) ≤
      1088 + 32*(l-8) + 64*(k*(13-d)) + 32*o + 16*y + 87*(5-r) := by
  have hmin : 8 ≤ d := by omega
  have hmax : b ≤ 2 := by omega
  interval_cases d <;> interval_cases b <;> norm_num at * <;> omega

theorem payment (D : Frontier14.Data G U)
    (five : (∑ x ∈ U, bareCore G U x) ≤ 5) (cap : ∀ x ∈ U, bareCore G U x ≤ 1) (hn : n = 74) (hm : U.card = 23)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) {u : Fin n} (hu : u ∈ U) :
    40 * bareCore G U u + 144 * (short14 G U u - bareCore G U u) +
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
    (five_revenue G D hn hm hu) small (cap u hu) (special_cost G five hu (cap u hu)) ?_ ?_ ?_
  · have h := low_budget G D point hu
    omega
  · intro e
    have h := eleven_budget74 G D point hu e
    omega
  · intro e
    have h := high_budget75 G D hu e
    omega

set_option maxHeartbeats 1600000 in
theorem budget (D : Frontier14.Data G U)
    (five : (∑ x ∈ U, bareCore G U x) ≤ 5) (cap : ∀ x ∈ U, bareCore G U x ≤ 1) (hn : n = 74) (hm : U.card = 23)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) :
    40 * (∑ u ∈ U, bareCore G U u) +
      144 * (∑ u ∈ U, (short14 G U u - bareCore G U u)) + 32 * (∑ z ∈ Uᶜ, (2*((13 - (N G z).card)*(N G z ∩ U).card) +
      spill G U z + contacts G U z)) + 112 * (∑ z ∈ Uᶜ, cross G U z) +
      15 * (∑ u ∈ U, veil G U u) + 8 * (∑ z ∈ Uᶜ, Wide.cost G U z) ≤
      320 * U.card + 32 * (∑ z ∈ Uᶜ, (received G U z).card) +
      87 * (∑ u ∈ U, short14 G U u) := by
  have hi := sum_le_sum (s := U) fun _ hu => payment G D five cap hn hm point hu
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

end Bend
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.Bend.budget
