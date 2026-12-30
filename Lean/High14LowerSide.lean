import High14LowerExpense
import High14Upper74Ten

namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {u v : Fin n}

noncomputable def sideCost (U : Finset (Fin n)) (z : Fin n) :=
  13 - (N G z).card + ((N G z ∩ U).card - 1)

lemma side_upper (D : Frontier14.Data G U) (hu : u ∈ U) :
    (∑ z ∈ Uᶜ, c G u z) + (∑ x ∈ N G u ∩ U, short14 G U x) +
      (∑ z ∈ N G u ∩ Uᶜ, sideCost G U z) ≤
    5 * (N G u ∩ U).card + 12 * (N G u ∩ Uᶜ).card := by
  rw [csum]
  let f (x : Fin n) := ((Uᶜ).filter (G.Adj x)).card
  have eq (x : Fin n) : f x = (N G x ∩ Uᶜ).card := by
    unfold f
    congr 1
    ext y
    simp [memN,and_comm]
  have core (x : Fin n) (hx : x ∈ N G u ∩ U) : f x + short14 G U x ≤ 5 := by
    rw [eq x,add_comm]
    exact (outside_five G (fun y => Nat.le_of_lt_succ (D.degree y)) D.core (mem_inter.mp hx).2).le
  have ext (x : Fin n) (hx : x ∈ N G u ∩ Uᶜ) : f x + sideCost G U x ≤ 12 := by
    have ux := (memN G).mp (mem_inter.mp hx).1
    have pos : 0 < (N G x ∩ U).card :=
      card_pos.mpr ⟨u,mem_inter.mpr ⟨(memN G).mpr ux.symm,hu⟩⟩
    have := split_degree G U x
    have := D.degree x
    rw [eq x]
    unfold sideCost
    omega
  have first := sum_le_sum core
  have second := sum_le_sum ext
  rw [sum_add_distrib,sum_const,smul_eq_mul] at first second
  have part : (∑ x ∈ N G u ∩ U, f x) + (∑ x ∈ N G u ∩ Uᶜ, f x) = ∑ x ∈ N G u, f x := by
    have e : N G u ∩ Uᶜ = N G u \ U := by ext x; simp
    rw [e]
    exact sum_inter_add_sum_sdiff (N G u) U f
  change (∑ x ∈ N G u, f x) + _ + _ ≤ _
  omega

lemma nine_profile (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card ≤ 21)
    (hu : u ∈ U) :
    (N G u ∩ U).card ≤ 9 ∧ 10 ≤ (N G u).card ∧
    ((N G u ∩ U).card = 9 → 11 ≤ (N G u).card) := by
  have low := exterior_lower G D hu
  have high := exterior_upper G D hu
  have sz : (Uᶜ).card + U.card = n := by simp
  have sp := split_degree G U u
  have k := inner_eight G D.core hu
  have d := D.degree u
  have d0 : 8 ≤ (N G u).card := by omega
  interval_cases (N G u).card <;> norm_num at low ⊢ <;> omega

lemma match_cap (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card ≤ 21)
    (hu : u ∈ U) :
    bareCore G U u ≤ 1 := by
  have b := (nine_profile G D hn hm hu).1
  have l := D.core.eight u hu
  have g := gap_card G U u
  have sub : (N G u ∩ U).filter (Bare G u) ⊆ (N G u ∩ U) \ links G U u := by
    intro x m
    obtain ⟨xt,br⟩ := mem_filter.mp m
    refine mem_sdiff.mpr ⟨xt,?_⟩
    intro xh
    obtain ⟨y,hy,xy⟩ := (mem_filter.mp xh).2
    exact br.2 y (mem_filter.mp hy).2 xy
  have : bareCore G U u ≤ gap G U u := card_le_card sub
  omega

lemma partner_inner (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card ≤ 21)
    (hu : u ∈ U) (hv : v ∈ U) (br : Bare G u v) :
    (N G u ∩ U).card = 9 ∧ (links G U u).card = 8 ∧ 1 ≤ short14 G U u := by
  have profile := nine_profile G D hn hm hu
  have l := D.core.eight u hu
  have g := gap_card G U u
  have p : 0 < gap G U u := by
    refine card_pos.mpr ⟨v,mem_sdiff.mpr ⟨mem_inter.mpr ⟨(memN G).mpr br.1,hv⟩,?_⟩⟩
    intro vh
    obtain ⟨y,hy,vy⟩ := (mem_filter.mp vh).2
    exact br.2 y (mem_filter.mp hy).2 vy
  have := split_degree G U u
  have := D.degree u
  unfold short14
  omega

theorem partner_cost (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 21)
    (hu : u ∈ U) (hv : v ∈ U) (br : Bare G u v) :
    12 ≤ (N G u).card ∧
    (∑ x ∈ N G u ∩ U, short14 G U x) +
      (∑ z ∈ N G u ∩ Uᶜ, sideCost G U z) ≤
      (if (N G u).card = 13 then 8 else 5) := by
  have prof := nine_profile G D hn (by omega) hu
  have k := (partner_inner G D hn (by omega) hu hv br).1
  have kv := (partner_inner G D hn (by omega) hv hu (bare_reverse G br)).2.2
  have tax : 1 ≤ ∑ x ∈ N G u ∩ U, short14 G U x :=
    kv.trans (single_le_sum (f := short14 G U) (fun _ _ => Nat.zero_le _)
      (mem_inter.mpr ⟨(memN G).mpr br.1,hv⟩))
  have lo := exterior_lower G D hu
  have hi := side_upper G D hu
  have sz : (Uᶜ).card + U.card = n := by simp
  have sp := split_degree G U u
  have d := D.degree u
  have d0 : 11 ≤ (N G u).card := prof.2.2 k
  interval_cases (N G u).card <;> norm_num at lo ⊢ <;> omega

end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.nine_profile
#print axioms E151Next.Frontier14.Slope.match_cap
#print axioms E151Next.Frontier14.Slope.partner_cost
