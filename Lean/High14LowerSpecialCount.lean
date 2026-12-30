import High14LowerSpecial
import High14Upper74BendConsequence
namespace E151Next.Frontier14.Slope.Patch.Narrow
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside E151Next.Outside.Joint
open E151Next.Outside.Counting E151Next.Outside.Labels
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}



open E151Next.NearFlow.Press22 (spokes)

theorem full_cash (D : Frontier14.Data G U) (hn : n = 74)
    (hm : U.card = 21)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u)
    (W : NearFlow.Witness22 G U) :
    2 * (∑ z ∈ Uᶜ, (2*((13 - (N G z).card)*(N G z ∩ U).card) +
      spill G U z + contacts G U z)) + 10 * (∑ z ∈ Uᶜ, cross G U z) ≤
      356 + 2 * (∑ z ∈ Uᶜ, (received G U z).card) := by
  have four := Single.four G D hn hm lower point W
  obtain ⟨_,prof⟩ := profile_full G D hn hm lower point W
  have pay (u : Fin n) (hu : u ∈ U) :
      2 * gross G U u + 16 * bareCore G U u + bonus G U u +
        8 * cross G Uᶜ u ≤ 68 + 2 * (sends G U u).card + revenue G U u := by
    have localrow := high_budget75 G D hu (by rw [(prof u hu).1]; decide)
    have gc := gap_card G U u
    obtain ⟨fd,ke,le⟩ := prof u hu
    have rev : 8 * cross G Uᶜ u ≤ revenue G U u := by
      have bound := cross_bound75 G D hu
      have each := sum_le_sum (s := N G u ∩ U) (f := fun _ => cross G Uᶜ u)
        (g := fun x => if 12 ≤ (N G x).card then triangleDegree G u - 8 else 0) (by
          intro x hx
          rw [if_pos (by rw [(prof x (mem_inter.mp hx).2).1]; decide)]
          exact bound)
      rw [sum_const,smul_eq_mul] at each
      exact (Nat.mul_le_mul_right _ (inner_eight G D.core hu)).trans each
    omega
  have hi := sum_le_sum pay
  unfold gross at hi
  have empty : (∑ u ∈ U, (received G U u).card) = 0 := by
    apply sum_eq_zero
    intro u hu
    exact Nat.eq_zero_of_le_zero ((card_le_card (received_sub G U u)).trans
      (active_empty G D (prof u hu).1).le)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at hi ⊢
  have sf := sf_flip14 G U
  have rev := bonus_sum G U
  have cross := cross_flip14 G U
  have spill := spill_eq G U
  have inc := income_balance75 G U
  have eq : (∑ z ∈ Uᶜ, (13 - (N G z).card)*(N G z ∩ U).card) =
      ∑ z ∈ Uᶜ, (N G z ∩ U).card*(13 - (N G z).card) :=
    sum_congr rfl (fun z _ => Nat.mul_comm _ _)
  omega

theorem dense_special (D : Frontier14.Data G U) (hn : n = 74)
    (hm : U.card = 21)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u)
    (W : NearFlow.Witness22 G U) :
    98 + 3 * (∑ z ∈ Uᶜ, cross G U z) ≤
      (special21 G U).card + (∑ z ∈ Uᶜ, (2*duty G U z + sideCost G U z * rough G U z)) := by
  have four := Single.four G D hn hm lower point W
  obtain ⟨ps,prof⟩ := profile_full G D hn hm lower point W
  have budget := full_cash G D hn hm lower point W
  have walk := walk14 G D
  have cut := cut_short14 G D
  have size : (Uᶜ).card + U.card = 74 := by simp [hn]
  have loss := shadow_fine G D
  have inc := sum_le_sum (s := Uᶜ) (fun z _ => card_le_card (received_sub G U z))
  have cols := sum_le_sum (s := Uᶜ) (fun z hz => charge_all G D hn hm.le (mem_compl.mp hz))
  have ve : (∑ u ∈ U, veil G U u) = 4 := by
    rw [← four]
    apply sum_congr rfl
    intro u hu
    have gc := gap_card G U u
    obtain ⟨fd,ke,le⟩ := prof u hu
    unfold veil Clear.shadow
    rw [fd]
    norm_num
    omega
  have each (z : Fin n) (hz : z ∈ Uᶜ) : demand G U z ≤ if
      (N G z).card = 12 ∧ (N G z ∩ U).card = 2 ∧
      (active G U z).card = 1 ∧ cross G U z = 0 ∧ spill G U z = 0 ∧
      duty G U z + rough G U z = 1 then 1 else 0 := by
    unfold demand
    split
    next cond =>
      obtain ⟨hd,ht,hs,p,e⟩ := cond
      obtain ⟨a,eq⟩ := card_eq_one.mp hs
      have am : a ∈ active G U z := by simp [eq]
      have ad : duty G U z = bareCore G U a := by simp [duty,eq]
      obtain ⟨_,h,_,_,ax⟩ := active_in G am
      by_cases small : bareCore G U a + rough G U z ≤ 1
      · have := (Bend.no_label G D (mem_compl.mp hz) hd ht e p am ax small W (by omega)).2
        rw [if_pos ⟨hd,ht,hs,p,e,by omega⟩]
        omega
      omega
    exact Nat.zero_le _
  have bound := sum_le_sum each
  rw [← card_filter] at bound
  change (∑ z ∈ Uᶜ, demand G U z) ≤ (special21 G U).card at bound
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at cols budget ⊢
  rw [hm] at walk
  omega

theorem abundant_special (D : Frontier14.Data G U) (hn : n = 74)
    (hm : U.card = 21)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u)
    (W : NearFlow.Witness22 G U) :
    6 + 3 * (∑ z ∈ Uᶜ, cross G U z) ≤ (special21 G U).card := by
  have four := Single.four G D hn hm lower point W
  obtain ⟨_,prof⟩ := profile_full G D hn hm lower point W
  have pay (u : Fin n) (hu : u ∈ U) : invoice G U u ≤ 23 * bareCore G U u := by
    by_cases zero : bareCore G U u = 0
    · simp [invoice,zero]
    have cap := match_cap G D hn hm.le hu
    obtain ⟨v,vm⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
    obtain ⟨mv,br⟩ := mem_filter.mp vm
    have vu := (mem_inter.mp mv).2
    have side := (partner_cost G D hn hm hu vu br).2
    have pv := (partner_inner G D hn hm.le vu hu (bare_reverse G br)).2.2
    have deposit : 1 ≤ ∑ x ∈ N G u ∩ U, short14 G U x :=
      pv.trans (single_le_sum (f := short14 G U) (fun _ _ => Nat.zero_le _) mv)
    have st := starts_le G D u
    obtain ⟨fd,_,li⟩ := prof u hu
    rw [fd,li] at st
    rw [if_pos fd] at side
    simp only [invoice,show bareCore G U u = 1 by omega,mul_one]
    omega
  have tot := (flip_invoice G U).trans (sum_le_sum pay)
  rw [← mul_sum,four] at tot
  have := dense_special G D hn hm lower point W
  omega

end E151Next.Frontier14.Slope.Patch.Narrow
#print axioms E151Next.Frontier14.Slope.Patch.Narrow.abundant_special
