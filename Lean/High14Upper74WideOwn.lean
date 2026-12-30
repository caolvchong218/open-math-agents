import High14Upper74WideHubs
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

noncomputable def tariff (U : Finset (Fin n)) (z u : Fin n) :=
  if 2 ≤ bareCore G U u then Every.toll G U z else 3 * bareCore G U u

noncomputable def cost (U : Finset (Fin n)) (z : Fin n) :=
  (∑ a ∈ active G U z, fee G U z a) + (∑ u ∈ N G z ∩ U, tariff G U z u)

noncomputable def ownCost (U : Finset (Fin n)) (a : Fin n) :=
  (∑ z ∈ starts G U a, fee G U z a) + (∑ z ∈ N G a ∩ Uᶜ, tariff G U z a)

lemma paid (U : Finset (Fin n)) :
    (∑ z ∈ Uᶜ, cost G U z) ≤ ∑ u ∈ U, ownCost G U u := by
  unfold cost ownCost
  rw [sum_add_distrib,sum_add_distrib,reverse_edges G Uᶜ U (tariff G U)]
  refine Nat.add_le_add_right ?_ _
  have eq (z : Fin n) :
      (∑ u ∈ active G U z, fee G U z u) =
      ∑ u ∈ U, if u ∈ active G U z then fee G U z u else 0 := by
    have le : U.filter (fun u => u ∈ active G U z) = active G U z := by
      ext u
      exact mem_filter.trans ⟨fun p => p.2,fun h => ⟨active_sub G h,h⟩⟩
    rw [← sum_filter,le]
  calc
    _ ≤ ∑ z, ∑ u ∈ active G U z, fee G U z u := sum_le_sum_of_subset (subset_univ _)
    _ = _ := by
      rw [sum_congr rfl (fun z _ => eq z),sum_comm]
      simp only [← sum_filter,starts]

private lemma cap_extra (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 23)
    (ha : a ∈ U) (ba : bareCore G U a = 1) :
    (∑ z ∈ starts G U a, fee G U z a) ≤ (starts G U a).card * 3 + 4 * (14 - (N G a).card) := by
  let H := (links G U a).filter (warm G U a)
  let S := (starts G U a).filter (fun z => ∃ h ∈ links G U a,
    (N G z).filter (G.Adj a) = {h} ∧ warm G U a h)
  have sub : S ⊆ H.biUnion (slot G univ a) := by
    intro z hz
    obtain ⟨st,h,hl,eq,hot⟩ := mem_filter.mp hz
    obtain ⟨am,_⟩ := mem_filter.mp (mem_filter.mp st).2
    have na : z ∉ N G a := fun za => (mem_sdiff.mp am).2 ((memN G).mpr ((memN G).mp za).symm)
    refine mem_biUnion.mpr ⟨h,mem_filter.mpr ⟨hl,hot⟩,
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,na⟩,?_⟩⟩
    rw [shared_eq G a z]
    exact eq
  have sz := (card_le_card sub).trans card_biUnion_le
  have ub := sum_le_sum (s := H) (f := fun h => (slot G univ a h).card)
    (g := fun _ => 14 - (N G a).card)
    (fun _ hh => slot_cap14 G D.fail (links_sub G U a (mem_filter.mp hh).1))
  rw [sum_const,smul_eq_mul] at ub
  have hi := ub.trans (Nat.mul_le_mul_right _ (warm_cap G D hn hm ha ba))
  unfold fee
  simp only [ba,show ¬ 2 ≤ (1:ℕ) by decide,if_false,mul_one,true_and,sum_add_distrib,
    ← sum_filter,sum_const,smul_eq_mul]
  change _ + S.card * 2 ≤ _
  omega

lemma costs (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 23)
    (ha : a ∈ U) :
    ownCost G U a ≤
      if bareCore G U a = 0 then 0
      else if bareCore G U a = 1 then
        (starts G U a).card * 3 + 4 * (14 - (N G a).card) + (N G a ∩ Uᶜ).card * 3
      else if (N G a).card = 13 then (starts G U a).card * 8 + 10
      else (starts G U a).card * 8 + (N G a ∩ Uᶜ).card * 12 := by
  by_cases empty : bareCore G U a = 0
  · simp [ownCost,fee,tariff,empty]
  by_cases red : bareCore G U a = 1
  · have q := cap_extra G D hn hm ha red
    unfold ownCost
    simp only [tariff,red,show ¬ 2 ≤ (1:ℕ) by decide,if_false,mul_one,sum_const,
      smul_eq_mul,one_ne_zero,if_true]
    omega
  have gb : 2 ≤ bareCore G U a := by omega
  unfold ownCost
  simp only [fee,tariff,if_pos gb,if_neg empty,red,false_and,if_false,
    sum_const,smul_eq_mul]
  split
  next hd =>
    have ub := Every.span G D ha
    have lb := exterior_lower G D ha
    have m := Patch.weight G D ha
    have k := ten G D hn (by omega) ha
    have eight := D.core.eight a ha
    have low := bare_gap G U a
    have gc := gap_card G U a
    have sd := split_degree G U a
    have sz : (Uᶜ).card + U.card = n := by simp
    rw [hd] at lb
    unfold Every.taxes at ub
    simp only [if_pos gb] at ub
    omega
  have tax := sum_le_sum (s := N G a ∩ Uᶜ) (f := Every.toll G U) (g := fun _ => 12)
    (by intro z _; unfold Every.toll; split_ifs <;> omega)
  rw [sum_const,smul_eq_mul] at tax
  omega

end Wide
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.Wide.costs
