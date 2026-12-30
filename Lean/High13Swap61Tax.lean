import High13Swap61Spend

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


noncomputable def discount61 (z : Fin n) :=
  if (N G z).card = 7 then 4 else 0

private noncomputable def mixed61 (z u : Fin n) :=
  if 11 ≤ (N G z).card ∧ ¬ Bare G z u then 12 else 0

private lemma low_limit61 (D : Data G U) (hn : n = 61) {u z : Fin n}
    (low : ¬ 11 ≤ (N G u).card) (hz : z ∈ N G u) : 7 ≤ (N G z).card := by
  have hb : 2*n + (N G z).card ^ 2 + linkSum G z + excess G z + shortfall G z ≤
      2 + 26 * (N G z).card := budget G (h := 13) D.cover D.diam D.degree z
  have a : 12 - (N G u).card ≤ shortfall G z :=
    single_le_sum (f := fun x => 12 - (N G x).card) (fun _ _ => Nat.zero_le _)
      ((memN G).mpr ((memN G).mp hz).symm)
  by_contra! small
  generalize (N G z).card = d at small hb
  interval_cases d <;> omega

private lemma high_def61 (D : Data G U) {u : Fin n} (hu : u ∈ U) :
    16 ≤ insideDef G U u + 2 * (N G u ∩ U.filter (fun x => 11 ≤ (N G x).card)).card := by
  let H := U.filter (fun x => 11 ≤ (N G x).card)
  let L := links G U u \ H
  have low (x : Fin n) (hx : x ∈ L) : 2 ≤ 12 - (N G x).card := by
    obtain ⟨xl,miss⟩ := mem_sdiff.mp hx
    have h : ¬ 11 ≤ (N G x).card :=
      fun b => miss (mem_filter.mpr ⟨links_core G U u xl,b⟩)
    omega
  have sub : links G U u ∩ H ⊆ N G u ∩ H :=
    inter_subset_inter (links_sub G U u) (Subset.refl _)
  have hs := card_le_card sub
  have size : L.card + (links G U u ∩ H).card = (links G U u).card :=
    card_sdiff_add_card_inter _ _
  have sum : (∑ _x ∈ L, (2 : ℕ)) ≤ insideDef G U u :=
    (sum_le_sum low).trans (sum_le_sum_of_subset sdiff_subset)
  rw [sum_const,smul_eq_mul] at sum
  have := D.core.eight u hu
  change 16 ≤ _ + 2 * (N G u ∩ H).card
  omega

private lemma mixed_high61 (D : Data G U) {u : Fin n} (hu : u ∈ U) :
    (∑ z ∈ N G u ∩ Uᶜ, mixed61 G z u) ≤
      3 * insideDef G U u + ∑ _v ∈ N G u ∩ U.filter (fun x => 11 ≤ (N G x).card),
        2 * (triangleDegree G u - 8) := by
  let H := U.filter (fun x => 11 ≤ (N G x).card)
  have a : (∑ z ∈ N G u ∩ Uᶜ, mixed61 G z u) ≤ 12 * cross G Uᶜ u := by
    unfold cross
    rw [card_filter,mul_sum]
    apply sum_le_sum
    intro z _
    have rev : Bare G z u ↔ Bare G u z := ⟨bare_reverse G,bare_reverse G⟩
    unfold mixed61
    rw [rev]
    by_cases b : Bare G u z <;> simp [b] <;> split <;> omega
  rw [sum_const,smul_eq_mul]
  have deflow := high_def61 G D hu
  have p := cross_le G D hu
  have cap : cross G Uᶜ u ≤ 4 := by
    have := D.degree u
    have := triangle_degree_le G u
    omega
  have h := Nat.mul_le_mul_left (N G u ∩ H).card (Nat.mul_le_mul_left 2 p)
  unfold H at h
  interval_cases cross G Uᶜ u <;> norm_num at h <;> omega

private lemma mixed_at61 (D : Data G U) (hn : n = 61) {u : Fin n} (hu : u ∈ U) :
    (∑ z ∈ N G u ∩ Uᶜ, mixed61 G z u) + rebate61 G U u ≤
      (if 11 ≤ (N G u).card then 3 * insideDef G U u else 12 * (N G u ∩ Uᶜ).card) +
      (∑ _v ∈ N G u ∩ U.filter (fun x => 11 ≤ (N G x).card), 2 * (triangleDegree G u - 8)) +
      ∑ z ∈ N G u ∩ Uᶜ, discount61 G z := by
  unfold rebate61
  by_cases hi : 11 ≤ (N G u).card
  · simp only [hi,if_true,add_zero]
    exact (mixed_high61 G D hu).trans (Nat.le_add_right _ _)
  rw [if_neg hi,if_neg hi]
  have each (z : Fin n) (hz : z ∈ N G u ∩ Uᶜ) :
      mixed61 G z u + 4 * (11 - (N G z).card) ≤ 12 + discount61 G z := by
    have := low_limit61 G D hn hi (mem_inter.mp hz).1
    unfold mixed61 discount61
    split <;> split <;> omega
  have t := sum_le_sum (s := N G u ∩ Uᶜ) each
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at t
  unfold added61
  omega

lemma mixed_sum61 (D : Data G U) (hn : n = 61) :
    (∑ z ∈ Uᶜ, ∑ u ∈ N G z ∩ U, mixed61 G z u) + (∑ u ∈ U, rebate61 G U u) ≤
      (∑ u ∈ U, charge61 G U u) + ∑ z ∈ Uᶜ, discount61 G z * (N G z ∩ U).card := by
  let H := U.filter (fun x => 11 ≤ (N G x).card)
  have h := sum_le_sum (s := U) (fun _ hu => mixed_at61 G D hn hu)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,
    reverse_edges G U Uᶜ (fun u z => mixed61 G z u),
    reverse_edges G U H (fun u _ => 2 * (triangleDegree G u - 8)),
    reverse_edges G U Uᶜ (fun _ z => discount61 G z)] at h
  refine h.trans (le_of_eq ?_)
  unfold H
  rw [sum_filter,← sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro u _
    rw [← mul_sum]
    unfold charge61
    by_cases hi : 11 ≤ (N G u).card <;> simp [hi]
  apply sum_congr rfl
  intro z _
  rw [sum_const,smul_eq_mul,Nat.mul_comm]

theorem cross_tax61 (D : Data G U) (hn : n = 61) :
    (∑ z ∈ Uᶜ, tariff61 G U z) + (∑ u ∈ U, rebate61 G U u) ≤
      (∑ u ∈ U, charge61 G U u) + (∑ z ∈ Uᶜ, discount61 G z * (N G z ∩ U).card) +
      2 * ∑ u ∈ U, (N G u ∩ Uᶜ).card * mass G U u := by
  have each (z : Fin n) (_hz : z ∈ Uᶜ) :
      tariff61 G U z ≤ (∑ u ∈ N G z ∩ U, mixed61 G z u) + 2 * (∑ u ∈ N G z ∩ U, mass G U u) := by
    by_cases hi : 11 ≤ (N G z).card
    · simp only [tariff61,mixed61,cross,hi,if_true,true_and,← sum_filter,sum_const,smul_eq_mul]
      omega
    simp only [tariff61,hi,if_false,Nat.zero_le]
  have a := sum_le_sum (s := Uᶜ) each
  rw [sum_add_distrib,← mul_sum,reverse_edges G Uᶜ U (fun _ u => mass G U u)] at a
  simp only [sum_const,smul_eq_mul] at a
  have b := mixed_sum61 G D hn
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.cross_tax61
