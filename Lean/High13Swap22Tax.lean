import High13Swap22Base

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


private noncomputable def mixedLocal22 (z u : Fin n) :=
  if ¬ Bare G z u then (if 11 ≤ (N G z).card then 16 else 4) else 0

private lemma low_limit22 (D : Data G U) (hn : n = 61) {u z : Fin n}
    (low : ¬ 11 ≤ (N G u).card) (hz : z ∈ N G u) : 7 ≤ (N G z).card := by
  have hb : 2*n + (N G z).card ^ 2 + linkSum G z + excess G z + shortfall G z ≤
      2 + 26 * (N G z).card := budget G (h := 13) D.cover D.diam D.degree z
  have a : 12 - (N G u).card ≤ shortfall G z :=
    single_le_sum (f := fun x => 12 - (N G x).card) (fun _ _ => Nat.zero_le _)
      ((memN G).mpr ((memN G).mp hz).symm)
  by_contra! small
  generalize (N G z).card = d at small hb
  interval_cases d <;> omega

private lemma high_def22 (D : Data G U) {u : Fin n} (hu : u ∈ U) :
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



private lemma fee_bound22 (U : Finset (Fin n)) (u : Fin n) :
    (∑ v ∈ links G U u, fee23 G U v) + 4 * (links G U u).card ≤
       2 * insideDef G U u + 7 * nearPoor G U u +
       4 * (N G u ∩ U.filter (fun x => 11 ≤ (N G x).card)).card := by
  have sub : (links G U u).filter (fun v => 11 ≤ (N G v).card) ⊆
      N G u ∩ U.filter (fun x => 11 ≤ (N G x).card) := by
    intro v hv
    obtain ⟨l,h⟩ := mem_filter.mp hv
    exact mem_inter.mpr ⟨links_sub G U u l,mem_filter.mpr ⟨links_core G U u l,h⟩⟩
  have fee (v : Fin n) (_hv : v ∈ links G U u) :
      fee23 G U v + 4 ≤ 2 * (12 - (N G v).card) + (if Poor G U v then 7 else 0) +
        (if 11 ≤ (N G v).card then 4 else 0) := by
    unfold fee23 Poor
    split_ifs <;> omega
  have sum := sum_le_sum (s := links G U u) fee
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,← mul_sum] at sum
  have := card_le_card sub
  have eta : ((links G U u).filter (fun v => Poor G U v)).card = nearPoor G U u := rfl
  unfold insideDef
  omega

private lemma fee_small22 (U : Finset (Fin n)) (u : Fin n) :
    (∑ v ∈ links G U u, fee23 G U v) ≤ 2 * insideDef G U u + 3 * nearPoor G U u := by
  have fee (v : Fin n) (_hv : v ∈ links G U u) :
      fee23 G U v ≤ 2 * (12 - (N G v).card) + (if Poor G U v then 3 else 0) := by
    unfold fee23 Poor
    split_ifs <;> omega
  have sum := sum_le_sum (s := links G U u) fee
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,← mul_sum] at sum
  have eta : ((links G U u).filter (fun v => Poor G U v)).card = nearPoor G U u := rfl
  unfold insideDef
  omega

private lemma mixed_high22 (D : Data G U) (hn : n = 61) (hm : 21 ≤ U.card ∧ U.card ≤ 22) (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) {u : Fin n} (hu : u ∈ U) :
    (∑ z ∈ N G u ∩ Uᶜ, mixedLocal22 G z u) + (∑ v ∈ links G U u, fee23 G U v) ≤
      4 * insideDef G U u + 6 * cross G Uᶜ u + ∑ _v ∈ N G u ∩ U.filter (fun x => 11 ≤ (N G x).card),
        2 * (triangleDegree G u - 8) := by
  let H := U.filter (fun x => 11 ≤ (N G x).card)
  have a : (∑ z ∈ N G u ∩ Uᶜ, mixedLocal22 G z u) ≤ 16 * cross G Uᶜ u := by
    unfold cross
    rw [card_filter,mul_sum]
    apply sum_le_sum
    intro z _
    have rev : Bare G z u ↔ Bare G u z := ⟨bare_reverse G,bare_reverse G⟩
    unfold mixedLocal22
    rw [rev]
    by_cases b : Bare G u z
    · simp [b]
    simp only [b,not_false_eq_true,if_true]
    split_ifs <;> omega
  rw [sum_const,smul_eq_mul]
  have deflow := high_def22 G D hu
  have p := cross_le G D hu
  have cap : cross G Uᶜ u ≤ 4 := by
    have := D.degree u
    have := triangle_degree_le G u
    omega
  have h := Nat.mul_le_mul_left (N G u ∩ H).card (Nat.mul_le_mul_left 2 p)
  unfold H at h
  have pay := poor_debit G U u

  have lin := fee_bound22 G U u
  have le := fee_small22 G U u
  have eight := D.core.eight u hu
  have ca := share_count22 G D hn hm hu
  have d := D.degree u
  have t := triangle_degree_le G u
  have use : cross G Uᶜ u < 3 ∨ nearPoor G U u ≤ 3 ∧ cross G Uᶜ u ≤ 3 ∨
      5 ≤ (N G u ∩ U.filter (fun x => 11 ≤ (N G x).card)).card := by
    by_cases sm : cross G Uᶜ u < 3
    · exact Or.inl sm
    right
    by_cases hd : (N G u).card = 12
    · have df : insideDef G U u ≤ shortfall G u := sum_le_sum_of_subset (links_sub G U u)
      have lim := full_limit23 G D (U := U) hd
      have pt := point u hu
      right
      omega
    left
    have := split_degree G U u
    have := inner_eight G D.core hu
    unfold localBill outsideShort at ca
    omega
  interval_cases cross G Uᶜ u <;> norm_num at h <;> omega

private lemma mixed_at22 (D : Data G U) (hn : n = 61) (hm : 21 ≤ U.card ∧ U.card ≤ 22) (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) {u : Fin n} (hu : u ∈ U) :
    (∑ z ∈ N G u ∩ Uᶜ, mixedLocal22 G z u) + rebatePlus G U u + shared23 G U u ≤
      (if 11 ≤ (N G u).card then 4 * insideDef G U u + 6 * cross G Uᶜ u else 16 * (N G u ∩ Uᶜ).card + 4 * cross G Uᶜ u) +
      (∑ _v ∈ N G u ∩ U.filter (fun x => 11 ≤ (N G x).card), 2 * (triangleDegree G u - 8)) +
      ∑ z ∈ N G u ∩ Uᶜ, discount61 G z := by
  unfold rebatePlus shared23
  by_cases hi : 11 ≤ (N G u).card
  · simp only [hi,if_true,add_zero]
    exact (mixed_high22 G D hn hm point hu).trans (Nat.le_add_right _ _)
  simp only [hi,if_false,add_zero]
  have each (z : Fin n) (hz : z ∈ N G u ∩ Uᶜ) :
      mixedLocal22 G z u + 4 * (12 - (N G z).card) ≤ 16 + discount61 G z + (if ¬ Bare G u z then 4 else 0) := by
    have := low_limit22 G D hn hi (mem_inter.mp hz).1
    have rev : Bare G z u ↔ Bare G u z := ⟨bare_reverse G,bare_reverse G⟩
    unfold mixedLocal22 discount61
    rw [rev]
    split_ifs <;> omega
  have t := sum_le_sum (s := N G u ∩ Uᶜ) each
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul] at t
  unfold cross
  unfold addedPlus
  omega

lemma mixed_sum22 (D : Data G U) (hn : n = 61) (hm : 21 ≤ U.card ∧ U.card ≤ 22) (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) :
    (∑ z ∈ Uᶜ, ∑ u ∈ N G z ∩ U, mixedLocal22 G z u) + (∑ u ∈ U, rebatePlus G U u) + (∑ u ∈ U, shared23 G U u) ≤
      ((∑ u ∈ U, charge24 G U u) + 4 * (∑ u ∈ U, cross G Uᶜ u)) + ∑ z ∈ Uᶜ, discount61 G z * (N G z ∩ U).card := by
  let H := U.filter (fun x => 11 ≤ (N G x).card)
  have h := sum_le_sum (s := U) (fun _ hu => mixed_at22 G D hn hm point hu)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    reverse_edges G U Uᶜ (fun u z => mixedLocal22 G z u),
    reverse_edges G U H (fun u _ => 2 * (triangleDegree G u - 8)),
    reverse_edges G U Uᶜ (fun _ z => discount61 G z)] at h
  refine h.trans (le_of_eq ?_)
  unfold H
  rw [sum_filter,← sum_add_distrib,mul_sum,← sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro u _
    rw [← mul_sum]
    unfold charge24
    by_cases hi : 11 ≤ (N G u).card <;> simp [hi] <;> omega
  apply sum_congr rfl
  intro z _
  rw [sum_const,smul_eq_mul,Nat.mul_comm]

theorem cross_tax22 (D : Data G U) (hn : n = 61) (hm : 21 ≤ U.card ∧ U.card ≤ 22) (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) :
    (∑ z ∈ Uᶜ, (tariffPlus G U z + (if (N G z).card = 12 then 0 else 4 * cross G U z))) + (∑ u ∈ U, rebatePlus G U u) + (∑ u ∈ U, shared23 G U u) ≤
      (∑ u ∈ U, charge24 G U u) + 4 * (∑ z ∈ Uᶜ, cross G U z) + (∑ z ∈ Uᶜ, discount61 G z * (N G z ∩ U).card) +
      4 * ∑ u ∈ U, (N G u ∩ Uᶜ).card * (bareCore G U u - 1) := by
  have each (z : Fin n) (_hz : z ∈ Uᶜ) :
      tariffPlus G U z + (if (N G z).card = 12 then 0 else 4 * cross G U z) ≤ (∑ u ∈ N G z ∩ U, mixedLocal22 G z u) + 4 * (∑ u ∈ N G z ∩ U, (bareCore G U u - 1)) := by
    by_cases hi : 11 ≤ (N G z).card
    · by_cases full : (N G z).card = 12 <;>
        simp only [tariffPlus,mixedLocal22,cross,hi,full,show (11:ℕ) ≤ 12 by decide,if_true,if_false,← sum_filter,sum_const,smul_eq_mul] <;> omega
    have non : (N G z).card ≠ 12 := by omega
    simp only [tariffPlus,mixedLocal22,cross,hi,non,if_false,← sum_filter,sum_const,smul_eq_mul,zero_add]
    omega
  have a := sum_le_sum (s := Uᶜ) each
  conv_rhs at a =>
    rw [sum_add_distrib,← mul_sum,reverse_edges G Uᶜ U (fun _ u => bareCore G U u - 1)]
  simp only [sum_const,smul_eq_mul] at a
  have b := mixed_sum22 G D hn hm point
  have flip : (∑ z ∈ Uᶜ, cross G U z) = ∑ u ∈ U, cross G Uᶜ u := by
    unfold cross
    simp only [card_filter]
    rw [reverse_edges G Uᶜ U (fun z v => if ¬ Bare G z v then 1 else 0)]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro z _
    have eq : Bare G z v ↔ Bare G v z := ⟨bare_reverse G,bare_reverse G⟩
    simp only [eq]
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.cross_tax22
