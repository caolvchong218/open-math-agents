import High13Swap24Mass

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


private noncomputable def mixedPlus (z u : Fin n) :=
  if 11 ≤ (N G z).card ∧ ¬ Bare G z u then (if (N G z).card = 12 then 16 else 12) else 0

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


private lemma cross_extra (U : Finset (Fin n)) (u : Fin n) :
    2 * cross G Uᶜ u ≤ ∑ z ∈ N G u ∩ Uᶜ, triangleDegree G z := by
  unfold cross
  rw [card_filter,mul_sum]
  apply sum_le_sum
  intro z hz
  split
  next h => exact two_triangle G (mem_inter.mp hz).1 h
  simp

private lemma many_high (D : Data G U) {u : Fin n} (hu : u ∈ U) (p : 4 ≤ cross G Uᶜ u) :
    4 ≤ (N G u ∩ U.filter (fun x => 11 ≤ (N G x).card)).card := by
  have h1 := cross_le G D hu
  have h2 := triangle_degree_le G u
  have h3 := D.degree u
  have hd : (N G u).card = 12 := by omega
  have s := single_bound G (h := 13) D.cover u
  rw [hd] at s
  have qe := high_def61 G D hu
  have df : insideDef G U u ≤ shortfall G u :=
    sum_le_sum_of_subset (links_sub G U u)
  have t := triangle_lower G D.core u
  have t1 := cross_extra G U u
  have h := four_exact G (d := 12) D.fail hd
  have h4 := triangle_loss_eq G D.core u
  have terms : (∑ x ∈ N G u, (N G x).card) + shortfall G u = 144 := by
    unfold shortfall
    rw [← sum_add_distrib]
    trans ∑ _x ∈ N G u, (12 : ℕ)
    · exact sum_congr rfl fun x _ => Nat.add_sub_of_le (Nat.lt_succ_iff.mp (D.degree x))
    simp [hd]
  have strong := D.strong u hu
  have eight := D.core.eight u hu
  have hn := D.order
  omega


noncomputable def charge24 (U : Finset (Fin n)) (u : Fin n) :=
  if 11 ≤ (N G u).card then
    4 * insideDef G U u + 2 * cross G Uᶜ u +
    2 * (∑ v ∈ N G u ∩ U, (triangleDegree G v - 8))
  else 16 * (N G u ∩ Uᶜ).card

lemma poor_debit (U : Finset (Fin n)) (u : Fin n) :
    2 * nearPoor G U u ≤ insideDef G U u := by
  let T := (links G U u).filter (Poor G U)
  have le (x : Fin n) (hx : x ∈ T) : 2 ≤ 12 - (N G x).card := by
    rw [(mem_filter.mp hx).2.1]
  have h : (∑ _x ∈ T, (2 : ℕ)) ≤ insideDef G U u :=
    (sum_le_sum le).trans (sum_le_sum_of_subset (filter_subset _ _))
  rw [sum_const,smul_eq_mul,Nat.mul_comm] at h
  exact h

private lemma mixed_high24 (D : Data G U) (hn : n = 61) (hm : U.card = 24) {u : Fin n} (hu : u ∈ U) :
    (∑ z ∈ N G u ∩ Uᶜ, mixedPlus G z u) + 6 * nearPoor G U u ≤
      4 * insideDef G U u + 6 * cross G Uᶜ u + ∑ _v ∈ N G u ∩ U.filter (fun x => 11 ≤ (N G x).card),
        2 * (triangleDegree G u - 8) := by
  let H := U.filter (fun x => 11 ≤ (N G x).card)
  have a : (∑ z ∈ N G u ∩ Uᶜ, mixedPlus G z u) ≤ 16 * cross G Uᶜ u := by
    unfold cross
    rw [card_filter,mul_sum]
    apply sum_le_sum
    intro z _
    have rev : Bare G z u ↔ Bare G u z := ⟨bare_reverse G,bare_reverse G⟩
    unfold mixedPlus
    rw [rev]
    by_cases b : Bare G u z
    · simp [b]
    simp only [b,not_false_eq_true,and_true,if_true]
    split_ifs <;> omega
  rw [sum_const,smul_eq_mul]
  have deflow := high_def61 G D hu
  have p := cross_le G D hu
  have cap : cross G Uᶜ u ≤ 4 := by
    have := D.degree u
    have := triangle_degree_le G u
    omega
  have h := Nat.mul_le_mul_left (N G u ∩ H).card (Nat.mul_le_mul_left 2 p)
  unfold H at h
  have pay := poor_debit G U u
  have paycap : cross G Uᶜ u = 0 ∨ nearPoor G U u ≤ 4 :=
    or_iff_not_imp_left.mpr fun h => poor_count G D hn hm u (Nat.pos_of_ne_zero h) hu
  have big := many_high G D hu
  have use : cross G Uᶜ u < 4 ∨ 4 ≤ (N G u ∩ U.filter (fun x => 11 ≤ (N G x).card)).card :=
    or_iff_not_imp_left.mpr fun n => big (le_of_not_gt n)
  interval_cases cross G Uᶜ u <;> norm_num at h <;> omega

private lemma mixed_at24 (D : Data G U) (hn : n = 61) (hm : U.card = 24) {u : Fin n} (hu : u ∈ U) :
    (∑ z ∈ N G u ∩ Uᶜ, mixedPlus G z u) + rebatePlus G U u + shared24 G U u ≤
      (if 11 ≤ (N G u).card then 4 * insideDef G U u + 6 * cross G Uᶜ u else 16 * (N G u ∩ Uᶜ).card + 4 * cross G Uᶜ u) +
      (∑ _v ∈ N G u ∩ U.filter (fun x => 11 ≤ (N G x).card), 2 * (triangleDegree G u - 8)) +
      ∑ z ∈ N G u ∩ Uᶜ, discount61 G z := by
  unfold rebatePlus shared24
  by_cases hi : 11 ≤ (N G u).card
  · simp only [hi,if_true,add_zero]
    exact (mixed_high24 G D hn hm hu).trans (Nat.le_add_right _ _)
  simp only [hi,if_false,add_zero]
  have each (z : Fin n) (hz : z ∈ N G u ∩ Uᶜ) :
      mixedPlus G z u + 4 * (12 - (N G z).card) ≤ 16 + discount61 G z := by
    have := low_limit61 G D hn hi (mem_inter.mp hz).1
    unfold mixedPlus discount61
    split_ifs <;> omega
  have t := sum_le_sum (s := N G u ∩ Uᶜ) each
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at t
  unfold addedPlus
  omega

lemma mixed_sum24 (D : Data G U) (hn : n = 61) (hm : U.card = 24) :
    (∑ z ∈ Uᶜ, ∑ u ∈ N G z ∩ U, mixedPlus G z u) + (∑ u ∈ U, rebatePlus G U u) + (∑ u ∈ U, shared24 G U u) ≤
      ((∑ u ∈ U, charge24 G U u) + 4 * (∑ u ∈ U, cross G Uᶜ u)) + ∑ z ∈ Uᶜ, discount61 G z * (N G z ∩ U).card := by
  let H := U.filter (fun x => 11 ≤ (N G x).card)
  have h := sum_le_sum (s := U) (fun _ hu => mixed_at24 G D hn hm hu)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    reverse_edges G U Uᶜ (fun u z => mixedPlus G z u),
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

theorem cross_tax24 (D : Data G U) (hn : n = 61) (hm : U.card = 24) :
    (∑ z ∈ Uᶜ, tariffPlus G U z) + (∑ u ∈ U, rebatePlus G U u) + (∑ u ∈ U, shared24 G U u) ≤
      (∑ u ∈ U, charge24 G U u) + 4 * (∑ z ∈ Uᶜ, cross G U z) + (∑ z ∈ Uᶜ, discount61 G z * (N G z ∩ U).card) +
      4 * ∑ u ∈ U, (N G u ∩ Uᶜ).card * (bareCore G U u - 1) := by
  have each (z : Fin n) (_hz : z ∈ Uᶜ) :
      tariffPlus G U z ≤ (∑ u ∈ N G z ∩ U, mixedPlus G z u) + 4 * (∑ u ∈ N G z ∩ U, (bareCore G U u - 1)) := by
    by_cases hi : 11 ≤ (N G z).card
    · simp only [tariffPlus,mixedPlus,cross,hi,if_true,true_and,← sum_filter,sum_const,smul_eq_mul]
      rw [Nat.mul_comm (if (N G z).card = 12 then 16 else 12)]
    simp only [tariffPlus,hi,if_false,Nat.zero_le]
  have a := sum_le_sum (s := Uᶜ) each
  rw [sum_add_distrib,← mul_sum,reverse_edges G Uᶜ U (fun _ u => bareCore G U u - 1)] at a
  simp only [sum_const,smul_eq_mul] at a
  have b := mixed_sum24 G D hn hm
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
#print axioms E151Next.NearFlow.cross_tax24
