import High13SwapGlobalDefs

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

private lemma cross_flip (U : Finset (Fin n)) :
    (∑ z ∈ Uᶜ, cross G U z) = ∑ v ∈ U, cross G Uᶜ v := by
  unfold cross
  simp only [card_filter]
  rw [reverse_edges G Uᶜ U (fun z v => if ¬ Bare G z v then 1 else 0)]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro z _
  have eq : Bare G z v ↔ Bare G v z := ⟨bare_reverse G,bare_reverse G⟩
  simp only [eq]

/-- A vertex with fewer than four high core neighbours has at least
five deficient links. Their total degree deficit is at least ten. -/
private lemma high_shortage (D : Data G U) {v : Fin n} (hv : v ∈ U)
    (small : (N G v ∩ U.filter (fun x => 11 ≤ (N G x).card)).card < 4) :
    10 ≤ insideDef G U v := by
  let H := U.filter (fun x => 11 ≤ (N G x).card)
  let L := links G U v \ H
  have low (x : Fin n) (hx : x ∈ L) : 2 ≤ 12 - (N G x).card := by
    obtain ⟨xl,miss⟩ := mem_sdiff.mp hx
    have h : ¬ 11 ≤ (N G x).card :=
      fun b => miss (mem_filter.mpr ⟨links_core G U v xl,b⟩)
    omega
  have sub : links G U v ∩ H ⊆ N G v ∩ H :=
    inter_subset_inter (links_sub G U v) (Subset.refl _)
  have hs := (card_le_card sub).trans_lt small
  have size : L.card + (links G U v ∩ H).card = (links G U v).card :=
    card_sdiff_add_card_inter _ _
  have sum : (∑ _x ∈ L, (2 : ℕ)) ≤ insideDef G U v :=
    (sum_le_sum low).trans (sum_le_sum_of_subset sdiff_subset)
  rw [sum_const,smul_eq_mul] at sum
  have := D.core.eight v hv
  omega

theorem cross_tax (D : Data G U) :
    4*(∑ z ∈ Uᶜ, cross G U z) ≤
    ∑ u ∈ U, (if 11 ≤ (N G u).card then
      2*insideDef G U u + (∑ v ∈ N G u ∩ U, (triangleDegree G v - 8))
      else 4*cross G Uᶜ u) := by
  let H := U.filter (fun x => 11 ≤ (N G x).card)
  let own := fun u => if 11 ≤ (N G u).card then 2*insideDef G U u else 4*cross G Uᶜ u
  have row (v : Fin n) (hv : v ∈ U) :
      4*cross G Uᶜ v ≤ own v + ∑ _x ∈ N G v ∩ H, (triangleDegree G v - 8) := by
    rw [sum_const,smul_eq_mul]
    unfold own
    split
    · have cap : cross G Uᶜ v ≤ triangleDegree G v - 8 := by
        unfold cross
        rw [card_filter]
        exact triangle_cross G D hv
      rcases le_or_gt 4 (N G v ∩ H).card with many|few
      · exact (Nat.mul_le_mul many cap).trans (Nat.le_add_left _ _)
      have hi := high_shortage G D hv few
      have tri := triangle_degree_le G v
      have hd := D.degree v
      omega
    exact Nat.le_add_right _ _
  have h := sum_le_sum (s := U) row
  rw [← mul_sum,sum_add_distrib,
    ← reverse_edges G H U (fun _ v => triangleDegree G v - 8)] at h
  rw [cross_flip]
  refine h.trans (le_of_eq ?_)
  unfold H
  rw [sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  unfold own
  split <;> simp

end E151Next.NearFlow

#print axioms E151Next.NearFlow.cross_tax
