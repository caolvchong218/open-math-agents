import High14Upper74FlatColumn
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Labels E151Next.Outside.Global E151Next.Outside.Joint E151Next.Outside.Counting
namespace Every
variable {z : Fin n}

private lemma common (u v : Fin n) : c G u v = (N G u ∩ N G v).card := by
  unfold c
  apply congrArg Finset.card
  ext w
  simp [memN]

/-- If all exterior neighbours of z are retained, only the discarded
core neighbours and the original deficit are available as free slots. -/
private lemma vacancy (D : Frontier14.Data G U) (z h : Fin n)
    (Z : Finset (Fin n)) (sub : Z ⊆ U)
    (empty : ∀ u ∈ Z, N G u ∩ (N G z ∩ Uᶜ) = ∅) :
    (N G h ∩ Z).card ≤ (N G z ∩ U).card + (13 - (N G z).card) := by
  let R := N G z ∩ Uᶜ
  let L := N G h ∩ Z
  have safe : Safe G (R ∪ L) := by
    apply join G (neighbourhood G (x := z) inter_subset_left)
      (neighbourhood G (x := h) inter_subset_left)
    intro a ha u hu au
    have m : a ∈ N G u ∩ (N G z ∩ Uᶜ) := mem_inter.mpr ⟨(memN G).mpr au.symm, ha⟩
    rw [empty u (mem_inter.mp hu).2] at m
    simp at m
  have dis : Disjoint R L := Finset.disjoint_left.mpr fun _ h₁ h₂ =>
    mem_compl.mp (mem_inter.mp h₁).2 (sub (mem_inter.mp h₂).2)
  have p := split_degree G U z
  by_contra! big
  obtain ⟨q,hq,inc⟩ := large_set G (d := 13) D.fail (R ∪ L) (by
    rw [card_union_of_disjoint dis]
    unfold L R
    omega)
  exact safe q hq inc

/-- An upper bound on the incidence from retained columns, including
zero columns. This is useful at four labels and deficiency two. -/
theorem pressure (D : Frontier14.Data G U) (z : Fin n) :
    18*(N G z ∩ U).card + 2*NearFlow.rough G U z + (received G U z).card ≤
      2*U.card + 2*spill G U z + 2*contacts G U z +
        (N G z ∩ U).card * ((N G z ∩ U).card + (13 - (N G z).card)) := by
  let A := U \ N G z
  let T := N G z ∩ U
  let R := N G z ∩ Uᶜ
  let Z := A.filter fun u => N G u ∩ R = ∅
  have lo (h : Fin n) (hh : h ∈ T) : 8 + bareCore G U h ≤ (N G h ∩ A).card + c G h z := by
    have eight := D.core.eight h (mem_inter.mp hh).2
    have gap := gap_card G U h
    have β := bare_gap G U h
    have part := card_sdiff_add_card_inter (N G h ∩ U) (N G z)
    have eq : (N G h ∩ U) \ N G z = N G h ∩ A := by
      ext u
      simp only [A,mem_sdiff,mem_inter,and_assoc]
    rw [eq] at part
    have le := card_le_card (show (N G h ∩ U) ∩ N G z ⊆ N G h ∩ N G z from
      fun _ hx => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1,(mem_inter.mp hx).2⟩)
    rw [common]
    omega
  have source := sum_le_sum lo
  rw [sum_add_distrib,sum_const, smul_eq_mul, sum_add_distrib, edge_sum G T A] at source
  have vacant := sum_le_sum (s := T) fun h _ =>
    vacancy G D z h Z (fun _ hz => (mem_sdiff.mp (mem_filter.mp hz).1).1)
      (fun _ hz => (mem_filter.mp hz).2)
  rw [edge_sum, sum_const, smul_eq_mul] at vacant
  have row (u : Fin n) (hu : u ∈ A) :
      2*(N G u ∩ T).card + (if u ∈ received G U z then 1 else 0) ≤
      2 + 2*(c G u z - 2) + (if u ∈ Z then (N G u ∩ T).card else 0) := by
    have part : (N G u ∩ T).card + (N G u ∩ R).card = c G u z := by
      rw [common, ← inter_assoc, ← inter_assoc]
      have e : (N G u ∩ N G z) ∩ Uᶜ = (N G u ∩ N G z) \ U := by ext x; simp [and_assoc]
      rw [e,add_comm]
      exact card_sdiff_add_card_inter _ _
    have bit : (if u ∈ received G U z then 1 else 0) ≤ 1 := by split <;> omega
    have arr : (if u ∈ received G U z then 1 else 0) = 0 ∨ c G u z = 1 := by
      split
      · next ur =>
          obtain ⟨_,x,_,_,e⟩ := active_in G (received_sub G U z ur)
          right
          rw [cc G u z]
          unfold c
          rw [e,card_singleton]
      · exact Or.inl rfl
    by_cases hz : u ∈ Z
    · rw [if_pos hz]
      omega
    rw [if_neg hz]
    have pos : 0 < (N G u ∩ R).card :=
      card_pos.mpr (nonempty_iff_ne_empty.mpr fun e => hz (mem_filter.mpr ⟨hu,e⟩))
    omega
  have upper := sum_le_sum row
  have za : A.filter (fun u => u ∈ Z) = Z :=
    Finset.Subset.antisymm (fun _ h => (mem_filter.mp h).2)
      (fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,h⟩)
  have ra : A.filter (fun u => u ∈ received G U z) = received G U z :=
    Finset.Subset.antisymm (fun _ h => (mem_filter.mp h).2)
      (fun _ h => mem_filter.mpr ⟨(active_in G (received_sub G U z h)).1,h⟩)
  rw [sum_add_distrib,← mul_sum,← card_filter,ra,sum_add_distrib,sum_add_distrib,
    ← sum_filter,za,sum_const,smul_eq_mul,← mul_sum] at upper
  have size : A.card + T.card = U.card := by
    unfold T
    rw [inter_comm]
    exact card_sdiff_add_card_inter _ _
  change (∑ y ∈ Z, (N G y ∩ T).card) ≤ T.card * (T.card + (13 - (N G z).card)) at vacant
  change 18*T.card + 2*(∑h ∈ T, bareCore G U h) + _ ≤ 2*U.card + 2*(∑ u ∈ A, (c G u z - 2)) +
    2*(∑ h ∈ T, c G h z) + T.card * (T.card + (13 - (N G z).card))
  omega

end Every
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.Every.pressure
