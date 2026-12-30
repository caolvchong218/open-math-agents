import High13OutsideArithmetic
import High13OutsideWalks

namespace E151Next.Outside.Counting

open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

private noncomputable def uniqueLabel (A : Finset (Fin n)) (z u : Fin n) :=
  (A.filter fun h => (N G z).filter (G.Adj u) = {h}).card

private lemma label_eq (A : Finset (Fin n)) (z u : Fin n) :
    uniqueLabel G A z u = uniqueLabel G A u z := by
  unfold uniqueLabel
  rw [shared_eq G z u]

private lemma labels_row (A B : Finset (Fin n)) (z : Fin n) :
    (∑ h ∈ N G z ∩ A, ((B \ N G z).filter
      (fun u => (N G z).filter (G.Adj u) = {h})).card) =
    ∑ u ∈ B \ N G z, uniqueLabel G A z u := by
  have eq (u : Fin n) (_hu : u ∈ B \ N G z) :
      ((N G z ∩ A).filter fun h => (N G z).filter (G.Adj u) = {h}).card =
        uniqueLabel G A z u := by
    unfold uniqueLabel
    congr 1
    ext h
    constructor
    · intro hq
      obtain ⟨ha,he⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨(mem_inter.mp ha).2,he⟩
    intro hq
    obtain ⟨ha,he⟩ := mem_filter.mp hq
    have hn : h ∈ N G z := (mem_filter.mp (show h ∈ (N G z).filter (G.Adj u)
      by rw [he]; simp)).1
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨hn,ha⟩,he⟩
  rw [← sum_congr rfl eq]
  simp only [card_filter]
  rw [sum_comm]

theorem slot_swap (A B C : Finset (Fin n)) :
    (∑ z ∈ A, ∑ h ∈ N G z ∩ C, ((B \ N G z).filter
      (fun u => (N G z).filter (G.Adj u) = {h})).card) =
    ∑ u ∈ B, ∑ h ∈ N G u ∩ C, ((A \ N G u).filter
      (fun z => (N G u).filter (G.Adj z) = {h})).card := by
  have sd (L : Finset (Fin n)) (z : Fin n) :
      L \ N G z = L.filter (fun w => ¬ G.Adj z w) := by ext; simp [memN]
  simp only [labels_row]
  simp only [sd,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro z _
  rw [G.adj_comm z u,label_eq G C z u]

theorem slot_bound (bad : ¬ G.cliqueTransversalNumber ≤ n - 13) (A B C : Finset (Fin n)) :
    (∑ z ∈ A, ∑ h ∈ N G z ∩ C, ((B \ N G z).filter
      (fun u => (N G z).filter (G.Adj u) = {h})).card) ≤
    ∑ u ∈ B, (N G u ∩ C).card * (13 - (N G u).card) := by
  rw [slot_swap]
  apply sum_le_sum
  intro u _
  rw [Nat.mul_comm]
  exact Labels.singles_cap_raw G bad C A u

theorem weighted (A B : Finset (Fin n)) (f : Fin n → ℕ) :
    (∑ z ∈ A, ∑ u ∈ N G z ∩ B, f u) =
    ∑ u ∈ B, (N G u ∩ A).card * f u := by
  have eq (x : Fin n) (C : Finset (Fin n)) : N G x ∩ C = C.filter (G.Adj x) := by
    ext u
    simp [memN,and_comm]
  simp only [eq,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  trans ∑ z ∈ A, if G.Adj u z then f u else 0
  · exact sum_congr rfl fun z _ => by rw [G.adj_comm]
  rw [← sum_filter,sum_const,smul_eq_mul]

private lemma unique_count (U : Finset (Fin n)) (z u : Fin n) (pos : 0 < c G u z) :
    (c G u z - 2) + 2 = c G u z + uniqueLabel G U z u + uniqueLabel G Uᶜ z u := by
  unfold uniqueLabel
  by_cases h : c G u z = 1
  · obtain ⟨x,hx⟩ := card_eq_one.mp (show ((N G z).filter (G.Adj u)).card = 1 by
      change c G z u = 1
      rw [cc,h])
    have eq (V : Finset (Fin n)) : (V.filter fun w => (N G z).filter (G.Adj u) = {w}) =
        if x ∈ V then {x} else ∅ := by
      ext w
      by_cases hv : x ∈ V <;> simp [hx,hv,eq_comm] <;> aesop
    by_cases xU : x ∈ U <;> simp [h,eq,xU]
  have no (V : Finset (Fin n)) :
      (V.filter fun w => (N G z).filter (G.Adj u) = {w}) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    apply h
    rw [cc]
    exact card_eq_one.mpr ⟨w,(mem_filter.mp hw).2⟩
  rw [no,no,card_empty]
  omega

theorem row_identity
    (diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w)
    {z : Fin n} (hz : z ∉ U) :
    (∑ u ∈ U \ N G z, (c G u z - 2)) + (∑ x ∈ N G z ∩ U, c G x z) +
        2*U.card =
      (∑ x ∈ N G z ∩ U, (N G x ∩ U).card) +
      (∑ w ∈ N G z ∩ Uᶜ, (N G w ∩ U).card) +
      (∑ h ∈ N G z ∩ U, ((U \ N G z).filter
        (fun u => (N G z).filter (G.Adj u) = {h})).card) +
      (∑ h ∈ N G z ∩ Uᶜ, ((U \ N G z).filter
        (fun u => (N G z).filter (G.Adj u) = {h})).card) +
      2*(N G z ∩ U).card := by
  have pos (u : Fin n) (hu : u ∈ U \ N G z) : 0 < c G u z := by
    obtain ⟨hu,nn⟩ := mem_sdiff.mp hu
    obtain ⟨x,ux,zx⟩ := diam u z (fun e => hz (e ▸ hu))
      (fun a => nn ((memN G).mpr a.symm))
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨(memN G).mpr ux,zx⟩⟩
  have h := sum_congr (s₁ := U \ N G z) rfl (fun u hu => unique_count G U z u (pos u hu))
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at h
  have count := card_sdiff_add_card_inter U (N G z)
  rw [inter_comm] at count
  have walk := walk_components G U z
  rw [labels_row,labels_row]
  omega

lemma sum_cut (deg : ∀ x, (N G x).card ≤ 12) (K : CoreData G U) (size : U.card = 20) :
    (∑ z ∈ Uᶜ, (N G z ∩ U).card) + (∑ x ∈ U, outsideShort G U x) = 80 := by
  have h := sum_congr (s₁ := U) rfl (fun _ hx => outside_four G deg K hx)
  rw [sum_add_distrib,sum_const,smul_eq_mul,size,edge_sum] at h
  omega

lemma outside_product (deg : ∀ x, (N G x).card ≤ 12) (U : Finset (Fin n)) (z : Fin n) :
    (N G z ∩ Uᶜ).card * (N G z ∩ U).card +
      (12 - (N G z).card) * (N G z ∩ U).card + Q (N G z ∩ U).card =
    9*(N G z ∩ U).card + 2 := by
  have h := split_degree G U z
  have h2 := deg z
  let t := (N G z ∩ U).card
  have e : (N G z ∩ Uᶜ).card + (12 - (N G z).card) + t = 12 := by
    unfold t
    omega
  have p := congrArg (fun v : ℕ => v * t) e
  simp only [Nat.add_mul] at p
  unfold t at p
  have q := Q_eq (N G z ∩ U).card
  omega

private lemma core_product (deg : ∀ x, (N G x).card ≤ 12) (K : CoreData G U)
    {x : Fin n} (hx : x ∈ U) :
    (N G x ∩ Uᶜ).card * (N G x ∩ U).card +
      (N G x ∩ Uᶜ).card * (13 - (N G x).card) ≤
    9*(N G x ∩ Uᶜ).card + 3*outsideShort G U x := by
  have h := split_degree G U x
  have h2 := deg x
  have h3 := outside_four G deg K hx
  have r : (N G x ∩ Uᶜ).card ≤ 4 := by omega
  interval_cases (N G x ∩ Uᶜ).card <;> omega

theorem total_walk_budget
    (hn : n = 62) (bad : ¬ G.cliqueTransversalNumber ≤ n - 13)
    (diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w)
    (deg : ∀ u, (N G u).card ≤ 12) (K : CoreData G U) (size : U.card = 20) :
    WalkBudget Uᶜ (fun z => (N G z ∩ U).card)
      (fun z => 12 - (N G z).card)
      (fun z => ∑ u ∈ U \ N G z, (c G u z - 2))
      (fun z => ∑ x ∈ N G z ∩ U, c G x z)
      (fun z => ∑ h ∈ N G z ∩ U, ((U \ N G z).filter
        (fun u => (N G z).filter (G.Adj u) = {h})).card)
      (∑ x ∈ U, outsideShort G U x) := by
  have q : (Uᶜ).card = 42 := by rw [card_compl,Fintype.card_fin,size]; omega
  have rows := sum_congr (s₁ := Uᶜ) rfl (fun _ hz =>
    row_identity G diam (U := U) (mem_compl.mp hz))
  simp only [sum_add_distrib,sum_const,smul_eq_mul,q,size,← mul_sum] at rows
  rw [weighted G Uᶜ U,weighted G Uᶜ Uᶜ] at rows
  have j := slot_bound G bad Uᶜ U Uᶜ
  have prod := sum_congr (s₁ := Uᶜ) rfl (fun z _ => outside_product G deg U z)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,q,← mul_sum] at prod
  have core := sum_le_sum (s := U) (fun _ hx => core_product G deg K hx)
  simp only [sum_add_distrib,← mul_sum] at core
  rw [edge_sum G U Uᶜ] at core
  have cut := sum_cut G deg K size
  simp only [WalkBudget]
  omega

end E151Next.Outside.Counting

#print axioms E151Next.Outside.Counting.slot_bound
#print axioms E151Next.Outside.Counting.total_walk_budget
