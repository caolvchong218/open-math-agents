import High14Lower
import High14LowerCycle

namespace E151Next.Frontier14
open E151Bounded SimpleGraph Finset HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.Outside.Counting E151Next.Outside.Joint E151Next.Outside.Labels
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U V : Finset (Fin n)} {z : Fin n}

noncomputable abbrev short14 (U : Finset (Fin n)) (x : Fin n) := 5 - (N G x ∩ Uᶜ).card
noncomputable abbrev square14 (U : Finset (Fin n)) (x : Fin n) :=
  short14 G U x * (short14 G U x - 1)

lemma outside_five (deg : ∀ x, (N G x).card ≤ 13) (K : CoreData G U)
    {x : Fin n} (hx : x ∈ U) : short14 G U x + (N G x ∩ Uᶜ).card = 5 := by
  have := split_degree G U x
  have := inner_eight G K hx
  have := deg x
  unfold short14
  omega

lemma cut_short14 (D : Frontier14.Data G U) :
    (∑ z ∈ Uᶜ, (N G z ∩ U).card) + (∑ u ∈ U, short14 G U u) = 5*U.card := by
  have h := sum_congr (s₁ := U) rfl (fun _ hx =>
    outside_five G (fun y => Nat.le_of_lt_succ (D.degree y)) D.core hx)
  rw [sum_add_distrib,sum_const,smul_eq_mul,edge_sum] at h
  omega

lemma slot_cap14 (bad : ¬ G.cliqueTransversalNumber ≤ n - 14) {h : Fin n} (hn : h ∈ N G z) :
    (slot G V z h).card ≤ 14 - (N G z).card := by
  have safe : Safe G ((N G z).erase h ∪ slot G V z h) := by
    apply join G (neighbourhood G (erase_subset _ _))
      (neighbourhood G (x := h) (fun _ hx => (memN G).mpr (slot_adj G hx).symm))
    intro a ha x hx ax
    exact (mem_erase.mp ha).1 (slot_own G hx (mem_of_mem_erase ha) ax.symm)
  have dis : Disjoint ((N G z).erase h) (slot G V z h) :=
    Finset.disjoint_left.mpr fun _ h t =>
      (mem_sdiff.mp (mem_filter.mp t).1).2 (mem_of_mem_erase h)
  by_contra! big
  obtain ⟨q,hq,inc⟩ := large_set G (d := 13) bad ((N G z).erase h ∪ slot G V z h)
    (by rw [card_union_of_disjoint dis,card_erase_of_mem hn]; omega)
  exact safe q hq inc

theorem singles_cap14 (bad : ¬ G.cliqueTransversalNumber ≤ n - 14) (U V : Finset (Fin n))
    (z : Fin n) :
    (∑ h ∈ N G z ∩ U, ((V \ N G z).filter (fun u => (N G z).filter (G.Adj u) = {h})).card) ≤
      (14 - (N G z).card) * (N G z ∩ U).card := by
  trans ∑ _h ∈ N G z ∩ U, (14 - (N G z).card)
  · exact sum_le_sum fun _ h => slot_cap14 G bad (mem_inter.mp h).1
  simp [Nat.mul_comm]

theorem slot_bound14 (bad : ¬ G.cliqueTransversalNumber ≤ n - 14) (A B C : Finset (Fin n)) :
    (∑ z ∈ A, ∑ h ∈ N G z ∩ C, ((B \ N G z).filter
      (fun u => (N G z).filter (G.Adj u) = {h})).card) ≤
    ∑ u ∈ B, (N G u ∩ C).card * (14 - (N G u).card) := by
  rw [slot_swap]
  apply sum_le_sum
  intro u _
  rw [Nat.mul_comm]
  exact singles_cap14 G bad C A u

private lemma outside_product14 (deg : ∀ x, (N G x).card ≤ 13) (U : Finset (Fin n)) (z : Fin n) :
    (N G z ∩ Uᶜ).card * (N G z ∩ U).card +
      (13 - (N G z).card) * (N G z ∩ U).card + Q (N G z ∩ U).card =
    10*(N G z ∩ U).card + 2 := by
  have h := split_degree G U z
  have h2 := deg z
  let t := (N G z ∩ U).card
  have e : (N G z ∩ Uᶜ).card + (13 - (N G z).card) + t = 13 := by
    unfold t
    omega
  have p := congrArg (fun v : ℕ => v * t) e
  simp only [Nat.add_mul] at p
  unfold t at p
  have q := Q_eq (N G z ∩ U).card
  omega

private lemma core_exact14 (deg : ∀ x, (N G x).card ≤ 13) (K : CoreData G U)
    {x : Fin n} (hx : x ∈ U) :
    (N G x ∩ Uᶜ).card * (N G x ∩ U).card +
      (N G x ∩ Uᶜ).card * (14 - (N G x).card) + square14 G U x =
    9*(N G x ∩ Uᶜ).card + 4*short14 G U x := by
  have h := split_degree G U x
  have h2 := deg x
  have h3 := outside_five G deg K hx
  have r : (N G x ∩ Uᶜ).card ≤ 5 := by omega
  unfold square14 short14
  interval_cases (N G x ∩ Uᶜ).card <;> omega

/-- The quadratic walk bound before evaluation at any particular
support order. The complement size is left as a separate factor. -/
theorem walk14 (D : Frontier14.Data G U) :
    17*(∑ x ∈ U, short14 G U x) + (∑ x ∈ U, square14 G U x) +
      (∑ z ∈ Uᶜ, NearFlow.spill G U z) + (∑ z ∈ Uᶜ, contacts G U z) +
      (∑ z ∈ Uᶜ, (13 - (N G z).card) * (N G z ∩ U).card) +
      (∑ z ∈ Uᶜ, Q (N G z ∩ U).card) + (Uᶜ).card*(2*U.card) ≤
    105*U.card + (Uᶜ).card*2 + (∑ z ∈ Uᶜ, singlesAt G U U z) := by
  have deg (u : Fin n) := Nat.le_of_lt_succ (D.degree u)
  have rows := sum_congr (s₁ := Uᶜ) rfl (fun _ hz =>
    row_identity G D.diam (U := U) (mem_compl.mp hz))
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at rows
  rw [weighted G Uᶜ U,weighted G Uᶜ Uᶜ] at rows
  have j := slot_bound14 G D.fail Uᶜ U Uᶜ
  have prod := sum_congr (s₁ := Uᶜ) rfl (fun z _ => outside_product14 G deg U z)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at prod
  have core := sum_congr (s₁ := U) rfl (fun _ hx => core_exact14 G deg D.core hx)
  simp only [sum_add_distrib,← mul_sum] at core
  rw [edge_sum G U Uᶜ] at core
  have cut := cut_short14 G D
  unfold NearFlow.spill contacts singlesAt Labels.slot
  omega

end E151Next.Frontier14
#print axioms E151Next.Frontier14.walk14
