import High14LowerPair

namespace E151Next.Frontier14
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.Outside.Counting
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

lemma rich14 {z a : Fin n} (ha : a ∈ N G z ∩ U)
    (many : ∀ b ∈ U, 2 ≤ ((N G a ∩ U).filter (G.Adj b)).card) :
    2 * (N G z ∩ U).card ≤ 2 + ∑ x ∈ U, repeats G (N G x ∩ U) z := by
  let J := (N G z ∩ U).erase a
  let X := N G a ∩ U
  have low : 2 * J.card ≤ ∑ x ∈ X, (N G x ∩ J).card := by
    rw [edge_sum]
    trans ∑ _b ∈ J, (2 : ℕ)
    · simp [Nat.mul_comm]
    apply sum_le_sum
    intro b hb
    have e : N G b ∩ X = (N G a ∩ U).filter (G.Adj b) := by
      ext x
      simp [X,memN,and_comm]
    rw [e]
    exact many b (mem_inter.mp (mem_of_mem_erase hb)).2
  have upper : (∑ x ∈ X, (N G x ∩ J).card) ≤ ∑ x ∈ U, repeats G (N G x ∩ U) z := by
    refine le_trans ?_ (sum_le_sum_of_subset (show X ⊆ U from inter_subset_right)
      (f := fun x => repeats G (N G x ∩ U) z))
    apply sum_le_sum
    intro x hx
    have ax := (memN G).mp (mem_inter.mp hx).1
    have am : a ∈ N G z ∩ (N G x ∩ U) := mem_inter.mpr
      ⟨(mem_inter.mp ha).1, mem_inter.mpr ⟨(memN G).mpr ax.symm,(mem_inter.mp ha).2⟩⟩
    have e : N G x ∩ J = (N G z ∩ (N G x ∩ U)).erase a := by
      ext y
      simp only [J,mem_inter,mem_erase]
      tauto
    unfold repeats
    rw [e,card_erase_of_mem am]
  have sz : J.card + 1 = (N G z ∩ U).card := card_erase_add_one ha
  omega

lemma double14 (common : Slope.Joined G U)
    (many : ∀ a ∈ U, short14 G U a = 0 →
      ∀ b ∈ U, 2 ≤ ((N G a ∩ U).filter (G.Adj b)).card) (z : Fin n) :
    2 * (N G z ∩ U).card ≤ 2 + (∑ x ∈ U, repeats G (N G x ∩ U) z) +
      ∑ a ∈ N G z ∩ U, short14 G U a := by
  by_cases ex : ∃ a ∈ N G z ∩ U, short14 G U a = 0
  · obtain ⟨a,ha,low⟩ := ex
    exact (rich14 G ha (many a (mem_inter.mp ha).2 low)).trans (Nat.le_add_right _ _)
  push Not at ex
  have rem : (N G z ∩ U).card ≤ ∑ a ∈ N G z ∩ U, short14 G U a := by
    trans ∑ _a ∈ N G z ∩ U, (1 : ℕ)
    · simp
    exact sum_le_sum fun a ha => by have := ex a ha; omega
  have := common_repeats G common z
  omega

lemma double_cost14 (D : Frontier14.Data G U) (bound : U.card + 55 ≤ n)
    (common : Slope.Joined G U)
    (many : ∀ a ∈ U, short14 G U a = 0 →
      ∀ b ∈ U, 2 ≤ ((N G a ∩ U).filter (G.Adj b)).card) :
    n * U.card ≤ U.card * (U.card + 46) + 2*n := by
  have count := sum_le_sum (s := U) (local_cost14 G D bound)
  unfold burden14 at count
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at count
  have pay : 8 * (∑ x ∈ U, short14 G U x) ≤ ∑ v ∈ U, ∑ x ∈ N G v ∩ U, short14 G U x := by
    rw [weighted G U U, mul_sum]
    exact sum_le_sum fun _ h => Nat.mul_le_mul_right _ (inner_eight G D.core h)
  have cols := sum_le_sum (s := Uᶜ) fun z _ => double14 G common many z
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,
    sum_comm (s := Uᶜ) (t := U)] at cols
  have tax : (∑ z ∈ Uᶜ, ∑ x ∈ N G z ∩ U, short14 G U x) ≤ 5 * ∑ x ∈ U, short14 G U x := by
    rw [weighted G Uᶜ U,mul_sum]
    apply sum_le_sum
    intro x hx
    have := outside_five G (fun v => Nat.le_of_lt_succ (D.degree v)) D.core hx
    exact Nat.mul_le_mul_right _ (by omega)
  have cut := cut_short14 G D
  have sz := card_le_univ U
  rw [Fintype.card_fin] at sz
  rw [card_compl,Fintype.card_fin] at cols
  rw [Nat.mul_comm n U.card, Nat.mul_add]
  omega

variable (E : SimpleGraph (Fin n))

theorem lower20_74 (D : Frontier14.Data G U) (hn : 74 ≤ n)
    (sub : E ≤ G) (no : ¬ HasHit E) (minimal : ∀ F, F < E → HasHit F)
    (inside : ∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ links G U u)
    (out : ∀ v ∉ U, N E v = ∅) : 20 ≤ U.card := by
  by_contra! small
  have lo := minimal_order17 G E U sub no minimal inside out
  have size : U.card ≤ 19 := by omega
  have ins (u : Fin n) (hu : u ∈ U) : 8 ≤ (N E u).card ∧ N E u ⊆ U :=
    ⟨(inside u hu).1,(inside u hu).2.trans (links_core G U u)⟩
  have common : Slope.Joined G U := by
    intro a ha b hb ab
    obtain ⟨x,xu,ax,bx⟩ := small_common E no minimal size ins out ha hb ab
    exact ⟨x,xu,sub ax,sub bx⟩
  have line := global_cost14 G D (by omega) common
  have cap : (∑ x ∈ U, short14 G U x) ≤ 3 := by
    rcases (show U.card = 17 ∨ U.card = 18 ∨ U.card = 19 by omega) with h|h|h <;>
      rw [h] at line <;> omega
  have many (x : Fin n) (hx : x ∈ U) (lo : short14 G U x = 0) (y : Fin n) (hy : y ∈ U) :=
    low_pair G E D sub no minimal inside out cap size hx hy lo
  have final := double_cost14 G D (by omega) common many
  rcases (show U.card = 17 ∨ U.card = 18 ∨ U.card = 19 by omega) with h|h|h <;>
    rw [h] at final <;> omega

end E151Next.Frontier14
#print axioms E151Next.Frontier14.lower20_74
