import High14LowerRegular
import High14Upper74WideMatching
import High14BranchSix
import High14Upper74BendLabel

namespace E151Next.Frontier14.Slope.Single
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside E151Next.Outside.Joint
open E151Next.Outside.Counting E151Next.Outside.Labels
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

theorem repetitions (D : Data G U) (hn : n = 74) (hm : U.card = 21)
    (four : (∑ x ∈ U, bareCore G U x) = 4)
    (profile : ∀ u ∈ U, (N G u).card = 13 ∧ (N G u ∩ U).card = 8 + bareCore G U u ∧
      (links G U u).card = 8) :
    (∀ u ∈ U, rough G U u + (∑ z ∈ Uᶜ, repeats G (N G u ∩ U) z) ≤ 4 + bareCore G U u) ∧
    (∑ z ∈ Uᶜ, ∑ u ∈ U, repeats G (N G u ∩ U) z) ≤ 52 := by
  have short (x : Fin n) (xu : x ∈ U) : short14 G U x = bareCore G U x := by
    have := split_degree G U x
    obtain ⟨hd,hk,_⟩ := profile x xu
    unfold short14
    omega
  have localCap (u : Fin n) (hu : u ∈ U) :
      rough G U u + (∑ z ∈ Uᶜ, repeats G (N G u ∩ U) z) ≤ 4 + bareCore G U u := by
    have s := (profile u hu).2.1
    have cap := match_cap G D hn hm.le hu
    have safe : Safe G (N G u ∩ U) := neighbourhood G inter_subset_left
    have eq := burden14_identity G (fun x => Nat.le_of_lt_succ (D.degree x)) D.core
      (show N G u ∩ U ⊆ U from inter_subset_right)
    have flip : (∑ x ∈ N G u ∩ U, short14 G U x) = rough G U u :=
      sum_congr rfl fun x hx => short x (mem_inter.mp hx).2
    unfold burden14 at eq
    rw [flip] at eq
    by_cases lo : bareCore G U u = 0
    · have := clear_small14 G D.fail (ramsey_six_exact G) inter_subset_right safe (by omega)
      omega
    have := clear_small14 G D.fail (ramsey_five G) inter_subset_right safe (by omega)
    omega
  refine ⟨localCap,?_⟩
  have total := sum_le_sum localCap
  have flip : (∑ u ∈ U, rough G U u) = 36 := by
    unfold rough
    rw [E151Next.Outside.Counting.weighted G U U]
    have exactmul (x : Fin n) (hx : x ∈ U) :
        (N G x ∩ U).card * bareCore G U x = 9 * bareCore G U x := by
      have := match_cap G D hn hm.le hx
      rw [(profile x hx).2.1]
      interval_cases bareCore G U x <;> decide
    rw [sum_congr rfl exactmul,← mul_sum,four]
    decide
  rw [sum_add_distrib,sum_add_distrib,flip,sum_const,smul_eq_mul,hm,four] at total
  rw [sum_comm]
  omega

end E151Next.Frontier14.Slope.Single
#print axioms E151Next.Frontier14.Slope.Single.repetitions
