import High14Upper74EveryFive
import High14Upper74EveryRegular
import High14BranchRed
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Joint
namespace Every
variable {z : Fin n}

/-- The two possible external columns at equality. -/
abbrev ExactColumn (U : Finset (Fin n)) (z : Fin n) : Prop :=
  ((N G z ∩ U).card = 2 ∧ (N G z).card = 12 ∧ (received G U z).card = 2 ∧
    spill G U z = 0 ∧ marked G U z = 2) ∨
  ((N G z ∩ U).card = 3 ∧ marked G U z = 0)

set_option maxHeartbeats 1600000 in
lemma classify (D : Frontier14.Data G U) (W : NearFlow.Witness22 G U)
    (hn : n = 74) (hm : U.card ≤ 24) (hz : z ∉ U)
    (cap : ∀ u ∈ U, bareCore G U u ≤ 1) (p : cross G U z = 0)
    (eq : 12 * (received G U z).card + 64 * (N G z ∩ U).card = 96 + weight G U z) :
    ExactColumn G U z := by
  have nontiny : 2 ≤ (N G z ∩ U).card := by
    by_contra! sm
    have := tiny G D (z := z) (by omega)
    omega
  by_cases eleven : (N G z).card = 11
  · exact .inr (eleven_row G D hm hz eleven cap eq)
  have d := D.degree z
  have cm : contacts G U z = 0 := Outside.Next.mixed_zero G p
  have sub := card_le_card (received_sub G U z)
  have bound := sub.trans (active_cap G D z)
  have walk := Retain.walk24 G D hz hm
  obtain ⟨f,m⟩ := fee_marked G cap z
  have marked_le : marked G U z ≤ (received G U z).card := card_le_card (filter_subset _ _)
  have free : levy G U z = 0 := by
    apply sum_eq_zero
    intro u hu
    have h := cap u (mem_inter.mp hu).2
    exact if_neg (by omega)
  unfold weight at eq
  by_cases hi : (N G z).card = 13
  · have empty := active_empty G D hi
    have b := full_base G D hz hi
    have lc : NearFlow.rough G U z ≤ (N G z ∩ U).card := by
      have ss := sum_le_sum (s := N G z ∩ U) (f := bareCore G U) (g := fun _ => (1 : ℕ))
        (fun x hx => cap x (mem_inter.mp hx).2)
      rw [sum_const,smul_eq_mul,mul_one] at ss
      exact ss
    omega
  by_cases near : (N G z).card = 12
  · have tax := levy_twelve G U z near nontiny
    rw [near] at eq
    have q := every12eq G D W hn hm hz near cap p (by omega)
    rcases q with ⟨tt,ss,e⟩|⟨tt,ss⟩
    · exact .inl ⟨tt,near,ss,e,by omega⟩
    exact .inr ⟨tt,by omega⟩
  by_cases middle : (N G z).card = 10
  · rw [middle] at bound eq
    by_cases triple : (N G z ∩ U).card = 3
    · have := ten_strict G D hz middle triple cap
      omega
    omega
  have gap : 14 - (N G z).card = (13 - (N G z).card) + 1 := by omega
  rw [gap,Nat.add_mul,one_mul,Nat.mul_comm (13 - (N G z).card)] at bound
  have mul := Nat.mul_le_mul_left (N G z ∩ U).card
    (show 4 ≤ 13 - (N G z).card by omega)
  by_cases sm : (N G z ∩ U).card ≤ 3 <;> omega

end Every
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.Every.classify
