import High14UpperPaths
import High14LowerTriangle
import High14Branch
import High14Lower
import High13SwapGlobalSpend
import High13OutsideOverflow

namespace E151Next.Frontier14
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


/-- The contribution before reversing all internal and external walks. -/
noncomputable def gross (U : Finset (Fin n)) (u : Fin n) :=
  linkSum G u + 2 * shortfall G u + outerSpill G U u + cross G Uᶜ u

lemma high_budget (D : Frontier14.Data G U) {u : Fin n} (hu : u ∈ U)
    (hi : 12 ≤ (N G u).card) :
    4*n + gross G U u + 8 * ((links G U u).card - 8) +
      7 * gap G U u + bareCore G U u ≤ 330 + (sends G U u).card := by
  have st := strong_triangle G D hu
  have sig := singles_bound G D hu hi
  have k := D.core.eight u hu
  have hk := card_le_card (links_sub G U u)
  have hd := D.degree u
  have id := triangle_loss_eq G D.core u
  have ds := degsum G D u
  unfold gross
  by_cases full : (N G u).card = 13
  · have h := four_exact G (d := 13) D.fail full
    have e := extra_le G u
    have f := full_no_exception14 G D full
    rw [full] at sig ds
    omega
  have near : (N G u).card = 12 := by omega
  have h1 := near_overflow G (d := 12) D.fail D.diam near
    (fun _ hx => weak_price_column G (d := 12) D.fail near hx)
  have h2 := outside_walks G u
  have h3 := bare_identity G u
  have sz : (outer G u).card + (N G u).card + 1 = n := by
    have := outside_size G u (mem_univ u)
    rw [card_univ,Fintype.card_fin] at this
    exact this
  have ex := exceptional_general G (d := 12) D.fail u near
  rw [near] at sig ds
  unfold extra at st
  omega

lemma low_budget (D : Frontier14.Data G U)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u)
    {u : Fin n} (hu : u ∈ U) :
    4*n + gross G U u + 2*(N G u).card ^ 2 ≤ 56*(N G u).card - 16 := by
  have hb : 2*n + (N G u).card ^ 2 + linkSum G u + excess G u + shortfall G u ≤
      2 + 28 * (N G u).card := budget G (h := 14) D.cover D.diam D.degree u
  have hp := point u hu
  have se := low_spill G hu
  unfold gross
  omega

/-- The charge at a low-degree or a full-degree receiving vertex can
use either the number of bare labels or the independent-set bound. -/
lemma incoming_two (D : Frontier14.Data G U) {z : Fin n}
    (hd : (N G z).card = 12 ∨ (N G z).card = 11) :
    2 * (received G U z).card ≤ 4 * (13-(N G z).card) + fees G U z := by
  have h := Frontier14.active_bound G D hd
  have t := card_le_card (received_sub G U z)
  unfold fees
  omega

noncomputable def surcharge (U : Finset (Fin n)) (u : Fin n) :=
  2 * bareCore G U u - 3

/-- Cashing an exterior contribution. Six units represent one unit
of the link count. The slope is five thirds in unscaled units. -/
theorem outside_budget (D : Frontier14.Data G U) {z : Fin n} (hz : z ∉ U) :
    6 * (received G U z).card + 10 * (N G z ∩ U).card ≤
      10 + 12 * ((N G z ∩ U).card * (13 - (N G z).card)) +
      6 * spill G U z + 12 * cross G U z + 3 * fees G U z +
      3 * (∑ h ∈ N G z ∩ U, surcharge G U h) := by
  have cap := received_le G D z
  have sub := card_le_card (received_sub G U z)
  have bt : bareCore G U z ≤ (N G z ∩ U).card := card_le_card (filter_subset _ _)
  have le := D.degree z
  by_cases full : (N G z).card = 13
  · have h := full_discount G D hz full
    have em := active_empty14 G D full
    unfold surcharge
    by_cases small : (N G z ∩ U).card ≤ 1 <;> omega
  by_cases hi : (N G z).card = 12 ∨ (N G z).card = 11
  · have h := incoming_two G D hi
    rcases hi with e|e <;> rw [e] at h cap ⊢ <;> omega
  have p := cap.trans (Nat.mul_le_mul_right (14 - (N G z).card) bt)
  have gap : 14 - (N G z).card = (13 - (N G z).card) + 1 := by omega
  rw [gap,Nat.mul_add,mul_one] at p
  have m := Nat.mul_le_mul_left (N G z ∩ U).card
    (show 3 ≤ 13 - (N G z).card by omega)
  omega

end E151Next.Frontier14
#print axioms E151Next.Frontier14.high_budget
#print axioms E151Next.Frontier14.outside_budget
