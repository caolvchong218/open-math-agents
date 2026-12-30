import High13Swap22Defs
import High13Swap23Risk
import High13Twin22

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}



structure Witness22 (U : Finset (Fin n)) : Prop where
  minimal : ∃ E : SimpleGraph (Fin n), E ≤ G ∧ ¬ HasHit E ∧
    (∀ F, F < E → HasHit F) ∧ (∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ links G U u)

noncomputable def hubs22 (U : Finset (Fin n)) (u : Fin n) :=
  (links G U u).filter (fun h => 4 ≤ (Press22.spokes G U u h).card)

lemma hub_count22 (D : Data G U) (W : Witness22 G U)
    {u : Fin n} (hu : u ∈ U) (mark : bareCore G U u = 2 ∨ Marked G U u) :
    (hubs22 G U u).card ≤
      (if (links G U u).card = 8 then 2 else if (N G u).card = 12 then 5 else (links G U u).card) := by
  have inc : hubs22 G U u ⊆ links G U u := filter_subset _ _
  by_cases eig : (links G U u).card = 8
  · rw [if_pos eig]
    obtain ⟨E,le,no,mini,inside⟩ := W.minimal
    exact Press22.two_hubs E G le no mini inside hu eig inc fun _ hh => (mem_filter.mp hh).2
  rw [if_neg eig]
  by_cases full : (N G u).card = 12
  · rw [if_pos full]
    have price (h : Fin n) (hh : h ∈ links G U u) :
        1 + (if 4 ≤ (Press22.spokes G U u h).card then 3 else 0) ≤ c G u h := by
      split
      next top =>
        refine top.trans (card_le_card ?_)
        intro x hx
        obtain ⟨_,hx',ux,_⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨(memN G).mpr ux,hx'⟩
      obtain ⟨x,hx,hx'⟩ := (mem_filter.mp hh).2
      exact card_pos.mpr ⟨x,mem_filter.mpr ⟨(memN G).mpr (mem_filter.mp hx).2,hx'⟩⟩
    have h := (sum_le_sum (s := links G U u) price).trans
      (show (∑ x ∈ links G U u, c G u x) ≤ linkSum G u from sum_le_sum_of_subset (links_sub G U u))
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at h
    have limit := full_limit23 G D full
    have hb : 1 ≤ bareCore G U u := by
      rcases mark with m|m
      · omega
      exact m.2.ge
    have gap' := bare_gap G U u
    have lower := D.core.eight u hu
    unfold hubs22
    omega
  rw [if_neg full]
  exact card_le_card inc

theorem hot_bound22 (D : Data G U) (W : Witness22 G U) : HotBound22 G U := by
  intro u hu _ mark
  have inc : ((Uᶜ).filter (fun z => u ∈ active G U z ∧ hot22 G U z u)) ⊆
      (hubs22 G U u).biUnion (slot G Uᶜ u) := by
    intro z hz
    obtain ⟨zo,act,h,hl,lab,hi⟩ := mem_filter.mp hz
    exact mem_biUnion.mpr ⟨h,mem_filter.mpr ⟨hl,hi⟩,actives_via G zo act lab⟩
  have h := sum_le_sum (s := hubs22 G U u) (fun h hh =>
    slot_cap G (V := Uᶜ) D.fail (links_sub G U u (mem_filter.mp hh).1))
  rw [sum_const,smul_eq_mul,mul_comm] at h
  exact ((card_le_card inc).trans card_biUnion_le).trans
    (h.trans (Nat.mul_le_mul_left _ (hub_count22 G D W hu mark)))

end E151Next.NearFlow
#print axioms E151Next.NearFlow.hot_bound22
