import High14Upper74WideLone
import High14Upper74WideRatio
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Joint E151Next.Outside.Counting
namespace Wide
open E151Next.NearFlow.Press22
variable {a h k z : Fin n}

open E151Next.Outside.Labels
open E151Next.Frontier14.Slope.Patch (duty)

/-- The deficient column is forced to have a unique active source, and
that source has at least three private triangles with its label. -/
theorem single_spokes (D : Frontier14.Data G U) (W : NearFlow.Witness22 G U)
    (hn : n = 74) (hm : U.card = 23)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) :
    ∃ z ∉ U, (N G z).card = 12 ∧ (N G z ∩ U).card = 2 ∧ cross G U z = 0 ∧
      spill G U z = 0 ∧ ∃ a ∈ U, ∃ h ∈ links G U a, active G U z = {a} ∧
      (N G z).filter (G.Adj a) = {h} ∧ bareCore G U a + rough G U z ≤ 1 ∧
      (3 ≤ (spokes G U a h).card) ∧
      (4 ≤ (spokes G U a h).card ∨
        (1 ≤ ∑ x ∈ spokes G U a h, bareCore G U x) ∧
          ∃ b ∈ spokes G U a h, 1 ≤ repeats G (N G b ∩ U) z) ∧
      (bareCore G U a + rough G U z = 0 →
        3 ≤ ∑ x ∈ spokes G U a h, bareCore G U x) := by
  obtain ⟨z,hz,hd,ht,p,s,e,low⟩ := critical G D W hn hm lower point
  obtain ⟨a,eq⟩ := card_eq_one.mp s
  have aa : a ∈ active G U z := by simp [eq]
  obtain ⟨am,h,_,hl,ah⟩ := active_in G aa
  unfold duty at low
  rw [eq,sum_singleton] at low
  exact ⟨z,hz,hd,ht,p,e,a,(mem_sdiff.mp am).1,h,hl,eq,ah,low,
    Single.cut G D hz hd ht e p aa ah low W⟩

theorem two_edges (D : Frontier14.Data G U) (W : NearFlow.Witness22 G U)
    (hn : n = 74) (hm : U.card = 23)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) :
    ∃ a ∈ U, ∃ b ∈ U, Bare G a b ∧ (¬ Clear G (U.erase a) ∨ ¬ Clear G (U.erase b)) := by
  obtain ⟨z,hz,hd,ht,p,e,a,au,h,_,s,_,_,_,_,price⟩ := single_spokes G D W hn hm lower point
  have notClear : ¬ Clear G U := by
    intro j
    have r : rough G U z = 0 := Clear.reserve_zero G j z
    have t := price (by rw [Clear.zero G j au,r])
    have nil : (∑ x ∈ spokes G U a h, bareCore G U x) = 0 :=
      sum_eq_zero fun x hx => Clear.zero G j (mem_filter.mp hx).1
    omega
  unfold Clear at notClear
  push Not at notClear
  obtain ⟨u,hu,v,hv,br⟩ := notClear
  refine ⟨u,hu,v,hv,br,?_⟩
  by_contra! no
  have nil := lone G D (u := u) (v := v) ⟨hu,hv,br,no.1,no.2⟩ hz hd ht p e
  rw [s,card_singleton] at nil
  contradiction

end Wide
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.Wide.single_spokes
#print axioms E151Next.Frontier14.Slope.Wide.two_edges
