import High14Upper74Interval23
import High14BranchRepetitions
import High14LowerSpecialCount
import High14Upper74BendDouble
import High14BranchNoDouble
import High14Upper74WideMatching

namespace E151Next
open SimpleGraph Finset E151Bounded Frontier14 Frontier14.Slope
open HighSwap Outside Outside.Joint Outside.Labels
open E151Next.NearFlow (bareCore cross rough spill)
open scoped Classical

private lemma outside_clean {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}
    (hn : n = 74) (hm : U.card = 21)
    (rep : (∑ z ∈ Uᶜ, ∑ u ∈ U, repeats G (N G u ∩ U) z) ≤ 52) :
    ∃ z ∉ U, ∀ u ∈ U, (N G z ∩ (N G u ∩ U)).card ≤ 1 := by
  by_contra! h
  have pay (z : Fin n) (hz : z ∈ Uᶜ) : 1 ≤ ∑ u ∈ U, repeats G (N G u ∩ U) z := by
    obtain ⟨u,hu,c⟩ := h z (mem_compl.mp hz)
    have one : 1 ≤ repeats G (N G u ∩ U) z := by unfold repeats; omega
    exact one.trans (single_le_sum (f := fun u => repeats G (N G u ∩ U) z)
      (fun _ _ => Nat.zero_le _) hu)
  have x := (sum_le_sum pay).trans rep
  rw [sum_const,smul_eq_mul,card_compl,Fintype.card_fin] at x
  omega

/-- Structure shared by all putative counterexamples at 74 under the stated bound on H. -/
theorem frontier74 {n : ℕ} (hn : n = 74) (hs : Erdos151.H n ≤ 14)
    (original : SimpleGraph (Fin n))
    (counter : ¬ original.cliqueTransversalNumber ≤ n - Erdos151.H n) :
    ∃ (G : SimpleGraph (Fin n)) (U : Finset (Fin n)), Frontier14.Data G U ∧
      21 ≤ U.card ∧ U.card ≤ 23 ∧ Budget74 G U ∧
      24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
        (∑ z ∈ Uᶜ, contacts G U z) ≤ (∑ u ∈ U, linkSum G u) ∧
      (∀ u ∈ U, 20 + NearFlow.cross G Uᶜ u ≤ linkSum G u) ∧
      ∃ E : SimpleGraph (Fin n), E ≤ G ∧ ¬ HasHit E ∧ (∀ F, F < E → HasHit F) ∧
      (∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ links G U u) ∧ (∀ u ∉ U, N E u = ∅) ∧
      (U.card = 21 →
        ((∑ u ∈ U, short14 G U u) = 4 ∧
          (∑ u ∈ U, bareCore G U u) = 4 ∧
          (∀ u ∈ U, (N G u).card = 13 ∧ (N G u ∩ U).card = 8 + bareCore G U u ∧
            (links G U u).card = 8 ∧ N E u = links G U u ∧ bareCore G U u ≤ 1) ∧
          (∀ u ∈ U, ∀ v ∈ U, G.Adj u v ↔ E.Adj u v ∨ Bare G u v) ∧
          ((U.filter (fun u => (N G u ∩ U).card = 9)).card = 4) ∧
          E.edgeFinset.card = 84 ∧
          (∑ u ∈ U, (N G u ∩ Uᶜ).card) = 101 ∧
          (∑ u ∈ U, (N G u ∩ U).card) = 2 * 86 ∧
          (G.induce (U : Set (Fin n))).edgeFinset.card = 86) ∧
        6 + 3 * (∑ z ∈ Uᶜ, cross G U z) ≤ (Patch.Narrow.special21 G U).card ∧
        (∑ z ∈ Uᶜ, ∑ u ∈ U, repeats G (N G u ∩ U) z) ≤ 52 ∧
        (∃ z ∉ U, ∀ u ∈ U, (N G z ∩ (N G u ∩ U)).card ≤ 1) ∧
        (∀ z ∉ U, (N G z).card = 12 → (N G z ∩ U).card = 2 →
          cross G U z = 0 → spill G U z = 0 → (active G U z).card ≤ 1)) ∧
      (U.card = 23 → ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, ∃ d ∈ U, Bare G a b ∧ Bare G c d ∧
      a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) := by
  obtain ⟨G,U,D,lo,hi,cash,lower,point,E,sub,no,mini,inside,out⟩ :=
    interval74_23 hn hs original counter
  have W : NearFlow.Witness22 G U := ⟨E,sub,no,mini,inside⟩
  refine ⟨G,U,D,lo,hi,cash,lower,point,E,sub,no,mini,inside,out,?_,
    fun hm => Wide.matching G D W hn hm lower point⟩
  intro hm
  have rg := Patch.Narrow.regular21 G E D hn hm lower point sub no mini inside out
  have special := Patch.Narrow.abundant_special G D hn hm lower point W
  obtain ⟨_,profile⟩ := Patch.Narrow.profile_full G D hn hm lower point W
  have rep := (Single.repetitions G D hn hm rg.2.1 profile).2
  refine ⟨rg,special,rep,outside_clean G hn hm rep,?_⟩
  intro z hz hd ht p e
  have cap := Frontier14.Slope.active_one G D hd
  have ex := Single.no_double G D hn hm (rg.2.1.le.trans (by decide)) hz hd ht p e
  by_contra! bad
  exact ex (le_antisymm cap bad)

end E151Next
#print axioms E151Next.frontier74
