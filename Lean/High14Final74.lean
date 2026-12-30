import High14Checkpoint
import High14BranchColumns
import High14Upper74BendRare

namespace E151Next
open SimpleGraph Finset E151Bounded Frontier14 Frontier14.Slope
open HighSwap Outside Outside.Joint Outside.Labels
open E151Next.NearFlow (bareCore cross rough spill)
open scoped Classical

/-- Combined necessary conditions on any proposed counterexample. -/
theorem structure74 {n : ℕ} (hn : n = 74) (hs : Erdos151.H n ≤ 14)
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
        30 ≤ (Uᶜ.filter fun z => (N G z ∩ U).card = 2).card ∧
        24 ≤ (Uᶜ.filter fun z => (N G z ∩ U).card = 2 ∧ cross G U z = 0).card ∧
        (∑ z ∈ Uᶜ, cross G U z) ≤ 8 ∧ (Patch.Narrow.special21 G U).card ≤ 36 ∧
        6 + 3 * (∑ z ∈ Uᶜ, cross G U z) ≤ (Patch.Narrow.special21 G U).card ∧
        (∑ z ∈ Uᶜ, ∑ u ∈ U, repeats G (N G u ∩ U) z) ≤ 52 ∧
        (∃ z ∉ U, ∀ u ∈ U, (N G z ∩ (N G u ∩ U)).card ≤ 1) ∧
        (∀ z ∉ U, (N G z).card = 12 → (N G z ∩ U).card = 2 →
          cross G U z = 0 → spill G U z = 0 → (active G U z).card ≤ 1)) ∧
      (U.card = 23 → (∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, ∃ d ∈ U, Bare G a b ∧ Bare G c d ∧
      a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) ∧
        ((∑ x ∈ U, bareCore G U x) ≤ 5 →
          11 ≤ (Uᶜ.filter (Bend.rare G U)).card ∧ (∑ x ∈ U, short14 G U x) ≤ 9)) := by
  obtain ⟨G,U,D,lo,hi,cash,lower,point,E,sub,no,mini,inside,out,h21,h23⟩ :=
    frontier74 hn hs original counter
  have W : NearFlow.Witness22 G U := ⟨E,sub,no,mini,inside⟩
  refine ⟨G,U,D,lo,hi,cash,lower,point,E,sub,no,mini,inside,out,?_,?_⟩
  · intro hm
    obtain ⟨rg,special,rep,clean,single⟩ := h21 hm
    obtain ⟨_,_,_,upper,across⟩ := Patch.Narrow.limitations G D hn hm lower point W
    have deg (u : Fin n) (hu : u ∈ U) := (rg.2.2.1 u hu).2.1
    have walk := rg.2.2.2.2.2.2.1
    obtain ⟨pairs,pure⟩ := Single.many_pairs G hn hm deg walk rep special
    exact ⟨rg,pairs,pure,across,upper,special,rep,clean,single⟩
  · intro hm
    exact ⟨h23 hm,Bend.eleven_rare G D W hn hm lower point⟩

end E151Next
#print axioms E151Next.structure74
