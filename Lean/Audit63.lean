import Threshold63
import Fresh53

/- Independent statement check. The four definitions are expanded here.
   The two numerical hypotheses are visible in the second theorem. -/

open SimpleGraph

theorem check_full_through53 (n : ℕ) (G : SimpleGraph (Fin n)) (hn : n ≤ 53) :
    sInf {k : ℕ | ∃ T : Finset (Fin n),
        (∀ s : Finset (Fin n),
          (Maximal (fun t : Finset (Fin n) => G.IsClique (t : Set (Fin n))) s ∧
            2 ≤ s.card) → ∃ v ∈ s, v ∈ T) ∧ T.card = k} ≤
      n - sSup {k : ℕ | ∀ F : SimpleGraph (Fin n), F.CliqueFree 3 →
        ∃ s, F.IsNIndepSet k s} :=
  E151Next.through53 hn G

#check @check_full_through53
#print axioms check_full_through53
#print axioms E151Next.at_most_twelve
#print axioms E151Next.sharp20



theorem check_conditional_63 (n : ℕ) (G : SimpleGraph (Fin n)) (hn : 63 ≤ n)
    (hs : sSup {k : ℕ | ∀ F : SimpleGraph (Fin n), F.CliqueFree 3 →
        ∃ s, F.IsNIndepSet k s} ≤ 13) :
    sInf {k : ℕ | ∃ T : Finset (Fin n),
        (∀ s : Finset (Fin n),
          (Maximal (fun t : Finset (Fin n) => G.IsClique (t : Set (Fin n))) s ∧
            2 ≤ s.card) → ∃ v ∈ s, v ∈ T) ∧ T.card = k} ≤
      n - sSup {k : ℕ | ∀ F : SimpleGraph (Fin n), F.CliqueFree 3 →
        ∃ s, F.IsNIndepSet k s} :=
  E151Next.threshold_thirteen_63 hn hs G

#check @check_conditional_63
#print axioms check_conditional_63
#print axioms E151Next.Dense.equality_free
#print axioms E151Next.high13_flow
#print axioms E151Next.Swap63.impossible
