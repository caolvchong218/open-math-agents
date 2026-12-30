import Order61

/- The three statements below expand the definitions of a big maximal clique,
a clique transversal, its minimum size, and the Ramsey parameter H. Each proof
is a direct application of the corresponding theorem in Order61 or Resolve61. -/

open SimpleGraph

theorem check_full_order61 (n : ℕ) (G : SimpleGraph (Fin n)) (hn : n = 61) :
    sInf {k : ℕ | ∃ T : Finset (Fin n),
        (∀ s : Finset (Fin n),
          (Maximal (fun t : Finset (Fin n) => G.IsClique (t : Set (Fin n))) s ∧
            2 ≤ s.card) → ∃ v ∈ s, v ∈ T) ∧ T.card = k} ≤
      n - sSup {k : ℕ | ∀ F : SimpleGraph (Fin n), F.CliqueFree 3 →
        ∃ s, F.IsNIndepSet k s} :=
  E151Next.order61 hn G

theorem check_full_through66 (n : ℕ) (G : SimpleGraph (Fin n)) (hn : n ≤ 66) :
    sInf {k : ℕ | ∃ T : Finset (Fin n),
        (∀ s : Finset (Fin n),
          (Maximal (fun t : Finset (Fin n) => G.IsClique (t : Set (Fin n))) s ∧
            2 ≤ s.card) → ∃ v ∈ s, v ∈ T) ∧ T.card = k} ≤
      n - sSup {k : ℕ | ∀ F : SimpleGraph (Fin n), F.CliqueFree 3 →
        ∃ s, F.IsNIndepSet k s} :=
  E151Next.through66 hn G

theorem check_full_threshold13 (n : ℕ) (G : SimpleGraph (Fin n))
    (hs : sSup {k : ℕ | ∀ F : SimpleGraph (Fin n), F.CliqueFree 3 →
        ∃ s, F.IsNIndepSet k s} ≤ 13) :
    sInf {k : ℕ | ∃ T : Finset (Fin n),
        (∀ s : Finset (Fin n),
          (Maximal (fun t : Finset (Fin n) => G.IsClique (t : Set (Fin n))) s ∧
            2 ≤ s.card) → ∃ v ∈ s, v ∈ T) ∧ T.card = k} ≤
      n - sSup {k : ℕ | ∀ F : SimpleGraph (Fin n), F.CliqueFree 3 →
        ∃ s, F.IsNIndepSet k s} :=
  E151Next.threshold13 hs G

#check @check_full_order61
#check @check_full_through66
#check @check_full_threshold13
#print axioms check_full_order61
#print axioms check_full_through66
#print axioms check_full_threshold13
#print axioms E151Next.order61
#print axioms E151Next.resolve62
#print axioms E151Next.witness66Bound
#print axioms E151Next.threshold13
#print axioms E151Next.through66
