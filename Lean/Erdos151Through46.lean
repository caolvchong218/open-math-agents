/-
A local standalone verification for the exact finite range of Erdős 151.
Upstream components are from lefttosolve2/open-math-agents:
* reductions/Erdos151.erdos_151.R3.lean (ellisjr, building on sun-jiao)
* proofs/Erdos151.erdos_151.R3.H1.lean (seven-vertex link extension)
* proofs/Erdos151.erdos_151.R3.H4.R1.H2.lean (Exoo witness)
The latter two are concatenated below without their OMA import wrappers.
The final result uses neither a conjecture nor an unproved local hypothesis.
The extension to 46 uses the Exoo graph from R3.H4.R1.H3, a pruning argument
and a double count on the degree-nine core. See SOURCES.md for credits.
-/
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.ENat.Lattice
import Mathlib.Order.CompletePartialOrder
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm

/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
-- Adapted from FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Clique.lean.
-- Source: https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53
namespace SimpleGraph
variable {V : Type*}
/-- `s` is a maximal clique of `G` with at least two vertices. -/
def IsBigMaximalClique (G : SimpleGraph V) (s : Finset V) : Prop :=
  Maximal (fun t : Finset V ↦ G.IsClique (t : Set V)) s ∧ 2 ≤ s.card

/-- `T` meets every maximal clique of `G` with at least two vertices. -/
def IsCliqueTransversal (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ s, G.IsBigMaximalClique s → ∃ v ∈ s, v ∈ T

/-- The clique transversal number $\tau(G)$: the minimal number of vertices that meet every
maximal clique of `G` with at least two vertices, so isolated vertices are not counted. -/
noncomputable def cliqueTransversalNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ T : Finset V, G.IsCliqueTransversal T ∧ T.card = k}

end SimpleGraph

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
-- H from FormalConjectures/ErdosProblems/151.lean, same revision.
namespace Erdos151

open SimpleGraph

/-- $H(n)$: the largest `k` such that every triangle-free graph on `n` vertices contains an
independent set on `k` vertices. -/
noncomputable def H (n : ℕ) : ℕ :=
  sSup {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}

end Erdos151


/- Extending a triangle-free clique-hitting subgraph one vertex at a time.
Credit: @ellisjr. The guarded deletion and Ramsey bounds are due to @sun-jiao
in the preceding reduction. The extension works for maximal cliques of every size.
The seven-vertex link test is finite after adjoining the isolated vertices to the
chosen set. Eight is the first link order for which an extension can fail.
The threshold-ten case is discharged by overlapping guards, refining
Patrick White’s observation on deleting an independent set with its guards. -/

namespace OMA.R_Erdos151_erdos_151_R3

open Finset SimpleGraph
open scoped Classical

/-- A triangle-free graph R on a link can be extended over its center when at most
seven link vertices have a neighbor in the link. Singletons are maximal cliques here. -/
def H1 : Prop := ∀ (n : ℕ) (G R : SimpleGraph (Fin n)) (N : Finset (Fin n)),
  R ≤ G → R.CliqueFree 3 → (N.filter fun x => ∃ y ∈ N, G.Adj x y).card ≤ 7 →
  ∃ A ⊆ N, R.IsIndepSet (A : Set (Fin n)) ∧
    ∀ q : Finset (Fin n), q.Nonempty →
      Maximal (fun t : Finset (Fin n) => t ⊆ N ∧ G.IsClique (t : Set (Fin n))) q →
      (∃ x ∈ q, x ∈ A) ∨ ∃ x ∈ q, ∃ y ∈ q, R.Adj x y

/-- It suffices to treat graphs in which every nonedge has a common neighbor and
every covered pair of neighborhoods leaves fewer than H vertices. At the remaining
Ramsey jumps there is a nonempty vertex set U. Every vertex
of U has a link inside U with at least eight nonisolated vertices and a
triangle-free choice of edges which cannot be extended over that vertex. -/
def H2 : Prop := ∀ (m : ℕ) (G : SimpleGraph (Fin (m+1))),
  (∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) →
  (∀ (u v : Fin (m+1)) (C : Finset (Fin (m+1))),
    (∀ x y, G.Adj u x → ¬ G.Adj v x → G.Adj v y → ¬ G.Adj u y →
      G.Adj x y → x ∈ C ∨ y ∈ C) →
    (univ.filter (fun x => (G.Adj u x ∨ G.Adj v x) ∧ x ∉ C)).card < Erdos151.H (m+1)) →
  Erdos151.H (m+1) ≠ 10 → Erdos151.H (m+1) ≠ 11 →
  Erdos151.H m < Erdos151.H (m+1) →
  (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H (m+1)) →
  (∀ A B : Finset (Fin (m+1)), B.Nonempty → A ⊆ B →
    (∀ t, G.IsBigMaximalClique t → (∃ x ∈ t, x ∈ A) → ∃ y ∈ t, y ∈ B \ A) →
    A.card + Erdos151.H (m+1 - B.card) < Erdos151.H (m+1)) →
  (∃ U : Finset (Fin (m+1)), U.Nonempty ∧ ∀ v ∈ U,
    let N := U.filter (G.Adj v)
    8 ≤ (N.filter fun x => ∃ y ∈ N, G.Adj x y).card ∧
    (2 ≤ ∑ x ∈ N, ((N.filter (G.Adj x)).card - 2)) ∧
    ∃ R : SimpleGraph (Fin (m+1)), R ≤ G ∧ R.CliqueFree 3 ∧
      ¬ ∃ A ⊆ N, R.IsIndepSet (A : Set (Fin (m+1))) ∧
        ∀ q : Finset (Fin (m+1)), q.Nonempty →
          Maximal (fun t : Finset (Fin (m+1)) =>
            t ⊆ N ∧ G.IsClique (t : Set (Fin (m+1)))) q →
          (∃ x ∈ q, x ∈ A) ∨ ∃ x ∈ q, ∃ y ∈ q, R.Adj x y) →
  G.cliqueTransversalNumber ≤ (m+1) - Erdos151.H (m+1)

/-- A finite local assertion. Only edges inside the at most nine vertices of N
matter. I is a choice of eight or more nonisolated vertices. The second and third
clauses select a pair in a blocked link and bound each exterior guard, using at most ten link vertices. -/
def H3 : Prop := (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (N I : Finset (Fin n)),
  N.card ≤ 9 → I ⊆ N → 8 ≤ I.card → (∀ x ∈ I, ∃ y ∈ N, G.Adj x y) →
  let Guard := fun D : Finset (Fin n) => D ⊆ N ∧
    ∀ q : Finset (Fin n), q.Nonempty →
      Maximal (fun t : Finset (Fin n) => t ⊆ N ∧ G.IsClique (t : Set (Fin n))) q →
      ∃ x ∈ q, x ∈ D
  (∃ D, Guard D ∧ D.card ≤ 5) ∨
    ((∀ a ∈ N, ∀ b ∈ N, a ≠ b → ∃ D, Guard D ∧ D.card ≤ 6 ∧ a ∈ D ∧ b ∈ D) ∧
     ∀ X ⊆ I, G.IsClique (X : Set (Fin n)) →
       ∃ x ∈ I, x ∉ X ∧ ∃ y ∈ I, y ∉ X ∧ x ≠ y ∧ ¬ G.Adj x y ∧
         ∃ a ∈ N, G.Adj x a ∧ G.Adj y a))  ∧
  (∀ (n : ℕ) (G R : SimpleGraph (Fin n)) (W N : Finset (Fin n)),
    W ⊆ N → N.card ≤ 10 → R ≤ G → R.CliqueFree 3 →
    (¬ ∃ A ⊆ W, R.IsIndepSet (A : Set (Fin n)) ∧
      ∀ q : Finset (Fin n), q.Nonempty →
        Maximal (fun t : Finset (Fin n) => t ⊆ W ∧ G.IsClique (t : Set (Fin n))) q →
        (∃ x ∈ q, x ∈ A) ∨ ∃ x ∈ q, ∃ y ∈ q, R.Adj x y) →
    let p := (N.filter fun a => ∃ b ∈ N, G.Adj a b).card
    let k := fun a => (N.filter (G.Adj a)).card
    let cost := fun a => if 4 ≤ k a then 3 else if 3 ≤ k a ∨ 9 ≤ p then 4 else 5
    ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ ¬ G.Adj x y ∧ 2 ≤ k x ∧ 2 ≤ k y ∧
      cost x + cost y ≤ 8) ∧
  (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (N : Finset (Fin n)) (v : Fin n) (p : ℕ),
    N.card ≤ 10 → v ∈ N → 8 ≤ p → p ≤ (N.filter fun a => ∃ b ∈ N, G.Adj a b).card →
    let k := (N.filter (G.Adj v)).card
    2 ≤ k →
    ∃ D ⊆ (N.erase v).filter (fun z => ¬ G.Adj v z),
      D.card ≤ (if 4 ≤ k then 3 else if 3 ≤ k ∨ 9 ≤ p then 4 else 5) ∧
      ∀ q : Finset (Fin n), q.Nonempty →
        Maximal (fun t : Finset (Fin n) => t ⊆ N ∧ G.IsClique (t : Set (Fin n))) q →
          ∃ z ∈ q, z ∈ D ∨ G.Adj v z)


/-- Ramsey inputs: R(3,8) is at most 28, and Exoo's 39-vertex graph has
independence number nine. Exoo also gives 46 vertices of independence
number ten. Restriction gives the displayed inequalities. -/
def H4 : Prop := (∀ m, 28 ≤ m → 8 ≤ Erdos151.H m) ∧
  (∀ m, Erdos151.H m = 10 → 40 ≤ m) ∧ (∀ m, Erdos151.H m = 11 → 47 ≤ m)


/- The following Ramsey and deletion lemmas are reproduced from reduction R2. -/

lemma H_attained {n : ℕ} (F : SimpleGraph (Fin n)) (hF : F.CliqueFree 3) :
    ∃ s, F.IsNIndepSet (Erdos151.H n) s := by
  let sizes : Set ℕ :=
    {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}
  have hnonempty : sizes.Nonempty :=
    ⟨0, fun _ _ => ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩⟩
  have hfinite : sizes.Finite := by
    refine (Set.finite_Iic n).subset ?_
    intro k hk
    obtain ⟨s, hs⟩ := hk F hF
    simpa [hs.card_eq] using Finset.card_le_univ s
  exact (hnonempty.csSup_mem hfinite) F hF

lemma H_le (n : ℕ) : Erdos151.H n ≤ n := by
  obtain ⟨s, hs⟩ := H_attained (⊥ : SimpleGraph (Fin n)) (cliqueFree_bot (by norm_num))
  simpa [hs.card_eq] using Finset.card_le_univ s

/-- Any vertex neighborhood misses every maximal clique, bounding `τ(G)` by `n - deg(v)`. -/
lemma neighborhood_bound {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (hv : Erdos151.H n ≤ (univ.filter (G.Adj v)).card) :
    cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  let N := univ.filter (G.Adj v)
  have hhit : G.IsCliqueTransversal Nᶜ := by
    intro t ht
    by_contra! h
    have hAdj (w : Fin n) (hw : w ∈ t) : G.Adj v w :=
      (mem_filter.mp (not_not.mp (by simpa only [mem_compl] using h w hw))).2
    have hc : G.IsClique (↑(insert v t) : Set (Fin n)) := by
      rw [coe_insert]
      exact ht.1.1.insert (fun w hw _ => hAdj w hw)
    have hv' : v ∈ t := ht.1.2 hc (subset_insert _ _) (mem_insert_self _ _)
    exact G.irrefl (hAdj v hv')
  refine (csInf_le' (show Nᶜ.card ∈ {k | ∃ T, G.IsCliqueTransversal T ∧ T.card = k}
    from ⟨Nᶜ, hhit, rfl⟩)).trans ?_
  rw [card_compl, Fintype.card_fin]
  exact Nat.sub_le_sub_left hv n

/-- Any triangle-free graph `F` with an edge inside every big maximal clique of `G` yields the bound. -/
lemma bound_of_hitting {n : ℕ} (G F : SimpleGraph (Fin n)) (hF : F.CliqueFree 3)
    (hit : ∀ s, G.IsBigMaximalClique s → ∃ u ∈ s, ∃ v ∈ s, F.Adj u v) :
    cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  obtain ⟨s, hs⟩ := H_attained F hF
  have htransversal : G.IsCliqueTransversal sᶜ := by
    intro t ht
    obtain ⟨u, hu, v, hv, huv⟩ := hit t ht
    by_cases hsu : u ∈ s
    · by_cases hsv : v ∈ s
      · exact (hs.isIndepSet hsu hsv huv.ne huv).elim
      · exact ⟨v, hv, mem_compl.mpr hsv⟩
    · exact ⟨u, hu, mem_compl.mpr hsu⟩
  apply csInf_le'
  exact ⟨sᶜ, htransversal, by rw [card_compl, Fintype.card_fin, hs.card_eq]⟩

lemma pullback_big_clique {m n : ℕ} (G : SimpleGraph (Fin n)) (e : Fin m ↪ Fin n)
    (t : Finset (Fin n)) (ht : G.IsBigMaximalClique t)
    (hr : ∀ x ∈ t, ∃ i, e i = x) :
    (G.comap e).IsBigMaximalClique (t.preimage e e.injective.injOn) := by
  let u := t.preimage e e.injective.injOn
  have heq : u.map e = t := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      exact mem_preimage.mp hi
    · intro hx
      obtain ⟨i, rfl⟩ := hr x hx
      exact mem_map.mpr ⟨i, mem_preimage.mpr hx, rfl⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i hi j hj hij
    exact ht.1.1 (mem_preimage.mp hi) (mem_preimage.mp hj) (e.injective.ne hij)
  · intro w hw huw j hj
    have hc : G.IsClique (↑(w.map e) : Set (Fin n)) := by
      intro x hx y hy hxy
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨k, hk, rfl⟩ := mem_map.mp hy
      exact hw hi hk (fun h => hxy (congrArg e h))
    have hsub : t ⊆ w.map e := by
      rw [← heq]
      exact map_subset_map.mpr huw
    exact mem_preimage.mpr (ht.1.2 hc hsub (mem_map.mpr ⟨j, hj, rfl⟩))
  · have h := ht.2
    rwa [← heq, card_map] at h

/-- Guarded-block deletion inequality for arbitrary graphs. -/
lemma delete_block {n : ℕ} (G : SimpleGraph (Fin n))
    (A B : Finset (Fin n)) (hAB : A ⊆ B)
    (guarded : ∀ t, G.IsBigMaximalClique t → (∃ x ∈ t, x ∈ A) → ∃ y ∈ t, y ∈ B \ A)
    (e : Fin (n - B.card) ↪ Fin n)
    (cover : ∀ x, x ∉ B → ∃ i, e i = x) :
    G.cliqueTransversalNumber ≤ (G.comap e).cliqueTransversalNumber + (B.card - A.card) := by
  let F := G.comap e
  have hn : {k | ∃ T : Finset (Fin (n - B.card)), F.IsCliqueTransversal T ∧ T.card = k}.Nonempty := by
    refine ⟨univ.card, univ, ?_, rfl⟩
    intro t ht
    obtain ⟨x, _, hx, _, _⟩ := one_lt_card_iff.mp ht.2
    exact ⟨x, hx, mem_univ _⟩
  obtain ⟨T, hT, hsize⟩ := Nat.sInf_mem hn
  change T.card = F.cliqueTransversalNumber at hsize
  let U := T.map e ∪ (B \ A)
  have hU : G.IsCliqueTransversal U := by
    intro t ht
    by_cases hhit : ∃ y ∈ t, y ∈ B \ A
    · obtain ⟨y, hy, hmem⟩ := hhit
      exact ⟨y, hy, mem_union_right _ hmem⟩
    have hout (x) (hx : x ∈ t) : x ∉ B := by
      intro hb
      by_cases ha : x ∈ A
      · exact hhit (guarded t ht ⟨x, hx, ha⟩)
      · exact hhit ⟨x, hx, mem_sdiff.mpr ⟨hb, ha⟩⟩
    have hbig := pullback_big_clique G e t ht (fun x hx => cover x (hout x hx))
    obtain ⟨i, hi, hiT⟩ := hT _ hbig
    exact ⟨e i, mem_preimage.mp hi, mem_union_left _ (mem_map.mpr ⟨i, hiT, rfl⟩)⟩
  calc
    G.cliqueTransversalNumber ≤ U.card := csInf_le' ⟨U, hU, rfl⟩
    _ ≤ (T.map e).card + (B \ A).card := card_union_le _ _
    _ = _ := by rw [card_map, card_sdiff_of_subset hAB, hsize]


/-- A maximal clique through v restricts to a maximal clique of its link. -/
lemma erase_in_link {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (U q : Finset V) (v : V) (hv : v ∈ q) (hq : G.IsBigMaximalClique q) (hU : q ⊆ U) :
    (q.erase v).Nonempty ∧
    Maximal (fun t : Finset V => t ⊆ U.filter (G.Adj v) ∧ G.IsClique (t : Set V))
      (q.erase v) := by
  classical
  have hc := hq.2
  refine ⟨card_pos.mp (by rw [card_erase_of_mem hv]; omega), ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro x hx
    obtain ⟨hxv, hxq⟩ := mem_erase.mp hx
    exact mem_filter.mpr ⟨hU hxq, hq.1.1 hv hxq hxv.symm⟩
  · intro x hx y hy hxy
    exact hq.1.1 (mem_of_mem_erase hx) (mem_of_mem_erase hy) hxy
  · intro t ht hqt
    have hcl : G.IsClique (↑(insert v t) : Set V) := by
      rw [coe_insert]
      exact ht.2.insert (fun x hx _ => (mem_filter.mp (ht.1 hx)).2)
    have hsub : q ⊆ insert v t := by
      intro x hx
      by_cases he : x = v
      · exact mem_insert.mpr (Or.inl he)
      · exact mem_insert_of_mem (hqt (mem_erase.mpr ⟨he,hx⟩))
    intro x hx
    exact mem_erase.mpr ⟨(mem_filter.mp (ht.1 hx)).2.ne.symm,
      hq.1.2 hcl hsub (mem_insert_of_mem hx)⟩

/-- Add a star over v. Its leaves are independent in the old red graph. -/
lemma extend_star {V : Type} [DecidableEq V] (G R : SimpleGraph V) (U : Finset V)
    (v : V) (hv : v ∈ U) (A : Finset V) (hA : A ⊆ U.filter (G.Adj v))
    (indep : R.IsIndepSet (A : Set V)) (sub : R ≤ G) (tf : R.CliqueFree 3)
    (supp : ∀ ⦃x y⦄, R.Adj x y → x ∈ U.erase v ∧ y ∈ U.erase v)
    (hit : ∀ q, G.IsBigMaximalClique q → q ⊆ U.erase v → ∃ x ∈ q, ∃ y ∈ q, R.Adj x y)
    (link : ∀ q : Finset V, q.Nonempty →
      Maximal (fun t : Finset V => t ⊆ U.filter (G.Adj v) ∧ G.IsClique (t : Set V)) q →
        (∃ x ∈ q, x ∈ A) ∨ ∃ x ∈ q, ∃ y ∈ q, R.Adj x y) :
    ∃ F : SimpleGraph V, F ≤ G ∧ F.CliqueFree 3 ∧
      (∀ ⦃x y⦄, F.Adj x y → x ∈ U ∧ y ∈ U) ∧
      ∀ q, G.IsBigMaximalClique q → q ⊆ U → ∃ x ∈ q, ∃ y ∈ q, F.Adj x y := by
  classical
  have hN {x} (hx : x ∈ A) := (mem_filter.mp (hA hx)).2
  have hsU {x} (hx : x ∈ A) := (mem_filter.mp (hA hx)).1
  have hvA : v ∉ A := fun h => G.irrefl (hN h)
  let F : SimpleGraph V := {
    Adj := fun x y => R.Adj x y ∨ (x = v ∧ y ∈ A) ∨ (y = v ∧ x ∈ A)
    symm := ⟨fun _ _ e => e.elim (fun h => Or.inl h.symm)
      (fun h => Or.inr h.symm)⟩
    loopless := ⟨by
      intro x h
      rcases h with h | ⟨rfl, ha⟩ | ⟨rfl, ha⟩
      · exact R.irrefl h
      · exact hvA ha
      · exact hvA ha⟩
  }
  have old {x y} (hx : x ≠ v) (hy : y ≠ v) (exy : F.Adj x y) : R.Adj x y :=
    exy.resolve_right (fun h => h.elim (fun e => hx e.1) (fun e => hy e.1))
  have leaf {y} (e : F.Adj v y) : y ∈ A := by
    rcases e with e | ⟨_, ha⟩ | ⟨_, ha⟩
    · exact (notMem_erase v U (supp e).1).elim
    · exact ha
    · exact (hvA ha).elim
  have no_at {x y} (hx : F.Adj v x) (hy : F.Adj v y) (e : F.Adj x y) : False :=
    indep (leaf hx) (leaf hy) e.ne (old hx.ne.symm hy.ne.symm e)
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro x y e
    rcases e with e | ⟨rfl, ha⟩ | ⟨rfl, ha⟩
    · exact sub e
    · exact hN ha
    · exact (hN ha).symm
  · intro t ht
    obtain ⟨x,y,z,exy,exz,eyz,_⟩ := is3Clique_iff.mp ht
    by_cases hx : x = v
    · subst x; exact no_at exy exz eyz
    by_cases hy : y = v
    · subst y; exact no_at exy.symm eyz exz
    by_cases hz : z = v
    · subst z; exact no_at exz.symm eyz.symm exy
    exact tf _ (is3Clique_triple_iff.mpr ⟨old hx hy exy,old hx hz exz,old hy hz eyz⟩)
  · intro x y e
    rcases e with e | ⟨rfl, ha⟩ | ⟨rfl, ha⟩
    · exact ⟨mem_of_mem_erase (supp e).1, mem_of_mem_erase (supp e).2⟩
    · exact ⟨hv, hsU ha⟩
    · exact ⟨hsU ha, hv⟩
  · intro q hq hqU
    by_cases hvq : v ∈ q
    · obtain ⟨hne, hmax⟩ := erase_in_link G U q v hvq hq hqU
      rcases link (q.erase v) hne hmax with ⟨x,hx,ha⟩ | ⟨x,hx,y,hy,e⟩
      · exact ⟨v,hvq,x,mem_of_mem_erase hx,Or.inr (Or.inl ⟨rfl,ha⟩)⟩
      · exact ⟨x,mem_of_mem_erase hx,y,mem_of_mem_erase hy,Or.inl e⟩
    · obtain ⟨x,hx,y,hy,e⟩ := hit q hq (fun z hz =>
        mem_erase.mpr ⟨fun h => hvq (h ▸ hz), hqU hz⟩)
      exact ⟨x,hx,y,hy,Or.inl e⟩

/-- A least vertex set with no partial solution supplies a bad link at every vertex. -/
lemma obstructed_links {n : ℕ} (G : SimpleGraph (Fin n))
    (nohit : ¬ ∃ F : SimpleGraph (Fin n), F.CliqueFree 3 ∧
      ∀ q, G.IsBigMaximalClique q → ∃ x ∈ q, ∃ y ∈ q, F.Adj x y) :
    ∃ U : Finset (Fin n), U.Nonempty ∧ ∀ v ∈ U,
      let N := U.filter (G.Adj v)
      ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
        ¬ ∃ A ⊆ N, R.IsIndepSet (A : Set (Fin n)) ∧
          ∀ q : Finset (Fin n), q.Nonempty →
            Maximal (fun t : Finset (Fin n) => t ⊆ N ∧ G.IsClique (t : Set (Fin n))) q →
            (∃ x ∈ q, x ∈ A) ∨ ∃ x ∈ q, ∃ y ∈ q, R.Adj x y := by
  classical
  let Good (U : Finset (Fin n)) : Prop := ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
    (∀ ⦃x y⦄, R.Adj x y → x ∈ U ∧ y ∈ U) ∧
    ∀ q, G.IsBigMaximalClique q → q ⊆ U → ∃ x ∈ q, ∃ y ∈ q, R.Adj x y
  have hbad : ¬ Good univ := by
    rintro ⟨R,_,ht,_,hit⟩
    exact nohit ⟨R,ht,fun q hq => hit q hq (subset_univ _)⟩
  have hex : ∃ k, ∃ U : Finset (Fin n), U.card = k ∧ ¬ Good U := ⟨_,univ,rfl,hbad⟩
  obtain ⟨U, hu, bad⟩ := Nat.find_spec hex
  have hnon : U.Nonempty := by
    by_contra! he
    have hU : U = ∅ := by simpa using he
    apply bad
    refine ⟨⊥, bot_le, cliqueFree_bot (by norm_num), by simp, ?_⟩
    intro q hq hqU
    have hq0 : q = ∅ := by simpa [hU] using hqU
    have := hq.2
    simp [hq0] at this
  refine ⟨U,hnon,?_⟩
  intro v hv N
  have hsm : Good (U.erase v) := by
    by_contra h
    have hm := Nat.find_min' hex (show ∃ T : Finset (Fin n),
      T.card = (U.erase v).card ∧ ¬ Good T from ⟨_,rfl,h⟩)
    have he := Finset.card_erase_lt_of_mem hv
    omega
  obtain ⟨R,sub,tf,supp,hit⟩ := hsm
  have blocked : ¬ ∃ A ⊆ N, R.IsIndepSet (A : Set (Fin n)) ∧
        ∀ q : Finset (Fin n), q.Nonempty →
          Maximal (fun t : Finset (Fin n) => t ⊆ N ∧ G.IsClique (t : Set (Fin n))) q →
          (∃ x ∈ q, x ∈ A) ∨ ∃ x ∈ q, ∃ y ∈ q, R.Adj x y := by
    rintro ⟨A,hA,hi,hl⟩
    exact bad (extend_star G R U v hv A hA hi sub tf supp hit hl)
  exact ⟨R, sub, tf, blocked⟩

/-- A least vertex set with no partial solution supplies a bad link at every vertex. -/
lemma bad_core (hsmall : H1) {n : ℕ} (G : SimpleGraph (Fin n))
    (nohit : ¬ ∃ F : SimpleGraph (Fin n), F.CliqueFree 3 ∧
      ∀ q, G.IsBigMaximalClique q → ∃ x ∈ q, ∃ y ∈ q, F.Adj x y) :
    ∃ U : Finset (Fin n), U.Nonempty ∧ ∀ v ∈ U,
      let N := U.filter (G.Adj v)
      8 ≤ (N.filter fun x => ∃ y ∈ N, G.Adj x y).card ∧
      ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
        ¬ ∃ A ⊆ N, R.IsIndepSet (A : Set (Fin n)) ∧
          ∀ q : Finset (Fin n), q.Nonempty →
            Maximal (fun t : Finset (Fin n) => t ⊆ N ∧ G.IsClique (t : Set (Fin n))) q →
            (∃ x ∈ q, x ∈ A) ∨ ∃ x ∈ q, ∃ y ∈ q, R.Adj x y := by
  obtain ⟨U, ne, core⟩ := obstructed_links G nohit
  refine ⟨U, ne, ?_⟩
  intro v hv N
  obtain ⟨R, sub, tf, blocked⟩ := core v hv
  refine ⟨?_, R, sub, tf, blocked⟩
  by_contra! small
  exact blocked (hsmall n G R N sub tf (by omega))

/-- Complementing an open neighborhood gives a transversal of this exact size. -/
lemma bound_by_degree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    G.cliqueTransversalNumber ≤ n - (univ.filter (G.Adj v)).card := by
  classical
  let N := univ.filter (G.Adj v)
  have hhit : G.IsCliqueTransversal Nᶜ := by
    intro t ht
    by_contra! h
    have hAdj (w : Fin n) (hw : w ∈ t) : G.Adj v w :=
      (mem_filter.mp (not_not.mp (by simpa only [mem_compl] using h w hw))).2
    have hc : G.IsClique (↑(insert v t) : Set (Fin n)) := by
      rw [coe_insert]
      exact ht.1.1.insert (fun w hw _ => hAdj w hw)
    have hv : v ∈ t := ht.1.2 hc (subset_insert _ _) (mem_insert_self _ _)
    exact G.irrefl (hAdj v hv)
  exact csInf_le' ⟨Nᶜ, hhit, by rw [card_compl, Fintype.card_fin]⟩

/-- The seven-vertex extension calculation suffices for a free eight-set
as soon as the triangle-free Ramsey bound guarantees an independent eight-set. -/
lemma bound_eight (hsmall : H1) {n : ℕ} (G : SimpleGraph (Fin n))
    (hRam : 8 ≤ Erdos151.H n) : G.cliqueTransversalNumber ≤ n - 8 := by
  classical
  by_cases hit : ∃ F : SimpleGraph (Fin n), F.CliqueFree 3 ∧
      ∀ q, G.IsBigMaximalClique q → ∃ x ∈ q, ∃ y ∈ q, F.Adj x y
  · obtain ⟨F, tf, meets⟩ := hit
    exact (bound_of_hitting G F tf meets).trans (Nat.sub_le_sub_left hRam n)
  obtain ⟨U, nonempty, core⟩ := bad_core hsmall G hit
  obtain ⟨v, hv⟩ := nonempty
  have eight := (core v hv).1
  have sub : ((U.filter (G.Adj v)).filter
      fun x => ∃ y ∈ U.filter (G.Adj v), G.Adj x y) ⊆ univ.filter (G.Adj v) := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hx).1).2⟩
  exact (bound_by_degree G v).trans (Nat.sub_le_sub_left (eight.trans (card_le_card sub)) n)

/-- If two nonadjacent centers have guards with small union, the rest contains
eight free vertices, which can be combined with the two centers. -/
lemma two_guards (hsmall : H1) (hRam : ∀ m, 28 ≤ m → 8 ≤ Erdos151.H m)
    {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 40 ≤ n) {x y : Fin n}
    (hne : x ≠ y) (hxy : ¬ G.Adj x y) {D E : Finset (Fin n)}
    (hD : D ⊆ univ.filter (G.Adj x)) (hE : E ⊆ univ.filter (G.Adj y))
    (gx : ∀ t, G.IsBigMaximalClique t → x ∈ t → ∃ z ∈ t, z ∈ D)
    (gy : ∀ t, G.IsBigMaximalClique t → y ∈ t → ∃ z ∈ t, z ∈ E)
    (price : (D ∪ E).card ≤ 10) : G.cliqueTransversalNumber ≤ n - 10 := by
  classical
  let A : Finset (Fin n) := {x,y}
  let B := A ∪ (D ∪ E)
  have ca : A.card = 2 := by simp [A, hne]
  have hab : A ⊆ B := subset_union_left
  have cb : B.card ≤ 12 := by
    have h := card_union_le A (D ∪ E)
    change (A ∪ (D ∪ E)).card ≤ 12
    omega
  have avoid (z) (hz : z ∈ D ∪ E) : z ∉ A := by
    rcases mem_union.mp hz with hz | hz
    · have e := (mem_filter.mp (hD hz)).2
      intro h
      rcases mem_insert.mp h with rfl | h
      · exact G.irrefl e
      · rw [mem_singleton.mp h] at e
        exact hxy e
    · have e := (mem_filter.mp (hE hz)).2
      intro h
      rcases mem_insert.mp h with rfl | h
      · exact hxy e.symm
      · rw [mem_singleton.mp h] at e
        exact G.irrefl e
  have guarded (t) (ht : G.IsBigMaximalClique t) (meet : ∃ z ∈ t, z ∈ A) :
      ∃ z ∈ t, z ∈ B \ A := by
    obtain ⟨z, htZ, hz⟩ := meet
    have hit : ∃ w ∈ t, w ∈ D ∪ E := by
      rcases mem_insert.mp hz with rfl | hz
      · obtain ⟨w, hw, hd⟩ := gx t ht htZ
        exact ⟨w, hw, mem_union_left _ hd⟩
      · rw [mem_singleton.mp hz] at htZ
        obtain ⟨w, hw, he⟩ := gy t ht htZ
        exact ⟨w, hw, mem_union_right _ he⟩
    obtain ⟨w, hw, hu⟩ := hit
    exact ⟨w, hw, mem_sdiff.mpr ⟨mem_union_right _ hu, avoid w hu⟩⟩
  let W := Bᶜ
  have hW : Fintype.card (↥W) = n - B.card := by simp [W]
  let f := Fintype.equivFinOfCardEq hW
  let e := f.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ W))
  have cover (z : Fin n) (hz : z ∉ B) : ∃ i, e i = z := by
    let a : ↥W := ⟨z, mem_compl.mpr hz⟩
    exact ⟨f a, by simp [e, a]⟩
  have d := delete_block G A B hab guarded e cover
  have r := bound_eight hsmall (G.comap e) (hRam _ (by omega))
  have lower := card_le_card hab
  calc
    G.cliqueTransversalNumber ≤ (G.comap e).cliqueTransversalNumber + (B.card - A.card) := d
    _ ≤ (n - B.card - 8) + (B.card - A.card) := Nat.add_le_add_right r _
    _ = n - 10 := by omega

/-- The unrestricted threshold-ten case follows from the two local finite
assertions and the classical Ramsey inputs. No residual jump hypothesis is used. -/
lemma threshold_ten (hsmall : H1) (classify : H3) (ram : H4) {n : ℕ}
    (G : SimpleGraph (Fin n)) (hTen : Erdos151.H n = 10) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  classical
  by_contra failed
  have hn := ram.2.1 n hTen
  have fail10 : ¬ G.cliqueTransversalNumber ≤ n - 10 := by simpa [hTen] using failed
  let N (v : Fin n) := univ.filter (G.Adj v)
  have deg (v) : (N v).card ≤ 9 := by
    by_contra! h
    exact failed (neighborhood_bound G v (by change Erdos151.H n ≤ (N v).card; omega))
  have nohit : ¬ ∃ F : SimpleGraph (Fin n), F.CliqueFree 3 ∧
      ∀ q, G.IsBigMaximalClique q → ∃ x ∈ q, ∃ y ∈ q, F.Adj x y :=
    fun ⟨F, ht, h⟩ => failed (bound_of_hitting G F ht h)
  obtain ⟨U, nonempty, core⟩ := bad_core hsmall G nohit
  let W (v : Fin n) := U.filter (G.Adj v)
  let I (v : Fin n) := (W v).filter fun x => ∃ y ∈ W v, G.Adj x y
  have wSub (v) : W v ⊆ N v := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  have iSub (v) : I v ⊆ W v := filter_subset _ _
  have inU (v) : I v ⊆ U := (iSub v).trans (filter_subset _ _)
  have inN (v) : I v ⊆ N v := (iSub v).trans (wSub v)
  have noniso (v) (x) (hx : x ∈ I v) : ∃ y ∈ N v, G.Adj x y := by
    obtain ⟨y, hy, e⟩ := (mem_filter.mp hx).2
    exact ⟨y, wSub v hy, e⟩
  have notClique : ¬ G.IsClique (U : Set (Fin n)) := by
    intro hc
    obtain ⟨v, hv⟩ := nonempty
    obtain ⟨eight, R, _, _, blocked⟩ := core v hv
    change 8 ≤ (I v).card at eight
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (I v).card by omega)
    have haw := iSub v ha
    apply blocked
    refine ⟨{a}, singleton_subset_iff.mpr haw, ?_, ?_⟩
    · intro i hi j hj hij
      have hi' : i = a := mem_singleton.mp hi
      have hj' : j = a := mem_singleton.mp hj
      exact (hij (hi'.trans hj'.symm)).elim
    · intro q _ hq
      have wc : G.IsClique (W v : Set (Fin n)) := fun i hi j hj h =>
        hc (mem_filter.mp hi).1 (mem_filter.mp hj).1 h
      have hs : W v ⊆ q := hq.2 ⟨Subset.rfl, wc⟩ hq.1.1
      exact Or.inl ⟨a, hs haw, mem_singleton_self _⟩
  let Guard (v : Fin n) (D : Finset (Fin n)) := D ⊆ N v ∧
    ∀ q : Finset (Fin n), q.Nonempty →
      Maximal (fun t : Finset (Fin n) => t ⊆ N v ∧ G.IsClique (t : Set (Fin n))) q →
      ∃ z ∈ q, z ∈ D
  have meets {v D} (h : Guard v D) (t) (ht : G.IsBigMaximalClique t) (hv : v ∈ t) :
      ∃ z ∈ t, z ∈ D := by
    obtain ⟨ne, mx⟩ := erase_in_link G univ t v hv ht (subset_univ _)
    obtain ⟨z, hz, hd⟩ := h.2 (t.erase v) ne mx
    exact ⟨z, mem_of_mem_erase hz, hd⟩
  have expensive {x y : Fin n} (hne : x ≠ y) (hxy : ¬ G.Adj x y) {D E}
      (hd : Guard x D) (he : Guard y E) : 10 < (D ∪ E).card := by
    by_contra! low
    exact fail10 (two_guards hsmall ram.1 G hn hne hxy hd.1 he.1 (meets hd) (meets he) low)
  let Cheap (v : Fin n) := ∃ D, Guard v D ∧ D.card ≤ 5
  have cheapClique {x y : Fin n} (hx : Cheap x) (hy : Cheap y) (hne : x ≠ y) :
      G.Adj x y := by
    by_contra hxy
    obtain ⟨D, hd, cd⟩ := hx
    obtain ⟨E, he, ce⟩ := hy
    have hp := expensive hne hxy hd he
    have hu := card_union_le D E
    omega
  obtain ⟨v, hv, ordinary⟩ : ∃ v ∈ U, ¬ Cheap v := by
    by_contra! allCheap
    exact notClique (fun x hx y hy hxy => cheapClique (allCheap x hx) (allCheap y hy) hxy)
  have localCase (z) (hz : z ∈ U) (h : ¬ Cheap z) :=
    (classify.1 n G (N z) (I z) (deg z) (inN z) (core z hz).1 (noniso z)).resolve_left h
  let X := (I v).filter Cheap
  have xc : G.IsClique (X : Set (Fin n)) := fun x hx y hy hxy =>
    cheapClique (mem_filter.mp hx).2 (mem_filter.mp hy).2 hxy
  obtain ⟨x, hxi, hxx, y, hyi, hyx, hne, hxy, a, ha, exa, eya⟩ :=
    (localCase v hv ordinary).2 X (filter_subset _ _) xc
  have xOrd : ¬ Cheap x := fun h => hxx (mem_filter.mpr ⟨hxi, h⟩)
  have yOrd : ¬ Cheap y := fun h => hyx (mem_filter.mpr ⟨hyi, h⟩)
  have xv : v ∈ N x := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (inN v hxi)).2.symm⟩
  have yv : v ∈ N y := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (inN v hyi)).2.symm⟩
  have va : v ≠ a := (mem_filter.mp ha).2.ne
  obtain ⟨D, hd, cd, dv, da⟩ := (localCase x (inU v hxi) xOrd).1 v xv a
    (mem_filter.mpr ⟨mem_univ _, exa⟩) va
  obtain ⟨E, he, ce, ev, ea⟩ := (localCase y (inU v hyi) yOrd).1 v yv a
    (mem_filter.mpr ⟨mem_univ _, eya⟩) va
  have sub : ({v,a} : Finset (Fin n)) ⊆ D ∩ E := by
    intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact mem_inter.mpr ⟨dv, ev⟩
    · rw [mem_singleton.mp hb]
      exact mem_inter.mpr ⟨da, ea⟩
  have two := card_le_card sub
  rw [card_pair va] at two
  have sum := card_union_add_card_inter D E
  have hp := expensive hne hxy hd he
  omega



/-- Two nonadjacent nonisolated link vertices can both be retained at the hub. -/
lemma omit_link_pair {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {N q : Finset V} {x y : V} (xy : ¬ G.Adj x y)
    (wx : ∃ z ∈ N, G.Adj x z) (wy : ∃ z ∈ N, G.Adj y z)
    (_ne : q.Nonempty)
    (hq : Maximal (fun t : Finset V => t ⊆ N ∧ G.IsClique (t : Set V)) q) :
    ∃ z ∈ q, z ≠ x ∧ z ≠ y := by
  classical
  by_contra! miss
  have choices (z) (hz : z ∈ q) : z = x ∨ z = y := or_iff_not_imp_left.mpr (miss z hz)
  have singleton_bad (a : V) (allEq : ∀ z ∈ q, z = a) (w : ∃ z ∈ N, G.Adj a z) : False := by
    obtain ⟨b, hb, ab⟩ := w
    have larger : G.IsClique (↑(insert b q) : Set V) := by
      rw [coe_insert]
      exact hq.1.2.insert (fun z hz _ => (allEq z hz) ▸ ab.symm)
    have inq := hq.2 ⟨insert_subset hb hq.1.1, larger⟩ (subset_insert _ _) (mem_insert_self _ _)
    exact ab.ne (allEq b inq).symm
  by_cases hx : x ∈ q
  · apply singleton_bad x _ wx
    intro z hz
    rcases choices z hz with e | rfl
    · exact e
    by_contra h
    exact xy (hq.1.2 hx hz (fun eq => h eq.symm))
  · apply singleton_bad y _ wy
    intro z hz
    exact (choices z hz).resolve_left (fun e => hx (e ▸ hz))

/-- A guarded set of three costs at most nineteen vertices, leaving a free eight-set. -/
lemma three_in_block (small : H1) (ram : ∀ m, 28 ≤ m → 8 ≤ Erdos151.H m)
    {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 47 ≤ n) (A B : Finset (Fin n))
    (ab : A ⊆ B) (a3 : A.card = 3) (b19 : B.card ≤ 19)
    (guarded : ∀ q, G.IsBigMaximalClique q → (∃ z ∈ q, z ∈ A) → ∃ z ∈ q, z ∈ B \ A) :
    G.cliqueTransversalNumber ≤ n - 11 := by
  classical
  let W := Bᶜ
  have hW : Fintype.card (↥W) = n - B.card := by simp [W]
  let f := Fintype.equivFinOfCardEq hW
  let e := f.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ W))
  have cover (z : Fin n) (hz : z ∉ B) : ∃ i, e i = z := by
    let a : ↥W := ⟨z, mem_compl.mpr hz⟩
    exact ⟨f a, by simp [e, a]⟩
  have d := delete_block G A B ab guarded e cover
  have r := bound_eight small (G.comap e) (ram _ (by omega))
  have lower := card_le_card ab
  omega

/-- The full threshold-eleven case uses a hub and two nonadjacent neighbors. -/
lemma threshold_eleven (small : H1) (localFacts : H3) (ram : H4) {n : ℕ}
    (G : SimpleGraph (Fin n)) (eleven : Erdos151.H n = 11) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  classical
  by_contra fail
  have hn := ram.2.2 n eleven
  let N (v : Fin n) := univ.filter (G.Adj v)
  let P (v : Fin n) := (N v).filter fun a => ∃ b ∈ N v, G.Adj a b
  have deg (v) : (N v).card ≤ 10 := by
    by_contra! h
    exact fail (neighborhood_bound G v (by change Erdos151.H n ≤ (N v).card; omega))
  have nohit : ¬ ∃ F : SimpleGraph (Fin n), F.CliqueFree 3 ∧
      ∀ q, G.IsBigMaximalClique q → ∃ x ∈ q, ∃ y ∈ q, F.Adj x y :=
    fun ⟨F, tf, hits⟩ => fail (bound_of_hitting G F tf hits)
  obtain ⟨U, nonempty, core⟩ := bad_core small G nohit
  obtain ⟨v, hv, minimum⟩ := U.exists_min_image (fun z => (P z).card) nonempty
  let W := U.filter (G.Adj v)
  have wsub : W ⊆ N v := by
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩
  obtain ⟨size, R, sub, tf, blocked⟩ := core v hv
  have p8 : 8 ≤ (P v).card := size.trans (card_le_card (by
    intro z hz
    obtain ⟨hw, y, hy, edge⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨wsub hw, y, wsub hy, edge⟩))
  let k (a : Fin n) := ((N v).filter (G.Adj a)).card
  let cost (a : Fin n) := if 4 ≤ k a then 3 else if 3 ≤ k a ∨ 9 ≤ (P v).card then 4 else 5
  obtain ⟨x, hx, y, hy, distinct, xy, kx, ky, price⟩ :=
    localFacts.2.1 n G R W (N v) wsub (deg v) sub tf blocked
  change cost x + cost y ≤ 8 at price
  have wing (a : Fin n) (ha : a ∈ W) (ka : 2 ≤ k a) :
      ∃ D ⊆ ((N a).erase v).filter (fun z => ¬ G.Adj v z),
        D.card ≤ cost a ∧ ∀ q, G.IsBigMaximalClique q → a ∈ q →
          ∃ z ∈ q, z ≠ a ∧ (z ∈ D ∨ G.Adj v z) := by
    have va : v ∈ N a := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.symm⟩
    have swap : (N a).filter (G.Adj v) = (N v).filter (G.Adj a) := by
      ext z
      simp [N, and_comm]
    have localGuard := localFacts.2.2 n G (N a) v (P v).card (deg a) va p8
      (minimum a (mem_filter.mp ha).1)
    dsimp only at localGuard
    rw [swap] at localGuard
    obtain ⟨D, ds, cd, hit⟩ := localGuard ka
    refine ⟨D, ds, cd, ?_⟩
    intro q hq aq
    obtain ⟨hne, hmax⟩ := erase_in_link G univ q a aq hq (subset_univ _)
    obtain ⟨z, hz, gz⟩ := hit (q.erase a) hne hmax
    exact ⟨z, mem_of_mem_erase hz, (mem_erase.mp hz).1, gz⟩
  obtain ⟨D, ds, cd, hitx⟩ := wing x hx kx
  obtain ⟨E, es, ce, hity⟩ := wing y hy ky
  have vx := (mem_filter.mp hx).2
  have vy := (mem_filter.mp hy).2
  let A : Finset (Fin n) := {v,x,y}
  let B := insert v (N v ∪ (D ∪ E))
  have a3 : A.card = 3 := by simp [A, vx.ne, vy.ne, distinct]
  have ab : A ⊆ B := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_insert_self _ _
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_insert_of_mem (mem_union_left _ (wsub hx))
    rw [mem_singleton.mp hz]
    exact mem_insert_of_mem (mem_union_left _ (wsub hy))
  have b19 : B.card ≤ 19 := by
    have h := card_insert_le v (N v ∪ (D ∪ E))
    have u := card_union_le (N v) (D ∪ E)
    have t := card_union_le D E
    have dv := deg v
    change (insert v (N v ∪ (D ∪ E))).card ≤ 19
    omega
  have guarded (q) (hq : G.IsBigMaximalClique q) (meet : ∃ z ∈ q, z ∈ A) :
      ∃ z ∈ q, z ∈ B \ A := by
    have safe {z : Fin n} (zb : z ∈ B) (zv : z ≠ v) (zx : z ≠ x) (zy : z ≠ y) :
        z ∈ B \ A := mem_sdiff.mpr ⟨zb, by simp [A, zv, zx, zy]⟩
    have exterior {z : Fin n} (zd : z ∈ D ∪ E) : z ∈ B \ A := by
      have h : z ≠ v ∧ ¬ G.Adj v z := by
        rcases mem_union.mp zd with hd | he
        · exact ⟨(mem_erase.mp (mem_filter.mp (ds hd)).1).1, (mem_filter.mp (ds hd)).2⟩
        · exact ⟨(mem_erase.mp (mem_filter.mp (es he)).1).1, (mem_filter.mp (es he)).2⟩
      exact safe (mem_insert_of_mem (mem_union_right _ zd)) h.1
        (fun e => h.2 (e ▸ vx)) (fun e => h.2 (e ▸ vy))
    have inside {z : Fin n} (vz : G.Adj v z) (zx : z ≠ x) (zy : z ≠ y) :
        z ∈ B \ A := safe (mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,vz⟩)))
          vz.ne.symm zx zy
    obtain ⟨a, aq, ha⟩ := meet
    rcases mem_insert.mp ha with atHub | ha
    · rw [atHub] at aq
      obtain ⟨ne, mx⟩ := erase_in_link G univ q v aq hq (subset_univ _)
      have neighbor (b : Fin n) (kb : 2 ≤ k b) : ∃ z ∈ N v, G.Adj b z := by
        obtain ⟨z, hz⟩ := card_pos.mp (show 0 < ((N v).filter (G.Adj b)).card from
          lt_of_lt_of_le (by decide : 0 < 2) kb)
        exact ⟨z, (mem_filter.mp hz).1, (mem_filter.mp hz).2⟩
      obtain ⟨z, hz, zx, zy⟩ := omit_link_pair G xy (neighbor x kx) (neighbor y ky) ne mx
      exact ⟨z, mem_of_mem_erase hz, inside (mem_filter.mp (mx.1.1 hz)).2 zx zy⟩
    rcases mem_insert.mp ha with rfl | ha
    · obtain ⟨z, zq, zx, zd | zv⟩ := hitx q hq aq
      · exact ⟨z, zq, exterior (mem_union_left _ zd)⟩
      refine ⟨z, zq, inside zv zx ?_⟩
      rintro rfl
      exact xy (hq.1.1 aq zq distinct)
    rw [mem_singleton.mp ha] at aq
    obtain ⟨z, zq, zy, ze | zv⟩ := hity q hq aq
    · exact ⟨z, zq, exterior (mem_union_right _ ze)⟩
    refine ⟨z, zq, inside zv ?_ zy⟩
    rintro rfl
    exact xy (hq.1.1 zq aq distinct)
  exact fail (by simpa [eleven] using three_in_block small ram.1 G hn A B ab a3 b19 guarded)


/-- In a triangle, none of the three edges can be a newly added edge whose endpoints
had no common neighbor. -/
lemma old_triangle_side {V : Type} (G : SimpleGraph V) (u v : V)
    (apart : ¬ ∃ w, G.Adj u w ∧ G.Adj v w) {x y z : V}
    (xy : (G ⊔ edge u v).Adj x y) (xz : (G ⊔ edge u v).Adj x z)
    (yz : (G ⊔ edge u v).Adj y z) : G.Adj x y := by
  have xnz := xz.ne
  have ynz := yz.ne
  change G.Adj x y ∨ (edge u v).Adj x y at xy
  change G.Adj x z ∨ (edge u v).Adj x z at xz
  change G.Adj y z ∨ (edge u v).Adj y z at yz
  rcases xy with old | added
  · exact old
  rcases (edge_adj ..).mp added with ⟨h | h, _⟩
  · obtain ⟨rfl, rfl⟩ := h
    have ax : G.Adj x z := xz.resolve_right (by simp [edge_adj, Ne.symm xnz, Ne.symm ynz])
    have ay : G.Adj y z := yz.resolve_right (by simp [edge_adj, Ne.symm xnz, Ne.symm ynz])
    exact (apart ⟨z, ax, ay⟩).elim
  · obtain ⟨rfl, rfl⟩ := h
    have ax : G.Adj x z := xz.resolve_right (by simp [edge_adj, Ne.symm xnz, Ne.symm ynz])
    have ay : G.Adj y z := yz.resolve_right (by simp [edge_adj, Ne.symm xnz, Ne.symm ynz])
    exact (apart ⟨z, ay, ax⟩).elim

/-- Every graph has a spanning extension with the same triangles in which every
nonedge has a common neighbor. Every original big maximal clique is still maximal. -/
lemma saturate_triangles {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ F : SimpleGraph (Fin n), G ≤ F ∧
      (∀ ⦃x y z⦄, F.Adj x y → F.Adj x z → F.Adj y z → G.Adj x y) ∧
      (∀ t, G.IsBigMaximalClique t → F.IsBigMaximalClique t) ∧
      (∀ u v, u ≠ v → ¬ F.Adj u v → ∃ w, F.Adj u w ∧ F.Adj v w) := by
  let P (F : SimpleGraph (Fin n)) : Prop :=
    ∀ ⦃x y z⦄, F.Adj x y → F.Adj x z → F.Adj y z → G.Adj x y
  have base : P G := by
    intro x y z h _ _
    exact h
  obtain ⟨F, gf, best⟩ := Finite.exists_le_maximal base
  have old : P F := best.1
  refine ⟨F, gf, old, ?_, ?_⟩
  · intro t ht
    refine ⟨⟨ht.1.1.mono gf, ?_⟩, ht.2⟩
    intro s hs ts x hx
    by_contra xt
    have allAdj (y) (hy : y ∈ t) : G.Adj x y := by
      obtain ⟨a, b, ha, hb, ab⟩ := one_lt_card_iff.mp ht.2
      have third : ∃ z ∈ t, y ≠ z := by
        by_cases ya : y = a
        · exact ⟨b, hb, ya ▸ ab⟩
        · exact ⟨a, ha, ya⟩
      obtain ⟨z, hz, yz⟩ := third
      exact old (hs hx (ts hy) (fun h => xt (h ▸ hy)))
        (hs hx (ts hz) (fun h => xt (h ▸ hz))) (hs (ts hy) (ts hz) yz)
    have bigger : G.IsClique (↑(insert x t) : Set (Fin n)) := by
      rw [coe_insert]
      exact ht.1.1.insert (fun y hy _ => allAdj y hy)
    exact xt (ht.1.2 bigger (subset_insert _ _) (mem_insert_self _ _))
  · intro u v uv missing
    by_contra apart
    have extP : P (F ⊔ edge u v) := by
      intro x y z xy xz yz
      exact old (old_triangle_side F u v apart xy xz yz)
        (old_triangle_side F u v apart xz xy yz.symm)
        (old_triangle_side F u v apart yz xy.symm xz.symm)
    exact (lt_sup_edge F u v uv missing).not_ge (best.2 extP le_sup_left)

lemma transversal_mono_cliques {n : ℕ} (G F : SimpleGraph (Fin n))
    (keep : ∀ t, G.IsBigMaximalClique t → F.IsBigMaximalClique t) :
    G.cliqueTransversalNumber ≤ F.cliqueTransversalNumber := by
  have ex : {k | ∃ T : Finset (Fin n), F.IsCliqueTransversal T ∧ T.card = k}.Nonempty := by
    refine ⟨univ.card, univ, ?_, rfl⟩
    intro t ht
    obtain ⟨x, _, hx, _, _⟩ := one_lt_card_iff.mp ht.2
    exact ⟨x, hx, mem_univ _⟩
  obtain ⟨T, hits, size⟩ := Nat.sInf_mem ex
  exact csInf_le' ⟨T, (fun t ht => hits t (keep t ht)), size⟩

/-- Guard several vertices simultaneously. Each protected vertex has a neighbor
that extends every retained clique through it. The guards for different vertices
may coincide. -/
lemma common_neighbor_guards {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (A D : Finset V) (sep : Disjoint A D)
    (witness : ∀ x ∈ A, ∃ v, G.Adj v x ∧
      ∀ y, G.Adj x y → ¬ G.Adj v y → y ∈ D) :
    ∀ t, G.IsBigMaximalClique t → (∃ x ∈ t, x ∈ A) → ∃ y ∈ t, y ∈ (A ∪ D) \ A := by
  intro t ht ⟨x, xt, xa⟩
  obtain ⟨v, vx, guard⟩ := witness x xa
  by_contra miss
  have extend (y) (yt : y ∈ t) : G.Adj v y := by
    by_cases eq : x = y
    · exact eq ▸ vx
    by_contra vy
    have yd := guard y (ht.1.1 xt yt eq) vy
    exact miss ⟨y, yt, mem_sdiff.mpr
      ⟨mem_union_right _ yd, fun ya => Finset.disjoint_left.mp sep ya yd⟩⟩
  have bigger : G.IsClique (↑(insert v t) : Set V) := by
    rw [coe_insert]
    exact ht.1.1.insert (fun y hy _ => extend y hy)
  have vt := ht.1.2 bigger (subset_insert _ _) (mem_insert_self _ _)
  exact G.irrefl (extend v vt)

/-- A big maximal clique escapes every open neighborhood. -/
lemma escapes_neighbor {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (v : V) (t : Finset V) (ht : G.IsBigMaximalClique t) :
    ∃ x ∈ t, ¬ G.Adj v x := by
  by_contra! allAdj
  have bigger : G.IsClique (↑(insert v t) : Set V) := by
    rw [coe_insert]
    exact ht.1.1.insert (fun x hx _ => allAdj x hx)
  exact G.irrefl (allAdj v (ht.1.2 bigger (subset_insert _ _) (mem_insert_self _ _)))

/-- Two neighborhoods may be kept together after covering the edges between their
exclusive parts. Vertices in their intersection may all be kept. -/
lemma union_of_two_neighbors {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n)
    (C : Finset (Fin n))
    (cover : ∀ x y, G.Adj u x → ¬ G.Adj v x → G.Adj v y → ¬ G.Adj u y →
      G.Adj x y → x ∈ C ∨ y ∈ C) :
    let S := univ.filter (fun x => (G.Adj u x ∨ G.Adj v x) ∧ x ∉ C)
    G.cliqueTransversalNumber ≤ n - S.card := by
  let S := univ.filter (fun x => (G.Adj u x ∨ G.Adj v x) ∧ x ∉ C)
  have hits : G.IsCliqueTransversal Sᶜ := by
    intro t ht
    by_contra! miss
    have inside (x) (hx : x ∈ t) : (G.Adj u x ∨ G.Adj v x) ∧ x ∉ C := by
      have hs : x ∈ S := by simpa using miss x hx
      exact (mem_filter.mp hs).2
    obtain ⟨x, xt, xv⟩ := escapes_neighbor G v t ht
    obtain ⟨y, yt, yu⟩ := escapes_neighbor G u t ht
    obtain ⟨xu, xc⟩ := inside x xt
    obtain ⟨yv, yc⟩ := inside y yt
    have xy : x ≠ y := fun eq => yu (eq ▸ xu.resolve_right xv)
    exact (cover x y (xu.resolve_right xv) xv (yv.resolve_left yu) yu (ht.1.1 xt yt xy)).elim xc yc
  have bound : G.cliqueTransversalNumber ≤ Sᶜ.card := csInf_le' ⟨Sᶜ, hits, rfl⟩
  rw [card_compl, Fintype.card_fin] at bound
  exact bound


/-- The degrees at an endpoint set bound its number of edge incidences.
An allowance of one extra incidence still gives Hall's inequality by parity. -/
lemma distinct_endpoints {V : Type} [Fintype V] (L : SimpleGraph V)
    (small : ∀ t : Finset V, ∑ x ∈ t, Nat.card (L.neighborSet x) ≤ t.card * 2 + 1) :
    ∃ f : L.edgeSet → V, Function.Injective f ∧ ∀ e, f e ∈ (e.val : Sym2 V) := by
  classical
  let ends (e : L.edgeSet) := e.val.toFinset
  have hall (s : Finset L.edgeSet) : s.card ≤ (s.biUnion ends).card := by
    let t := s.biUnion ends
    let inc (e : L.edgeSet) (x : V) := x ∈ ends e
    have two (e) (he : e ∈ s) : 2 ≤ (t.bipartiteAbove inc e).card := by
      have eq : t.bipartiteAbove inc e = ends e := by
        ext x
        exact ⟨fun h => (mem_filter.mp h).2,
          fun h => mem_filter.mpr ⟨mem_biUnion.mpr ⟨e, he, h⟩, h⟩⟩
      rw [eq]
      exact (Sym2.card_toFinset_of_not_isDiag _ (L.not_isDiag_of_mem_edgeSet e.property)).ge
    have atMost (x : V) (_ : x ∈ t) : (s.bipartiteBelow inc x).card ≤ L.degree x := by
      rw [← L.card_incidenceFinset_eq_degree]
      apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      intro e he
      apply (L.mem_incidenceFinset x e.val).mpr
      exact ⟨e.property, Sym2.mem_toFinset.mp (mem_filter.mp he).2⟩
    have count : s.card * 2 ≤ t.card * 2 + 1 := calc
      s.card * 2 = ∑ _e ∈ s, 2 := by simp
      _ ≤ ∑ e ∈ s, (t.bipartiteAbove inc e).card := sum_le_sum two
      _ = ∑ x ∈ t, (s.bipartiteBelow inc x).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow inc
      _ ≤ ∑ x ∈ t, L.degree x := sum_le_sum atMost
      _ = ∑ x ∈ t, Nat.card (L.neighborSet x) := by
        simp only [Nat.card_eq_fintype_card, L.card_neighborSet_eq_degree]
      _ ≤ _ := small t
    change s.card ≤ t.card
    omega
  obtain ⟨f, inj, good⟩ := (all_card_le_biUnion_card_iff_existsInjective' ends).mp hall
  exact ⟨f, inj, fun e => Sym2.mem_toFinset.mp (good e)⟩

set_option maxHeartbeats 2500000 in
/-- A link with at most one incidence in excess of degree two extends every retained-edge choice.
The representative of a retained edge is left out. The representative of every
other edge and every isolated vertex can be included. -/
lemma sparse_link_extension {n : ℕ} (G R : SimpleGraph (Fin n)) (N : Finset (Fin n))
    (sub : R ≤ G) (small : ∑ x ∈ N, ((N.filter (G.Adj x)).card - 2) ≤ 1) :
    ∃ A ⊆ N, R.IsIndepSet (A : Set (Fin n)) ∧
      ∀ q : Finset (Fin n), q.Nonempty →
        Maximal (fun t : Finset (Fin n) => t ⊆ N ∧ G.IsClique (t : Set (Fin n))) q →
        (∃ x ∈ q, x ∈ A) ∨ ∃ x ∈ q, ∃ y ∈ q, R.Adj x y := by
  classical
  let L : SimpleGraph (Fin n) := {
    Adj := fun x y => x ∈ N ∧ y ∈ N ∧ G.Adj x y
    symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
    loopless := ⟨fun _ h => G.irrefl h.2.2⟩ }
  let cost (x : Fin n) := (N.filter (G.Adj x)).card - 2
  have deg (x : Fin n) : L.degree x ≤ 2 + (if x ∈ N then cost x else 0) := by
    rw [← L.card_neighborFinset_eq_degree]
    by_cases hx : x ∈ N
    · have incl : L.neighborFinset x ⊆ N.filter (G.Adj x) := by
        intro y hy
        have h : L.Adj x y := (L.mem_neighborFinset _ _).mp hy
        exact mem_filter.mpr ⟨h.2.1, h.2.2⟩
      have := card_le_card incl
      simp only [if_pos hx, cost]
      omega
    · have empty : L.neighborFinset x = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        have h : L.Adj x y := (L.mem_neighborFinset _ _).mp hy
        exact hx h.1
      simp [empty, hx]
  have budget (t : Finset (Fin n)) : ∑ x ∈ t, L.degree x ≤ t.card * 2 + 1 := calc
    _ ≤ ∑ x ∈ t, (2 + (if x ∈ N then cost x else 0)) := sum_le_sum fun x _ => deg x
    _ = t.card * 2 + ∑ x ∈ t.filter (· ∈ N), cost x := by simp [sum_add_distrib, sum_filter]
    _ ≤ t.card * 2 + ∑ x ∈ N, cost x := Nat.add_le_add_left (sum_le_sum_of_subset
      (show t.filter (· ∈ N) ⊆ N from fun _ h => (mem_filter.mp h).2)) _
    _ ≤ _ := Nat.add_le_add_left small _
  have sizes (t : Finset (Fin n)) : ∑ x ∈ t, Nat.card (L.neighborSet x) ≤ t.card * 2 + 1 := by
    simpa only [Nat.card_eq_fintype_card, L.card_neighborSet_eq_degree] using budget t
  obtain ⟨f, inj, endpoint⟩ := distinct_endpoints L sizes
  let A := N.filter (fun x => ¬ ∃ e : L.edgeSet, e.val ∈ R.edgeSet ∧ f e = x)
  refine ⟨A, filter_subset _ _, ?_, ?_⟩
  · intro x hx y hy _ red
    have lx : L.Adj x y := ⟨(mem_filter.mp hx).1, (mem_filter.mp hy).1, sub red⟩
    let e : L.edgeSet := ⟨s(x, y), lx⟩
    have ends : f e = x ∨ f e = y := Sym2.mem_iff.mp (endpoint e)
    rcases ends with left | right
    · exact (mem_filter.mp hx).2 ⟨e, red, left⟩
    · exact (mem_filter.mp hy).2 ⟨e, red, right⟩
  · intro q ne maximal
    obtain ⟨only, rfl⟩ | nontrivial := ne.exists_eq_singleton_or_nontrivial
    · left
      refine ⟨only, mem_singleton_self _, mem_filter.mpr ⟨maximal.1.1 (mem_singleton_self _), ?_⟩⟩
      rintro ⟨e, _, h⟩
      have oe : only ∈ e.val := h ▸ endpoint e
      let y := Sym2.Mem.other oe
      have ly : L.Adj only y := by
        apply L.mem_edgeSet.mp
        rw [show s(only, y) = e.val from Sym2.other_spec oe]
        exact e.property
      have cl : G.IsClique (({y, only} : Finset (Fin n)) : Set (Fin n)) := by
        rw [coe_insert, coe_singleton]
        exact isClique_pair.mpr (fun _ => ly.2.2.symm)
      have subN : insert y {only} ⊆ N := insert_subset ly.2.1 maximal.1.1
      have yo := maximal.2 ⟨subN, cl⟩ (subset_insert _ _) (mem_insert_self y _)
      exact ly.ne ((mem_singleton.mp yo).symm)
    · obtain ⟨x, xt, y, yt, xy⟩ := nontrivial
      by_cases red : R.Adj x y
      · exact Or.inr ⟨x, xt, y, yt, red⟩
      have lx : L.Adj x y := ⟨maximal.1.1 xt, maximal.1.1 yt, maximal.1.2 xt yt xy⟩
      let e : L.edgeSet := ⟨s(x, y), lx⟩
      have ends : f e = x ∨ f e = y := Sym2.mem_iff.mp (endpoint e)
      have inq : f e ∈ q := ends.elim (fun h => h ▸ xt) (fun h => h ▸ yt)
      refine Or.inl ⟨f e, inq, mem_filter.mpr ⟨maximal.1.1 inq, ?_⟩⟩
      rintro ⟨d, dr, same⟩
      have de := inj same
      subst d
      exact red dr


/-- Failure to extend through a vertex forces at least two incidences beyond
degree two in its internal link. -/
lemma link_excess_of_obstruction {n : ℕ} (G R : SimpleGraph (Fin n)) (N : Finset (Fin n))
    (sub : R ≤ G)
    (blocked : ¬ ∃ A ⊆ N, R.IsIndepSet (A : Set (Fin n)) ∧
      ∀ q : Finset (Fin n), q.Nonempty →
        Maximal (fun t : Finset (Fin n) => t ⊆ N ∧ G.IsClique (t : Set (Fin n))) q →
        (∃ x ∈ q, x ∈ A) ∨ ∃ x ∈ q, ∃ y ∈ q, R.Adj x y) :
    2 ≤ ∑ x ∈ N, ((N.filter (G.Adj x)).card - 2) := by
  by_contra! small
  exact blocked (sparse_link_extension G R N sub (by omega))

/-- Every counterexample to the triangle-free hitting construction has an induced
core with link excess at least two at every vertex. -/
lemma dense_triangle_core {n : ℕ} (G : SimpleGraph (Fin n))
    (nohit : ¬ ∃ F : SimpleGraph (Fin n), F.CliqueFree 3 ∧
      ∀ q, G.IsBigMaximalClique q → ∃ x ∈ q, ∃ y ∈ q, F.Adj x y) :
    ∃ U : Finset (Fin n), U.Nonempty ∧ ∀ v ∈ U,
      let N := U.filter (G.Adj v)
      2 ≤ ∑ x ∈ N, ((N.filter (G.Adj x)).card - 2) := by
  obtain ⟨U, ne, core⟩ := obstructed_links G nohit
  refine ⟨U, ne, ?_⟩
  intro v hv N
  obtain ⟨R, sub, _, blocked⟩ := core v hv
  exact link_excess_of_obstruction G R N sub blocked

/-- A removable vertex at every nonempty induced subgraph suffices. -/
theorem bound_of_peelable_triangle_links {n : ℕ} (G : SimpleGraph (Fin n))
    (peel : ∀ U : Finset (Fin n), U.Nonempty → ∃ v ∈ U,
      let N := U.filter (G.Adj v)
      ∑ x ∈ N, ((N.filter (G.Adj x)).card - 2) ≤ 1) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  by_cases good : ∃ F : SimpleGraph (Fin n), F.CliqueFree 3 ∧
      ∀ q, G.IsBigMaximalClique q → ∃ x ∈ q, ∃ y ∈ q, F.Adj x y
  · obtain ⟨F, tf, hits⟩ := good
    exact bound_of_hitting G F tf hits
  obtain ⟨U, ne, core⟩ := dense_triangle_core G good
  obtain ⟨v, hv, low⟩ := peel U ne
  exact (Nat.not_succ_le_self 1 ((core v hv).trans low)).elim

/-- An all-orders sufficient condition: at any vertex, the incident edges' total
excess above two triangles is at most one. -/
theorem bound_of_sparse_triangle_links {n : ℕ} (G : SimpleGraph (Fin n))
    (few : ∀ v, let N := univ.filter (G.Adj v)
      ∑ x ∈ N, ((N.filter (G.Adj x)).card - 2) ≤ 1) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  apply bound_of_peelable_triangle_links G
  intro U ne
  obtain ⟨v, hv⟩ := ne
  refine ⟨v, hv, ?_⟩
  let N := U.filter (G.Adj v)
  let W := univ.filter (G.Adj v)
  have incl : N ⊆ W := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  have cmp : ∑ x ∈ N, ((N.filter (G.Adj x)).card - 2) ≤
      ∑ x ∈ W, ((W.filter (G.Adj x)).card - 2) := calc
    _ ≤ ∑ x ∈ N, ((W.filter (G.Adj x)).card - 2) := sum_le_sum fun x _ =>
      Nat.sub_le_sub_right (card_le_card (filter_subset_filter _ incl)) _
    _ ≤ _ := sum_le_sum_of_subset incl
  have low := few v
  change ∑ x ∈ W, ((W.filter (G.Adj x)).card - 2) ≤ 1 at low
  exact cmp.trans low

/-- In particular, the original inequality holds at every Ramsey threshold
whenever each edge belongs to at most two triangles. -/
theorem bound_of_two_triangles_per_edge {n : ℕ} (G : SimpleGraph (Fin n))
    (few : ∀ v x, G.Adj v x → (univ.filter (fun y => G.Adj v y ∧ G.Adj x y)).card ≤ 2) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  apply bound_of_sparse_triangle_links G
  intro v N
  have allZero (x) (hx : x ∈ N) : (N.filter (G.Adj x)).card - 2 = 0 := by
    have eq : N.filter (G.Adj x) = univ.filter (fun y => G.Adj v y ∧ G.Adj x y) := by
      ext y
      simp [N]
    rw [eq]
    exact Nat.sub_eq_zero_of_le (few v x (mem_filter.mp hx).2)
  rw [sum_eq_zero allZero]
  decide

/-- The leaf characterization of a finite forest is used for the edges in at
least three triangles. An internal link at one of its leaves has at most one
incidence beyond degree two. -/
theorem bound_of_forest_three_triangle_edges {n : ℕ} (G : SimpleGraph (Fin n))
    (few : ∀ v x, G.Adj v x →
      ((univ.filter (G.Adj v)).filter (G.Adj x)).card ≤ 3)
    (forest : ∀ U : Finset (Fin n), U.Nonempty → ∃ v ∈ U,
      ((U.filter (G.Adj v)).filter (fun x =>
        3 ≤ ((univ.filter (G.Adj v)).filter (G.Adj x)).card)).card ≤ 1) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  apply bound_of_peelable_triangle_links G
  intro U ne
  obtain ⟨v, hv, leaf⟩ := forest U ne
  refine ⟨v, hv, ?_⟩
  let N := U.filter (G.Adj v)
  let W := univ.filter (G.Adj v)
  have incl : N ⊆ W := fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  have costs (x) (hx : x ∈ N) : (N.filter (G.Adj x)).card - 2 ≤
      (if 3 ≤ (W.filter (G.Adj x)).card then 1 else 0) := by
    have cmp := card_le_card (filter_subset_filter (G.Adj x) incl)
    have cap : (W.filter (G.Adj x)).card ≤ 3 := few v x (mem_filter.mp hx).2
    split <;> omega
  calc
    ∑ x ∈ N, ((N.filter (G.Adj x)).card - 2) ≤
        ∑ x ∈ N, (if 3 ≤ (W.filter (G.Adj x)).card then 1 else 0) := sum_le_sum costs
    _ = (N.filter (fun x => 3 ≤ (W.filter (G.Adj x)).card)).card := by simp
    _ ≤ 1 := leaf


theorem main : H1 → H2 → H3 → H4 → (∀ (n : ℕ) (G : SimpleGraph (Fin n)), cliqueTransversalNumber G ≤ n - Erdos151.H n) := by
  intro h1 h2 h3 h4 m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro original
    obtain ⟨G, _, _, keeps, twoSteps⟩ := saturate_triangles original
    apply (transversal_mono_cliques original G keeps).trans
    rcases m with _ | n
    · have : cliqueTransversalNumber G ≤ 0 := by
        apply csInf_le'
        refine ⟨∅, ?_, rfl⟩
        intro s hs
        obtain ⟨a, -, -, -⟩ := one_lt_card_iff.mp hs.2
        exact a.elim0
      omega
    · by_cases hblock : ∃ A B : Finset (Fin (n + 1)), B.Nonempty ∧ A ⊆ B ∧
          (∀ t, G.IsBigMaximalClique t → (∃ x ∈ t, x ∈ A) → ∃ y ∈ t, y ∈ B \ A) ∧
          Erdos151.H (n + 1) ≤ A.card + Erdos151.H (n + 1 - B.card)
      · obtain ⟨A, B, hB, hAB, hg, hgain⟩ := hblock
        have hb : B.card ≤ n + 1 := by simpa using card_le_univ B
        have ha := card_le_card hAB
        have hbpos := card_pos.mpr hB
        let W := Bᶜ
        have hW : Fintype.card (↥W) = n + 1 - B.card := by simp [W]
        let f := Fintype.equivFinOfCardEq hW
        let e := f.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ W))
        have hcover (x : Fin (n + 1)) (hx : x ∉ B) : ∃ i, e i = x := by
          let z : ↥W := ⟨x, mem_compl.mpr hx⟩
          exact ⟨f z, by simp [e, z]⟩
        have hsmall := ih (n + 1 - B.card) (by omega) (G.comap e)
        have hdelete := delete_block G A B hAB hg e hcover
        have hH := H_le (n + 1 - B.card)
        omega
      have hstrict : ∀ A B : Finset (Fin (n + 1)), B.Nonempty → A ⊆ B →
          (∀ t, G.IsBigMaximalClique t → (∃ x ∈ t, x ∈ A) → ∃ y ∈ t, y ∈ B \ A) →
          A.card + Erdos151.H (n + 1 - B.card) < Erdos151.H (n + 1) := by
        intro A B hb hab hg
        exact lt_of_not_ge (fun h => hblock ⟨A, B, hb, hab, hg, h⟩)
      have hjump : Erdos151.H n < Erdos151.H (n + 1) := by
        have h0 := hstrict ∅ {0} (singleton_nonempty 0) (empty_subset _)
          (fun _ _ ⟨_, _, hx⟩ => (notMem_empty _ hx).elim)
        simpa using h0
      by_cases hlarge : ∃ v, Erdos151.H (n + 1) ≤ (univ.filter (G.Adj v)).card
      · obtain ⟨v, hv⟩ := hlarge
        exact neighborhood_bound G v hv
      have hdeg (v : Fin (n + 1)) : (univ.filter (G.Adj v)).card < Erdos151.H (n + 1) :=
        lt_of_not_ge (fun h => hlarge ⟨v, h⟩)
      by_cases hgood : ∃ F : SimpleGraph (Fin (n + 1)), F.CliqueFree 3 ∧
          ∀ q, G.IsBigMaximalClique q → ∃ x ∈ q, ∃ y ∈ q, F.Adj x y
      · obtain ⟨F,ht,hit⟩ := hgood
        exact bound_of_hitting G F ht hit
      by_cases hten : Erdos151.H (n + 1) = 10
      · exact threshold_ten h1 h3 h4 G hten
      by_cases eleven : Erdos151.H (n + 1) = 11
      · exact threshold_eleven h1 h3 h4 G eleven
      by_contra fail
      apply fail
      apply h2 n G twoSteps ?_ hten eleven hjump hdeg hstrict ?_
      · intro u v C cover
        by_contra! large
        exact fail ((union_of_two_neighbors G u v C cover).trans (Nat.sub_le_sub_left large _))
      · obtain ⟨U, ne, core⟩ := bad_core h1 G hgood
        refine ⟨U, ne, ?_⟩
        intro v hv N
        obtain ⟨eight, R, sub, tf, blocked⟩ := core v hv
        exact ⟨eight, link_excess_of_obstruction G R N sub blocked, R, sub, tf, blocked⟩

end OMA.R_Erdos151_erdos_151_R3

section UpstreamSeven

/-
# The seven-vertex link extension in Erdős problem 151

The finite criterion and the earlier exhaustive C++ verification are due to
ellisjr in the parent reduction (PR 17956). Here the Lean kernel checks a
finite certificate, including all graph relabellings and exceptional cases.
-/

/- ## Finite classification of seven-vertex graph masks -/

namespace SevenMasks

/-- The edge (i,j), i<j, occupies bit j*(j-1)/2 + i. -/
def inside (s : Nat) : Nat :=
  (#[0, 0, 0, 1, 0, 2, 4, 7, 0, 8, 16, 25, 32, 42, 52, 63, 0, 64, 128, 193, 256, 322, 388, 455, 512, 584, 656, 729, 800, 874, 948, 1023, 0, 1024, 2048, 3073, 4096, 5122, 6148, 7175, 8192, 9224, 10256, 11289, 12320, 13354, 14388, 15423, 16384, 17472, 18560, 19649, 20736, 21826, 22916, 24007, 25088, 26184, 27280, 28377, 29472, 30570, 31668, 32767, 0, 32768, 65536, 98305, 131072, 163842, 196612, 229383, 262144, 294920, 327696, 360473, 393248, 426026, 458804, 491583, 524288, 557120, 589952, 622785, 655616, 688450, 721284, 754119, 786944, 819784, 852624, 885465, 918304, 951146, 983988, 1016831, 1048576, 1082368, 1116160, 1149953, 1183744, 1217538, 1251332, 1285127, 1318912, 1352712, 1386512, 1420313, 1454112, 1487914, 1521716, 1555519, 1589248, 1623104, 1656960, 1690817, 1724672, 1758530, 1792388, 1826247, 1860096, 1893960, 1927824, 1961689, 1995552, 2029418, 2063284, 2097151] : Array Nat)[s]?.getD 0

def MaxClique (g q : Nat) : Prop :=
  q ≠ 0 ∧ inside q &&& g = inside q ∧
    ∀ v : Fin 7, q.testBit v.val = false →
      inside (q ||| 2^v.val) &&& g ≠ inside (q ||| 2^v.val)

def Indep (r s : Nat) : Prop := inside s &&& r = 0

def Stable (g s : Nat) : Prop :=
  Indep g s ∧ ∀ q < 128, MaxClique g q → s &&& q ≠ 0



/-- Pull back the candidate graph along each of these vertex permutations. -/
def permutations : List (List Nat) := [[1, 0, 2, 3, 4, 5, 6],
  [2, 1, 0, 3, 4, 5, 6],
  [0, 2, 1, 3, 4, 5, 6],
  [3, 1, 2, 0, 4, 5, 6],
  [0, 3, 2, 1, 4, 5, 6],
  [0, 1, 3, 2, 4, 5, 6],
  [4, 1, 2, 3, 0, 5, 6],
  [0, 4, 2, 3, 1, 5, 6],
  [0, 1, 4, 3, 2, 5, 6],
  [0, 1, 2, 4, 3, 5, 6],
  [5, 1, 2, 3, 4, 0, 6],
  [0, 5, 2, 3, 4, 1, 6],
  [0, 1, 5, 3, 4, 2, 6],
  [0, 1, 2, 5, 4, 3, 6],
  [0, 1, 2, 3, 5, 4, 6],
  [6, 1, 2, 3, 4, 5, 0],
  [0, 6, 2, 3, 4, 5, 1],
  [0, 1, 6, 3, 4, 5, 2],
  [0, 1, 2, 6, 4, 5, 3],
  [0, 1, 2, 3, 6, 5, 4],
  [0, 1, 2, 3, 4, 6, 5],
  [0, 3, 4, 1, 2, 6, 5],
  [0, 1, 3, 2, 5, 4, 6],
  [0, 2, 1, 3, 4, 6, 5],
  [0, 2, 1, 3, 5, 4, 6],
  [0, 2, 1, 4, 3, 5, 6],
  [2, 0, 4, 1, 6, 3, 5],
  [3, 1, 6, 0, 4, 5, 2],
  [1, 0, 2, 4, 3, 5, 6],
  [2, 3, 0, 1, 4, 6, 5],
  [6, 3, 5, 4, 2, 0, 1],
  [0, 2, 1, 4, 3, 6, 5],
  [0, 1, 3, 2, 4, 6, 5],
  [0, 1, 4, 5, 2, 3, 6],
  [0, 2, 1, 3, 6, 4, 5],
  [1, 0, 2, 3, 5, 4, 6]]
def permutationsE : List (List Nat) := [[0, 2, 1, 4, 3, 5, 7, 6, 8, 9, 11, 10, 12, 13, 14, 16, 15, 17, 18, 19, 20],
  [2, 1, 0, 5, 4, 3, 8, 7, 6, 9, 12, 11, 10, 13, 14, 17, 16, 15, 18, 19, 20],
  [1, 0, 2, 3, 5, 4, 6, 8, 7, 9, 10, 12, 11, 13, 14, 15, 17, 16, 18, 19, 20],
  [4, 5, 2, 3, 0, 1, 9, 7, 8, 6, 13, 11, 12, 10, 14, 18, 16, 17, 15, 19, 20],
  [3, 1, 5, 0, 4, 2, 6, 9, 8, 7, 10, 13, 12, 11, 14, 15, 18, 17, 16, 19, 20],
  [0, 3, 4, 1, 2, 5, 6, 7, 9, 8, 10, 11, 13, 12, 14, 15, 16, 18, 17, 19, 20],
  [7, 8, 2, 9, 4, 5, 6, 0, 1, 3, 14, 11, 12, 13, 10, 19, 16, 17, 18, 15, 20],
  [6, 1, 8, 3, 9, 5, 0, 7, 2, 4, 10, 14, 12, 13, 11, 15, 19, 17, 18, 16, 20],
  [0, 6, 7, 3, 4, 9, 1, 2, 8, 5, 10, 11, 14, 13, 12, 15, 16, 19, 18, 17, 20],
  [0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11, 12, 14, 13, 15, 16, 17, 19, 18, 20],
  [11, 12, 2, 13, 4, 5, 14, 7, 8, 9, 10, 0, 1, 3, 6, 20, 16, 17, 18, 19, 15],
  [10, 1, 12, 3, 13, 5, 6, 14, 8, 9, 0, 11, 2, 4, 7, 15, 20, 17, 18, 19, 16],
  [0, 10, 11, 3, 4, 13, 6, 7, 14, 9, 1, 2, 12, 5, 8, 15, 16, 20, 18, 19, 17],
  [0, 1, 2, 10, 11, 12, 6, 7, 8, 14, 3, 4, 5, 13, 9, 15, 16, 17, 20, 19, 18],
  [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 6, 7, 8, 9, 14, 15, 16, 17, 18, 20, 19],
  [16, 17, 2, 18, 4, 5, 19, 7, 8, 9, 20, 11, 12, 13, 14, 15, 0, 1, 3, 6, 10],
  [15, 1, 17, 3, 18, 5, 6, 19, 8, 9, 10, 20, 12, 13, 14, 0, 16, 2, 4, 7, 11],
  [0, 15, 16, 3, 4, 18, 6, 7, 19, 9, 10, 11, 20, 13, 14, 1, 2, 17, 5, 8, 12],
  [0, 1, 2, 15, 16, 17, 6, 7, 8, 19, 10, 11, 12, 20, 14, 3, 4, 5, 18, 9, 13],
  [0, 1, 2, 3, 4, 5, 15, 16, 17, 18, 10, 11, 12, 13, 20, 6, 7, 8, 9, 19, 14],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 18, 19, 10, 11, 12, 13, 14, 20],
  [3, 6, 9, 0, 4, 7, 1, 5, 8, 2, 15, 18, 19, 16, 17, 10, 13, 14, 11, 12, 20],
  [0, 3, 4, 1, 2, 5, 10, 11, 13, 12, 6, 7, 9, 8, 14, 15, 16, 18, 17, 20, 19],
  [1, 0, 2, 3, 5, 4, 6, 8, 7, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20],
  [1, 0, 2, 3, 5, 4, 10, 12, 11, 13, 6, 8, 7, 9, 14, 15, 17, 16, 18, 20, 19],
  [1, 0, 2, 6, 8, 7, 3, 5, 4, 9, 10, 12, 11, 14, 13, 15, 17, 16, 19, 18, 20],
  [4, 0, 3, 11, 13, 10, 2, 5, 1, 12, 16, 18, 15, 20, 17, 7, 9, 6, 14, 8, 19],
  [4, 18, 16, 3, 0, 15, 9, 7, 19, 6, 13, 11, 20, 10, 14, 5, 2, 17, 1, 8, 12],
  [0, 2, 1, 7, 6, 8, 4, 3, 5, 9, 11, 10, 12, 14, 13, 16, 15, 17, 19, 18, 20],
  [5, 1, 3, 2, 4, 0, 8, 9, 6, 7, 17, 18, 15, 16, 19, 12, 13, 10, 11, 14, 20],
  [20, 14, 19, 11, 16, 7, 13, 18, 9, 4, 12, 17, 8, 2, 5, 10, 15, 6, 0, 3, 1],
  [1, 0, 2, 6, 8, 7, 3, 5, 4, 9, 15, 17, 16, 19, 18, 10, 12, 11, 14, 13, 20],
  [0, 3, 4, 1, 2, 5, 6, 7, 9, 8, 15, 16, 18, 17, 19, 10, 11, 13, 12, 14, 20],
  [0, 6, 7, 10, 11, 14, 1, 2, 8, 12, 3, 4, 9, 13, 5, 15, 16, 19, 20, 17, 18],
  [1, 0, 2, 3, 5, 4, 10, 12, 11, 13, 15, 17, 16, 18, 20, 6, 8, 7, 9, 14, 19],
  [0, 2, 1, 4, 3, 5, 11, 10, 12, 13, 7, 6, 8, 9, 14, 16, 15, 17, 18, 20, 19]]
def exceptions : List Nat := [236, 1260, 3308, 3948, 7916, 34028, 35052, 35185, 36076, 36274, 36716, 36724, 39584, 39585, 39587, 39657, 40684, 101612, 101740, 102252, 104012, 104020, 104022, 104052, 104096, 104100, 104108, 104156, 104172, 104177, 104180, 106208, 106209, 106220, 106353, 106354, 112468, 112492, 112500, 128876, 128884, 237292, 241524, 255574, 255655, 255662, 257772, 257905, 515820]

-- Each integer represents a column of a truth table; each row represents a graph.
def top (width : Nat) := 2^(2^width)-1
def col (width hi j : Nat) :=
  if j < width then (top width / (2^(2^j)+1)) <<< 2^j
  else if hi.testBit (j-width) then top width else 0
def allOf (U : Nat) (xs : List Nat) (f : Nat → Nat) :=
  xs.foldl (fun acc x => acc &&& f x) U
def anyOf (xs : List Nat) (f : Nat → Nat) :=
  xs.foldl (fun acc x => acc ||| f x) 0
def present (m : Nat) := (List.range 21).filter m.testBit

def cliqueWord (w p s : Nat) := allOf (top w) (present (inside s)) (col w p)
def indepWord (w p s : Nat) := top w ^^^ anyOf (present (inside s)) (col w p)
def maxWord (w p s : Nat) :=
  cliqueWord w p s &&&
    (top w ^^^ anyOf ((List.range 7).filter fun v => !s.testBit v)
      (fun v => cliqueWord w p (s ||| 2^v)))
def stableWord (w p s : Nat) :=
  indepWord w p s &&&
    (top w ^^^ anyOf ((List.range 127).map Nat.succ |>.filter fun q => s &&& q == 0)
      (maxWord w p))
def dropWord (w p : Nat) (perm : List Nat) :=
  (List.range 21).foldl (fun acc j =>
    let x := col w p j
    let y := col w p (perm[j]?.getD 21)
    (x &&& (top w ^^^ y)) ||| ((top w ^^^ (x ^^^ y)) &&& acc)) 0

def knownWord (w p : Nat) :=
  anyOf (exceptions.filter fun g => g >>> w == p) (fun g => 2^(g % (2^w)))
def coveredWord (w p : Nat) :=
  (permutationsE.foldl (fun acc e => acc ||| dropWord w p e) 0) |||
    anyOf (List.range 128) (stableWord w p) ||| knownWord w p


private def rawCol : Nat → Nat → Nat
  | 0, _ => 0
  | w+1, j => if w=j then top w <<< 2^w else
      rawCol w j * (1 + 2^(2^w))

private theorem rawCol_bound (w j : Nat) : rawCol w j < 2^(2^w) := by
  induction w with
  | zero => simp [rawCol]
  | succ w ih =>
    have hp : 0 < 2^(2^w) := by positivity
    rw [rawCol, pow_succ 2 w, show 2^w * 2 = 2^w + 2^w by omega, pow_add]
    split
    · rw [Nat.shiftLeft_eq, top]; exact Nat.mul_lt_mul_of_pos_right (by omega) hp
    · have h : rawCol w j ≤ 2^(2^w)-1 := by omega
      calc rawCol w j * (1+2^(2^w)) ≤ (2^(2^w)-1) * (1+2^(2^w)) := Nat.mul_le_mul_right _ h
           _ < _ := by nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ 2^(2^w))]

private theorem raw_fold (w j i : Nat) :
    (rawCol w j * (1+2^(2^w))).testBit i =
      if i < 2^w then (rawCol w j).testBit i else (rawCol w j).testBit (i-2^w) := by
  rw [show rawCol w j * (1+2^(2^w)) = 2^(2^w)*rawCol w j + rawCol w j by ring,
    Nat.testBit_two_pow_mul_add _ (rawCol_bound w j)]

private theorem rawCol_at (w j i : Nat) (hj : j < w) (hi : i < 2^w) :
    (rawCol w j).testBit i = i.testBit j := by
  induction w generalizing i with
  | zero => omega
  | succ w ih =>
    rw [rawCol]
    by_cases h : i < 2^w
    · by_cases k : w=j
      · subst j
        simp [Nat.testBit_shiftLeft, Nat.not_le.mpr h, Nat.testBit_lt_two_pow h]
      · have hjw : j < w := by omega
        simp [k, raw_fold, h, ih i hjw h]
    · have le : 2^w ≤ i := by omega
      have small : i-2^w < 2^w := by rw [pow_succ] at hi; omega
      have hform : i = 2^w + (i-2^w) := by omega
      by_cases k : w=j
      · subst j
        simp only [if_true, Nat.testBit_shiftLeft, decide_eq_true le, Bool.true_and,
          top, Nat.testBit_two_pow_sub_one, decide_eq_true small]
        conv_rhs => rw [hform, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow small]
        rfl
      · have hjw : j < w := by omega
        simp only [if_neg k, raw_fold, if_neg h]
        rw [ih _ hjw small]
        conv_rhs => rw [hform, Nat.testBit_two_pow_add_gt hjw]

private theorem columns_match : ∀ j : Fin 21, col 21 0 j = rawCol 21 j := by decide +kernel

private theorem col_at {i j : Nat} (hi : i < 2^21) (hj : j < 21) :
    (col 21 0 j).testBit i = i.testBit j := by
  rw [columns_match ⟨j,hj⟩, rawCol_at _ _ _ hj hi]

private theorem all_at_aux (xs : List Nat) (f : Nat → Nat) (u i : Nat) :
    (xs.foldl (fun acc x => acc &&& f x) u).testBit i = true ↔
      u.testBit i = true ∧ ∀ x ∈ xs, (f x).testBit i = true := by
  induction xs generalizing u with
  | nil => simp
  | cons x xs ih => simp [ih, and_assoc]

private theorem any_at_aux {α : Type} (xs : List α) (f : α → Nat) (u i : Nat) :
    (xs.foldl (fun acc x => acc ||| f x) u).testBit i = true ↔
      u.testBit i = true ∨ ∃ x ∈ xs, (f x).testBit i = true := by
  induction xs generalizing u with
  | nil => simp
  | cons x xs ih => simp [ih, or_assoc]

private theorem top_at {w i : Nat} (hi : i < 2^w) : (top w).testBit i = true :=
  (Nat.testBit_two_pow_sub_one (2^w) i).trans (decide_eq_true hi)

private theorem all_at (xs : List Nat) (f : Nat → Nat) {i : Nat} (hi : i<2^21) :
    (allOf (top 21) xs f).testBit i = true ↔ ∀ x ∈ xs, (f x).testBit i = true := by
  simp only [allOf, all_at_aux, top_at hi, true_and]

private theorem any_at (xs : List Nat) (f : Nat → Nat) (i : Nat) :
    (anyOf xs f).testBit i = true ↔ ∃ x ∈ xs, (f x).testBit i = true := by
  simp only [anyOf, any_at_aux, Nat.zero_testBit, Bool.false_eq_true, false_or]
private theorem inside_small_fin : ∀ q : Fin 128, inside q < 2^21 := by decide +kernel

private theorem inside_small (q : Nat) : inside q < 2^21 := by
  by_cases h : q < 128
  · exact inside_small_fin ⟨q,h⟩
  · unfold inside
    rw [getElem?_neg]
    · decide
    · exact h

private theorem incl_bits {m g : Nat} (hm : m < 2^21) :
    (∀ j ∈ present m, g.testBit j = true) ↔ m &&& g = m := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hmj : m.testBit j = true
    · have hj : j < 21 := by
        by_contra! fail
        have : m < 2^j := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) fail)
        simp [Nat.testBit_lt_two_pow this] at hmj
      have := h j (by simp [present,hj,hmj])
      simp [hmj,this]
    · simp [hmj]
  · intro eqn j hj
    have hjm : m.testBit j = true := by simpa [present] using (List.mem_filter.mp hj).2
    have := congrArg (fun a : Nat => a.testBit j) eqn
    simpa [hjm] using this

private theorem disj_bits {m g : Nat} (hm : m < 2^21) :
    (¬ ∃ j ∈ present m, g.testBit j = true) ↔ m &&& g = 0 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hmj : m.testBit j = true
    · have hj : j < 21 := by
        by_contra! fail
        have : m < 2^j := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) fail)
        simp [Nat.testBit_lt_two_pow this] at hmj
      have ng : ¬g.testBit j = true := fun hg => h ⟨j,by simp [present,hj,hmj],hg⟩
      simp [hmj,ng]
    · simp [hmj]
  · intro eqn ⟨j,hj,hg⟩
    have hjm : m.testBit j = true := (List.mem_filter.mp hj).2
    have := congrArg (fun a : Nat => a.testBit j) eqn
    simp [hjm,hg] at this

private theorem clique_at {g : Nat} (hg : g<2^21) (q : Nat) :
    (cliqueWord 21 0 q).testBit g = true ↔ inside q &&& g = inside q := by
  rw [cliqueWord, all_at _ _ hg, ← incl_bits (inside_small q)]
  apply forall_congr'; intro j
  apply forall_congr'; intro hj
  rw [col_at hg (List.mem_range.mp (List.mem_filter.mp hj).1)]

private theorem indep_at {g : Nat} (hg : g<2^21) (s : Nat) :
    (indepWord 21 0 s).testBit g = true ↔ Indep g s := by
  rw [indepWord, Nat.testBit_xor]
  simp only [top_at hg, Bool.true_xor,
    Bool.not_eq_true']
  rw [← Bool.not_eq_true, any_at, Indep, ← disj_bits (inside_small s)]
  apply not_congr; apply exists_congr; intro j
  constructor <;> rintro ⟨hj,H⟩ <;> refine ⟨hj,?_⟩
  · rwa [col_at hg (List.mem_range.mp (List.mem_filter.mp hj).1)] at H
  · rwa [col_at hg (List.mem_range.mp (List.mem_filter.mp hj).1)]

private theorem max_at {g : Nat} (hg : g<2^21) (q : Nat) (hpos : q≠0) :
    (maxWord 21 0 q).testBit g = true ↔ MaxClique g q := by
  simp only [maxWord, Nat.testBit_and, Bool.and_eq_true, clique_at hg, Nat.testBit_xor,
    top_at hg, Bool.true_xor,
    Bool.not_eq_true', ← Bool.not_eq_true, any_at, MaxClique]
  constructor
  · rintro ⟨hc,hn⟩
    refine ⟨hpos,hc,?_⟩
    intro v hv hcl
    exact hn ⟨v.val, by simp [hv], hcl⟩
  · rintro ⟨_,hc,hn⟩
    refine ⟨hc,?_⟩
    rintro ⟨v,hv,hcl⟩
    simp only [List.mem_filter,List.mem_range,Bool.not_eq_true'] at hv
    exact hn ⟨v,hv.1⟩ (by simpa using hv.2) hcl

private theorem stable_at {g : Nat} (hg : g<2^21) (s : Nat) :
    (stableWord 21 0 s).testBit g = true ↔ Stable g s := by
  simp only [stableWord, Nat.testBit_and, Bool.and_eq_true, indep_at hg, Nat.testBit_xor,
    top_at hg, Bool.true_xor,
    Bool.not_eq_true', ← Bool.not_eq_true, any_at, Stable]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro h q hq hmax hdisj
    have h0 := hmax.1
    have hmem : q ∈ (List.range 127).map Nat.succ := by
      exact List.mem_map.mpr ⟨q-1,List.mem_range.mpr (by omega), by omega⟩
    exact h ⟨q, List.mem_filter.mpr ⟨hmem,by simp [hdisj]⟩, (max_at hg q h0).2 hmax⟩
  · rintro h ⟨q,hq,hmax⟩
    rcases List.mem_filter.mp hq with ⟨hmem,hd⟩
    rcases List.mem_map.mp hmem with ⟨k,hk,rfl⟩
    exact h _ (by have := List.mem_range.mp hk; omega) ((max_at hg _ (by omega)).1 hmax)
      (beq_iff_eq.mp hd)
private theorem mod_next_bit (x j : Nat) :
    x % 2^(j+1) = x % 2^j + (if x.testBit j then 2^j else 0) := by
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
  have h := Nat.mod_lt (x / 2^j) (by decide : 0 < 2)
  by_cases b : x / 2^j % 2 = 1
  · simp [b]
  · simp [show x / 2^j % 2 = 0 by omega]

private theorem next_lt_bit (g h j : Nat) :
    ((g.testBit j && !h.testBit j) ||
     (!(g.testBit j ^^ h.testBit j) && decide (h % 2^j < g % 2^j))) =
        decide (h % 2^(j+1) < g % 2^(j+1)) := by
  rw [mod_next_bit, mod_next_bit]
  have hg := Nat.mod_lt g (by positivity : 0 < 2^j)
  have hh := Nat.mod_lt h (by positivity : 0 < 2^j)
  cases g.testBit j <;> cases h.testBit j <;> simp <;> omega

private theorem perm_index_bound :
    ∀ e ∈ permutationsE, ∀ k : Fin 21, e[k.val]?.getD 21 < 21 := by
  intro e he
  have h : permutationsE.all (fun el =>
      (List.range 21).all (fun k => decide (el[k]?.getD 21 < 21))) = true := by decide +kernel
  intro k
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h e he) k.val
    (List.mem_range.mpr k.isLt))

theorem no_drop (g h : Nat) (hg : g<2^21) (hh : h<2^21) (hle : g≤h)
    (e : List Nat) (he : e ∈ permutationsE)
    (bits : ∀ k : Fin 21, h.testBit k.val = g.testBit (e[k.val]?.getD 21)) :
    (dropWord 21 0 e).testBit g = false := by
  let step := fun (acc j : Nat) =>
    let x := col 21 0 j
    let y := col 21 0 (e[j]?.getD 21)
    (x &&& (top 21 ^^^ y)) ||| ((top 21 ^^^ (x ^^^ y)) &&& acc)
  have comp (j : Nat) (hj : j ≤ 21) :
      ((List.range j).foldl step 0).testBit g = decide (h % 2^j < g % 2^j) := by
    induction j with
    | zero => simp [Nat.mod_one]
    | succ j ih =>
      have hj' : j < 21 := by omega
      rw [List.range_succ, List.foldl_append]
      have bc : g.testBit (e[j]?.getD 21) = h.testBit j := (bits ⟨j,hj'⟩).symm
      have hb : e[j]?.getD 21 < 21 := perm_index_bound e he ⟨j,hj'⟩
      simp only [List.foldl_cons, List.foldl_nil, step, Nat.testBit_or, Nat.testBit_and,
        Nat.testBit_xor, col_at hg hj', col_at hg hb, bc, ih (by omega)]
      have ht : (top 21).testBit g = true := by
        simpa only [top, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] using hg
      simpa only [ht, Bool.true_xor, Fin.val_mk] using next_lt_bit g h j
  change ((List.range 21).foldl step 0).testBit g = false
  simpa only [Nat.mod_eq_of_lt hg, Nat.mod_eq_of_lt hh, Nat.not_lt.mpr hle, decide_false]
    using comp 21 (by decide)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem sieve_all : coveredWord 21 0 = top 21 := by decide +kernel

theorem classified (g : Nat) (hg : g < 2^21)
    (hc : ∀ e ∈ permutationsE, ∃ h, g ≤ h ∧ h < 2^21 ∧
      ∀ k : Fin 21, h.testBit k.val = g.testBit (e[k.val]?.getD 21)) :
    (∃ s < 128, Stable g s) ∨ g ∈ exceptions := by
  have H : (coveredWord 21 0).testBit g = true := by
    rw [sieve_all]
    exact top_at hg
  simp only [coveredWord, Nat.testBit_or, Bool.or_eq_true] at H
  rcases H with (hD | hA) | hK
  · have dropped := (any_at_aux permutationsE (dropWord 21 0) 0 g).mp hD
    obtain ⟨e, he, hd⟩ := dropped.resolve_left (by simp)
    obtain ⟨h, hle, hh, bits⟩ := hc e he
    rw [no_drop g h hg hh hle e he bits] at hd
    contradiction
  · obtain ⟨s, hs, ha⟩ := (any_at (List.range 128) (stableWord 21 0) g).mp hA
    exact Or.inl ⟨s, List.mem_range.mp hs, (stable_at hg s).1 ha⟩
  · right
    change (anyOf (exceptions.filter fun x => x >>> 21 == 0)
      (fun x => 2 ^ (x % 2^21))).testBit g = true at hK
    obtain ⟨x, hx, xe⟩ := (any_at _ _ g).mp hK
    have hxmem := (List.mem_filter.mp hx).1
    have hquot := beq_iff_eq.mp (List.mem_filter.mp hx).2
    rw [Nat.shiftRight_eq_div_pow] at hquot
    have hlt : x < 2^21 := (Nat.div_eq_zero_iff.mp hquot).resolve_left (by decide)
    have xeq : x % 2^21 = g := of_decide_eq_true ((Nat.testBit_two_pow).symm.trans xe)
    have xg : x = g := (Nat.mod_eq_of_lt hlt).symm.trans xeq
    exact xg ▸ hxmem

end SevenMasks

/- ## Decision trees for the exceptional graphs -/

namespace SevenMasks

/-- Vertex masks of triples of distinct vertices. -/
def triples : List Nat := [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,67,69,70,73,74,76,81,82,84,88,97,98,100,104,112]

def Extends (g r : Nat) : Prop :=
  ∃ s < 128, Indep r s ∧
    ∀ q < 128, MaxClique g q → s &&& q ≠ 0 ∨ inside q &&& r ≠ 0

private inductive RedTree where
  | pick (s : Nat)
  | triangle (q : Nat)
  | split (i : Nat) (blue red : RedTree)

private def testMax (g q : Nat) : Bool :=
  q != 0 && (inside q &&& g == inside q) &&
    (List.range 7).all (fun i => q.testBit i || (inside (q ||| 2^i) &&& g != inside (q ||| 2^i)))

private theorem testMax_of {g q : Nat} (h : MaxClique g q) : testMax g q = true := by
  simp only [testMax, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true]
  refine ⟨⟨h.1, h.2.1⟩, fun i hi => ?_⟩
  cases hb : q.testBit i with
  | false => exact Or.inr (h.2.2 ⟨i,hi⟩ hb)
  | true => exact Or.inl rfl

/-- The two masks store the edges that have already been found red and blue.
At a leaf the same vertex set works for every completion of those colors. -/
private def testTree (g : Nat) (qs : List Nat) : RedTree → Nat → Nat → Bool
  | .pick s, lo, blue =>
    decide (s < 128) && (inside s &&& g &&& blue == inside s &&& g) &&
      qs.all (fun q => (s &&& q != 0) || (inside q &&& lo != 0))
  | .triangle q, lo, _ => triples.contains q && (inside q &&& lo == inside q)
  | .split i off on, lo, blue =>
    testTree g qs off lo (blue ||| 2^i) && testTree g qs on (lo ||| 2^i) blue

private def verifies (g : Nat) (t : RedTree) : Bool :=
  testTree g ((List.range 128).filter (testMax g)) t 0 0

private theorem trim_blue {x g r blue : Nat} (h : x &&& g &&& blue = x &&& g)
    (hg : r &&& g = r) (hb : blue &&& r = 0) : x &&& r = 0 := by
  calc
    x &&& r = (x &&& g) &&& r := by rw [Nat.and_assoc, Nat.and_comm g r, hg]
    _ = (x &&& g &&& blue) &&& r := by rw [h]
    _ = 0 := by rw [Nat.and_assoc (x &&& g), hb, Nat.and_zero]

private theorem trim_red {x lo r : Nat} (hr : lo &&& r = lo) :
    x &&& lo &&& r = x &&& lo := by rw [Nat.and_assoc, hr]

private theorem tree_sound {g r : Nat} (hg : r &&& g = r)
    (ht : ∀ q ∈ triples, inside q &&& r ≠ inside q)
    {qs : List Nat} (hq : ∀ q < 128, MaxClique g q → q ∈ qs)
    (t : RedTree) (lo blue : Nat) (hl : lo &&& r = lo) (hb : blue &&& r = 0)
    (h : testTree g qs t lo blue = true) : Extends g r := by
  induction t generalizing lo blue with
  | pick s =>
    simp only [testTree, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne] at h
    refine ⟨s,h.1.1,trim_blue h.1.2 hg hb,?_⟩
    intro q hq' hm
    rcases h.2 q (hq q hq' hm) with hit | red
    · exact Or.inl hit
    · right
      intro hz
      apply red
      rw [← trim_red (x := inside q) hl, Nat.and_right_comm (inside q), hz, Nat.zero_and]
  | triangle q =>
    simp only [testTree, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at h
    apply (ht q h.1 ?_).elim
    simpa only [h.2] using (trim_red (x := inside q) hl)
  | split i off on ih₀ ih₁ =>
    simp only [testTree, Bool.and_eq_true] at h
    obtain ⟨h₀,h₁⟩ := h
    cases hi : r.testBit i with
    | false =>
      apply ih₀ lo (blue ||| 2^i) hl _ h₀
      simp [Nat.and_or_distrib_right, hb, Nat.two_pow_and, hi]
    | true =>
      apply ih₁ (lo ||| 2^i) blue _ hb h₁
      simp [Nat.and_or_distrib_right, hl, Nat.two_pow_and, hi]

private theorem verifies_sound {g r : Nat} (hg : r &&& g = r)
    (ht : ∀ q ∈ triples, inside q &&& r ≠ inside q) {t : RedTree}
    (hv : verifies g t = true) : Extends g r := by
  apply tree_sound hg ht (qs := (List.range 128).filter (testMax g)) _ t 0 0 (by simp) (by simp) hv
  exact fun q hq hm => List.mem_filter.mpr ⟨List.mem_range.mpr hq,testMax_of hm⟩

end SevenMasks

namespace SevenMasks

/-- The 49 seven-vertex graph representatives without a stable transversal. -/
def exceptionalMasks : List Nat := [236, 1260, 3308, 3948, 7916, 34028, 35052, 35185, 36076, 36274, 36716, 36724, 39584, 39585, 39587, 39657, 40684, 101612, 101740, 102252, 104012, 104020, 104022, 104052, 104096, 104100, 104108, 104156, 104172, 104177, 104180, 106208, 106209, 106220, 106353, 106354, 112468, 112492, 112500, 128876, 128884, 237292, 241524, 255574, 255655, 255662, 257772, 257905, 515820]

private def redCertificates : List (Nat × RedTree) := [
  (236, (.split 2 (.pick 103) (.pick 120))),
  (1260, (.split 2 (.pick 71) (.pick 120))),
  (3308, (.split 2 (.pick 71) (.pick 120))),
  (3948, (.split 2 (.pick 71) (.pick 104))),
  (7916, (.split 2 (.pick 71) (.split 3 (.pick 75) (.split 6 (.pick 85) (.split 11 (.pick 106) (.split 12 (.pick 116) (.triangle 38))))))),
  (34028, (.split 2 (.pick 7) (.pick 120))),
  (35052, (.split 2 (.pick 7) (.pick 120))),
  (35185, (.split 0 (.pick 7) (.pick 120))),
  (36076, (.split 2 (.pick 7) (.pick 120))),
  (36274, (.split 1 (.pick 7) (.pick 120))),
  (36716, (.split 2 (.pick 7) (.pick 104))),
  (36724, (.split 2 (.pick 7) (.pick 112))),
  (39584, (.split 5 (.pick 15) (.pick 49))),
  (39585, (.split 12 (.pick 53) (.pick 74))),
  (39587, (.split 9 (.pick 57) (.pick 70))),
  (39657, (.split 0 (.pick 7) (.pick 104))),
  (40684, (.split 2 (.pick 7) (.split 3 (.pick 11) (.split 6 (.pick 21) (.split 11 (.pick 106) (.split 12 (.pick 116) (.triangle 38))))))),
  (101612, (.split 2 (.pick 7) (.pick 120))),
  (101740, (.split 2 (.pick 7) (.pick 120))),
  (102252, (.split 2 (.pick 7) (.pick 104))),
  (104012, (.split 2 (.pick 7) (.pick 104))),
  (104020, (.split 15 (.pick 77) (.pick 50))),
  (104022, (.split 4 (.pick 11) (.pick 84))),
  (104052, (.split 16 (.pick 114) (.split 5 (.pick 13) (.pick 112)))),
  (104096, (.split 5 (.pick 15) (.pick 112))),
  (104100, (.split 10 (.pick 43) (.pick 84))),
  (104108, (.split 15 (.pick 85) (.pick 42))),
  (104156, (.split 2 (.pick 7) (.pick 104))),
  (104172, (.split 2 (.pick 7) (.split 16 (.pick 106) (.split 6 (.pick 21) (.split 12 (.pick 116) (.split 3 (.pick 11) (.split 9 (.pick 120) (.triangle 25)))))))),
  (104177, (.split 0 (.pick 7) (.pick 40))),
  (104180, (.split 2 (.pick 7) (.pick 112))),
  (106208, (.split 5 (.pick 15) (.pick 112))),
  (106209, (.split 5 (.pick 13) (.pick 112))),
  (106220, (.split 2 (.pick 7) (.split 3 (.pick 11) (.split 12 (.pick 116) (.split 9 (.pick 120) (.split 5 (.split 10 (.split 7 (.split 15 (.split 6 (.pick 85) (.triangle 25)) (.split 11 (.pick 42) (.triangle 38))) (.pick 104)) (.pick 84)) (.pick 3))))))),
  (106353, (.split 0 (.pick 7) (.split 5 (.pick 13) (.split 8 (.pick 22) (.split 10 (.pick 41) (.split 11 (.pick 50) (.triangle 35))))))),
  (106354, (.split 1 (.pick 7) (.pick 104))),
  (112468, (.split 15 (.pick 77) (.pick 50))),
  (112492, (.split 2 (.pick 7) (.pick 72))),
  (112500, (.split 2 (.pick 7) (.pick 112))),
  (128876, (.split 2 (.pick 7) (.pick 72))),
  (128884, (.split 2 (.pick 7) (.pick 80))),
  (237292, (.split 2 (.pick 7) (.split 3 (.pick 11) (.split 6 (.pick 21) (.split 9 (.pick 120) (.triangle 25)))))),
  (241524, (.split 2 (.pick 7) (.pick 9))),
  (255574, (.split 4 (.pick 11) (.pick 20))),
  (255655, (.split 0 (.pick 11) (.split 1 (.pick 21) (.split 9 (.pick 25) (.split 2 (.pick 38) (.triangle 7)))))),
  (255662, (.split 3 (.pick 11) (.pick 20))),
  (257772, (.split 2 (.pick 7) (.split 3 (.pick 11) (.split 6 (.pick 21) (.split 10 (.pick 37) (.split 16 (.pick 74) (.split 17 (.pick 84) (.triangle 70)))))))),
  (257905, (.split 5 (.pick 13) (.pick 96))),
  (515820, (.split 2 (.pick 7) (.pick 40)))]

private theorem all_verified :
    redCertificates.all (fun pair => verifies pair.1 pair.2) = true := by decide +kernel

/-- Local extension for the exceptional graph representatives. -/
theorem exceptional_extends {g r : Nat} (he : g ∈ exceptionalMasks) (hg : r &&& g = r)
    (ht : ∀ q ∈ triples, inside q &&& r ≠ inside q) : Extends g r := by
  have hk : redCertificates.map Prod.fst = exceptionalMasks := by decide
  rw [← hk] at he
  obtain ⟨pair,hpair,hg'⟩ := List.mem_map.mp he
  cases pair with
  | mk g' t =>
    change g' = g at hg'
    subst g'
    exact verifies_sound hg ht (List.all_eq_true.mp all_verified (g,t) hpair)

end SevenMasks

/- ## Vertex masks and finite sets -/

namespace SevenMasks

open Finset

def vset (s : ℕ) : Finset (Fin 7) :=
  univ.filter (fun i => s.testBit i.val)

@[simp] theorem mem_vset (s : ℕ) (i : Fin 7) :
    i ∈ vset s ↔ s.testBit i.val = true := by
  simp [vset]

theorem vset_or_single (s : ℕ) (v : Fin 7) :
    vset (s ||| 2 ^ v.val) = insert v (vset s) := by
  ext i
  by_cases h : i = v
  · subst i
    simp [Nat.testBit_or]
  · have hv : v.val ≠ i.val := fun e => h (Fin.ext e.symm)
    simp [Nat.testBit_or, h, hv]

theorem exists_vset (q : Finset (Fin 7)) : ∃ s < 128, q = vset s := by
  induction q using Finset.induction_on with
  | empty => exact ⟨0, by decide, by simp [vset]⟩
  | insert v q _ ih =>
      obtain ⟨s, hs, rfl⟩ := ih
      exact ⟨s ||| 2 ^ v.val, show s ||| 2 ^ v.val < 2 ^ 7 from
        Nat.or_lt_two_pow hs (Nat.pow_lt_pow_right (by decide : 1 < 2) v.isLt),
        (vset_or_single s v).symm⟩

theorem vset_inter_nonempty_iff (s t : ℕ) (hs : s < 128) (_ht : t < 128) :
    (vset s ∩ vset t).Nonempty ↔ s &&& t ≠ 0 := by
  constructor
  · rintro ⟨i, hi⟩ h
    obtain ⟨hsi, hti⟩ := Finset.mem_inter.mp hi
    have hbit := congrArg (fun n : ℕ => n.testBit i.val) h
    simp [Nat.testBit_and, (mem_vset _ _).mp hsi, (mem_vset _ _).mp hti] at hbit
  · intro h
    by_contra he
    apply h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 7
    · by_cases hb : s.testBit i = true
      · have ht : t.testBit i ≠ true := fun hti =>
          he ⟨⟨i, hi⟩, Finset.mem_inter.mpr ⟨(mem_vset _ _).mpr hb, (mem_vset _ _).mpr hti⟩⟩
        simp [Nat.testBit_and, hb, Bool.eq_false_iff.mpr ht]
      · simp [Nat.testBit_and, Bool.eq_false_iff.mpr hb]
    · have hsi : s < 2 ^ i :=
        hs.trans_le (show 2 ^ 7 ≤ 2 ^ i from Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_and, Nat.testBit_lt_two_pow hsi]

theorem maximal_clique_iff_insert (G : SimpleGraph (Fin 7)) (q : Finset (Fin 7)) :
    Maximal (fun t : Finset (Fin 7) => G.IsClique (t : Set (Fin 7))) q ↔
      G.IsClique (q : Set (Fin 7)) ∧
        ∀ v ∉ q, ¬ G.IsClique ((insert v q : Finset (Fin 7)) : Set (Fin 7)) := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro v hv hcl
    exact hv (h.2 hcl (Finset.subset_insert _ _) (Finset.mem_insert_self ..))
  · rintro ⟨hq, hno⟩
    refine ⟨hq, ?_⟩
    intro t hcl hqt v hvt
    by_contra hv
    exact hno v hv (hcl.subset (Finset.insert_subset hvt hqt))

end SevenMasks

/- ## Encoding the edges of a simple graph -/

namespace SevenGraphs
open SimpleGraph

private def pack : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n+1, f => Nat.bit (f 0) (pack n (fun k => f (k+1)))

private theorem pack_test (n i : ℕ) (f : ℕ → Bool) :
    (pack n f).testBit i = (decide (i < n) && f i) := by
  induction n generalizing i f with
  | zero => simp [pack]
  | succ n ih =>
    cases i with
    | zero => simp [pack]
    | succ j => simpa [pack, Nat.testBit_bit_succ] using ih j (fun k => f (k+1))

private theorem pack_bound (n : ℕ) (f : ℕ → Bool) : pack n f < 2 ^ n := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have h := ih (fun k => f (k+1))
    rw [pack, pow_succ]
    cases f 0 <;> simp only [Nat.bit_false, Nat.bit_true] <;> omega

def edgeNo (i j : Fin 7) : ℕ := j.val * (j.val - 1) / 2 + i.val

def lo : Fin 21 → Fin 7 := ![0,0,1,0,1,2,0,1,2,3,0,1,2,3,4,0,1,2,3,4,5]
def hi : Fin 21 → Fin 7 := ![1,2,2,3,3,3,4,4,4,4,5,5,5,5,5,6,6,6,6,6,6]

private theorem pair_ok : ∀ k : Fin 21,
    lo k < hi k ∧ edgeNo (lo k) (hi k) = k.val := by decide
private theorem edge_ok : ∀ i j : Fin 7, i < j →
    ∃ k : Fin 21, edgeNo i j = k.val ∧ lo k = i ∧ hi k = j := by decide

noncomputable def graphMask (G : SimpleGraph (Fin 7)) : ℕ := by
  classical
  exact pack 21 fun k => if h : k < 21 then decide (G.Adj (lo ⟨k,h⟩) (hi ⟨k,h⟩)) else false

theorem maskBound (G : SimpleGraph (Fin 7)) : graphMask G < 2^21 := pack_bound _ _

theorem adjBit (G : SimpleGraph (Fin 7)) (i j : Fin 7) (hij : i < j) :
    (graphMask G).testBit (edgeNo i j) = true ↔ G.Adj i j := by
  obtain ⟨k,h,hi',hj'⟩ := edge_ok i j hij
  simp [graphMask, pack_test, h, k.isLt, hi', hj']

theorem subMask {R G : SimpleGraph (Fin 7)} (hRG : R ≤ G) :
    graphMask R &&& graphMask G = graphMask R := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  by_cases hk : k < 21
  · let e : Fin 21 := ⟨k,hk⟩
    have he := pair_ok e
    by_cases h : (graphMask R).testBit k = true
    · have hr := (adjBit R (lo e) (hi e) he.1).mp (he.2.symm ▸ h)
      have hg := (adjBit G (lo e) (hi e) he.1).mpr (hRG hr)
      rw [he.2] at hg
      change (graphMask G).testBit k = true at hg
      simp [h,hg]
    · simp_all
  · simp [graphMask, pack_test, hk]

end SevenGraphs

/- ## Cliques and independent sets in the graph encoding -/

namespace SevenGraphs
open SevenMasks SimpleGraph Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem inside_table : ∀ q : Fin 128, inside q.val < 2^21 ∧
    ∀ k : Fin 21, (inside q.val).testBit k.val =
      (q.val.testBit (lo k).val && q.val.testBit (hi k).val) := by decide

private theorem and_all (m n : ℕ) :
    m &&& n = m ↔ ∀ k, m.testBit k = true → n.testBit k = true := by
  constructor
  · intro h k hm
    simpa [Nat.testBit_and, hm] using congrArg (fun a : ℕ => a.testBit k) h
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    cases hm : m.testBit k <;> simp_all [Nat.testBit_and]

private theorem and_none (m n : ℕ) :
    m &&& n = 0 ↔ ∀ k, m.testBit k = true → n.testBit k = false := by
  constructor
  · intro h k hm
    simpa [Nat.testBit_and, hm] using congrArg (fun a : ℕ => a.testBit k) h
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    cases hm : m.testBit k <;> simp_all [Nat.testBit_and]

private theorem bitPair {q k : ℕ} (hq : q < 128) (h : (inside q).testBit k = true) :
    ∃ i j : Fin 7, i < j ∧ i ∈ vset q ∧ j ∈ vset q ∧ edgeNo i j = k := by
  have ht := inside_table ⟨q,hq⟩
  have hk : k < 21 := by
    by_contra! hn
    have hb : inside q < 2^k := ht.1.trans_le (Nat.pow_le_pow_right (by decide) hn)
    exact Bool.noConfusion (h.symm.trans (Nat.testBit_lt_two_pow hb))
  let e : Fin 21 := ⟨k,hk⟩
  have hh := ht.2 e
  have hm := Bool.and_eq_true_iff.mp (hh.symm.trans h)
  exact ⟨lo e, hi e, (pair_ok e).1, (mem_vset ..).mpr hm.1,
      (mem_vset ..).mpr hm.2, (pair_ok e).2⟩

private theorem pairBit {q : ℕ} (hq : q < 128) {i j : Fin 7}
    (hij : i < j) (hi' : i ∈ vset q) (hj' : j ∈ vset q) :
    (inside q).testBit (edgeNo i j) = true := by
  obtain ⟨e,he,hl,hh⟩ := edge_ok i j hij
  simpa [he, hl, hh, (mem_vset ..).mp hi', (mem_vset ..).mp hj'] using (inside_table ⟨q,hq⟩).2 e

theorem clique_mask (G : SimpleGraph (Fin 7)) {q : ℕ} (hq : q < 128) :
    inside q &&& graphMask G = inside q ↔ G.IsClique (vset q : Set (Fin 7)) := by
  rw [and_all]
  constructor
  · intro h i hi' j hj' hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact (adjBit G i j hlt).mp (h _ (pairBit hq hlt hi' hj'))
    · exact ((adjBit G j i hgt).mp (h _ (pairBit hq hgt hj' hi'))).symm
  · intro h k hk
    obtain ⟨i,j,hij,hi',hj',rfl⟩ := bitPair hq hk
    exact (adjBit G i j hij).mpr (h hi' hj' hij.ne)

theorem indep_mask (R : SimpleGraph (Fin 7)) {q : ℕ} (hq : q < 128) :
    Indep (graphMask R) q ↔ R.IsIndepSet (vset q : Set (Fin 7)) := by
  unfold Indep
  rw [and_none]
  constructor
  · intro h i hi' j hj' hn hadj
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact Bool.noConfusion (((adjBit R i j hlt).mpr hadj).symm.trans
          (h _ (pairBit hq hlt hi' hj')))
    · exact Bool.noConfusion (((adjBit R j i hgt).mpr hadj.symm).symm.trans
          (h _ (pairBit hq hgt hj' hi')))
  · intro h k hk
    obtain ⟨i,j,hij,hi',hj',rfl⟩ := bitPair hq hk
    exact Bool.eq_false_iff.mpr (fun hb => h hi' hj' hij.ne ((adjBit R i j hij).mp hb))

end SevenGraphs

/- ## Interpreting a transversal certificate -/

namespace SevenGraphs
open SevenMasks SimpleGraph Finset

private theorem triple_valid : ∀ q ∈ triples, q < 128 ∧ (vset q).card = 3 := by decide

theorem noTriangle (R : SimpleGraph (Fin 7)) (ht : R.CliqueFree 3) :
    ∀ q ∈ triples, inside q &&& graphMask R ≠ inside q := by
  intro q hq h
  obtain ⟨hb,hc⟩ := triple_valid q hq
  exact ht _ ⟨(clique_mask R hb).mp h, hc⟩

theorem realize (G R : SimpleGraph (Fin 7)) (h : Extends (graphMask G) (graphMask R)) :
    ∃ A : Finset (Fin 7), R.IsIndepSet (A : Set (Fin 7)) ∧
      ∀ q : Finset (Fin 7), q.Nonempty →
        Maximal (fun t : Finset (Fin 7) => G.IsClique (t : Set (Fin 7))) q →
        (∃ x ∈ q, x ∈ A) ∨ ∃ x ∈ q, ∃ y ∈ q, R.Adj x y := by
  classical
  obtain ⟨s,hs,hI,hcover⟩ := h
  refine ⟨vset s, (indep_mask R hs).mp hI, ?_⟩
  intro t ht hmax
  obtain ⟨q,hq,rfl⟩ := exists_vset t
  have hM := (maximal_clique_iff_insert G _).mp hmax
  have hq0 : q ≠ 0 := by rintro rfl; simp [vset] at ht
  have hmc : MaxClique (graphMask G) q := by
    refine ⟨hq0,(clique_mask G hq).mpr hM.1,?_⟩
    intro v hv hbad
    have bound : q ||| 2^v.val < 2^7 :=
      Nat.or_lt_two_pow hq (Nat.pow_lt_pow_right (by decide : 1 < 2) v.isLt)
    have hx := (clique_mask G bound).mp hbad
    rw [vset_or_single] at hx
    exact hM.2 v (by simp [hv]) hx
  rcases hcover q hq hmc with hit | red
  · obtain ⟨v,hv⟩ := (vset_inter_nonempty_iff s q hs hq).mpr hit
    exact Or.inl ⟨v,(mem_inter.mp hv).2,(mem_inter.mp hv).1⟩
  · right
    by_contra! hn
    apply red
    apply (indep_mask R hq).mpr
    intro i hi j hj _
    exact hn i hi j hj
end SevenGraphs

/- ## Vertex permutations and the canonical graph encoding -/

namespace SevenGraphs
open SevenMasks SimpleGraph

private def edgeRow (m : Fin 36) := permutationsE[m.val]?.getD []
private def inverseVertex (m : Fin 36) (i : Fin 7) : Fin 7 :=
  let p := permutations[m.val]?.getD []
  ⟨p.idxOf i.val % 7, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
private theorem perm_data :
    permutationsE = (List.finRange 36).map edgeRow ∧
    (∀ (m : Fin 36) (i j : Fin 7), inverseVertex m i = inverseVertex m j → i = j) ∧
    (∀ (m : Fin 36) (k : Fin 21),
       ((edgeRow m)[k.val]?.getD 21) =
         edgeNo (min (inverseVertex m (lo k)) (inverseVertex m (hi k)))
                (max (inverseVertex m (lo k)) (inverseVertex m (hi k)))) := by decide

private theorem unsortedBit (G : SimpleGraph (Fin 7)) (i j : Fin 7) (hne : i ≠ j) :
    (graphMask G).testBit (edgeNo (min i j) (max i j)) = true ↔ G.Adj i j := by
  rcases lt_or_gt_of_ne hne with h | h
  · simpa [min_eq_left h.le, max_eq_right h.le] using adjBit G i j h
  · simpa [min_eq_right h.le, max_eq_left h.le, G.adj_comm] using adjBit G j i h

theorem perm_not_smaller (G : SimpleGraph (Fin 7))
    (hmin : ∀ σ : Equiv.Perm (Fin 7), graphMask G ≤ graphMask (G.comap σ))
    (e : List ℕ) (he : e ∈ permutationsE) :
    ∃ h : ℕ, graphMask G ≤ h ∧ h < 2^21 ∧ ∀ k : Fin 21,
        h.testBit k.val = (graphMask G).testBit (e[k.val]?.getD 21) := by
  rw [perm_data.1] at he
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp he
  have inj : Function.Injective (inverseVertex m) := fun _ _ h => perm_data.2.1 m _ _ h
  let σ := Equiv.ofBijective (inverseVertex m) ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  refine ⟨graphMask (G.comap σ),hmin σ,maskBound _,?_⟩
  intro k
  have hlt := (pair_ok k).1
  have a := adjBit (G.comap σ) (lo k) (hi k) hlt
  rw [(pair_ok k).2] at a
  have b := unsortedBit G (inverseVertex m (lo k)) (inverseVertex m (hi k)) (inj.ne hlt.ne)
  rw [perm_data.2.2 m k]
  apply Bool.eq_iff_iff.mpr
  exact a.trans b.symm
end SevenGraphs

/- ## Reduction to a minimum representative under relabelling -/

namespace SevenCanonical

open SimpleGraph Finset

def colorable (G R : SimpleGraph (Fin 7)) : Prop :=
  ∃ A : Finset (Fin 7), R.IsIndepSet (A : Set (Fin 7)) ∧
    ∀ q : Finset (Fin 7), q.Nonempty →
      Maximal (fun t : Finset (Fin 7) => G.IsClique (t : Set (Fin 7))) q →
      (∃ x ∈ q, x ∈ A) ∨ ∃ x ∈ q, ∃ y ∈ q, R.Adj x y

private theorem of_comap (G R : SimpleGraph (Fin 7)) (σ : Equiv.Perm (Fin 7))
    (h : colorable (G.comap σ) (R.comap σ)) : colorable G R := by
  obtain ⟨B, hind, hit⟩ := h
  refine ⟨B.map σ.toEmbedding, ?_, ?_⟩
  · rw [SimpleGraph.isIndepSet_iff] at hind ⊢
    intro x hx y hy hn hadj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
    exact hind hi hj (ne_of_apply_ne σ hn) hadj
  · intro q hq hmax
    let p := q.map σ.symm.toEmbedding
    have memP {i : Fin 7} : i ∈ p ↔ σ i ∈ q := Finset.mem_map_equiv
    have maxP : Maximal (fun t : Finset (Fin 7) =>
        (G.comap σ).IsClique (t : Set (Fin 7))) p := by
      constructor
      · intro i hi j hj hne
        exact hmax.1 (memP.mp hi) (memP.mp hj) (σ.injective.ne hne)
      · intro t hcl hpt i hit'
        have projected : G.IsClique ((t.map σ.toEmbedding : Finset (Fin 7)) : Set (Fin 7)) := by
          intro x hx y hy hne
          obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
          obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
          exact hcl ha hb (ne_of_apply_ne σ hne)
        have covers : q ⊆ t.map σ.toEmbedding := by
          intro x hx
          apply Finset.mem_map_equiv.mpr
          apply hpt
          exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
        exact memP.mpr (hmax.2 projected covers (Finset.mem_map.mpr ⟨i, hit', rfl⟩))
    rcases hit p hq.map maxP with ⟨i, hi, hb⟩ | ⟨i, hi, j, hj, hij⟩
    · exact Or.inl ⟨σ i, memP.mp hi, Finset.mem_map.mpr ⟨i, hb, rfl⟩⟩
    · exact Or.inr ⟨σ i, memP.mp hi, σ j, memP.mp hj, hij⟩

theorem of_minimal (encode : SimpleGraph (Fin 7) → ℕ)
    (finiteCase : ∀ G R : SimpleGraph (Fin 7),
      (∀ σ : Equiv.Perm (Fin 7), encode G ≤ encode (G.comap σ)) →
      R ≤ G → R.CliqueFree 3 → colorable G R) :
    ∀ G R : SimpleGraph (Fin 7), R ≤ G → R.CliqueFree 3 → colorable G R := by
  classical
  intro G R hRG htri
  obtain ⟨σ, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun π : Equiv.Perm (Fin 7) => encode (G.comap π)) Finset.univ_nonempty
  apply of_comap G R σ
  apply finiteCase
  · intro τ
    exact hmin (τ.trans σ) (Finset.mem_univ _)
  · exact fun _ _ h => hRG h
  · exact htri.comap (SimpleGraph.Iso.comap σ R).isContained

end SevenCanonical

/- ## Restoring the original link and its isolated vertices -/

open SimpleGraph Finset

private theorem imageClique {U V : Type*} [DecidableEq V] (G : SimpleGraph V) (f : U → V)
    {s : Finset U} (hs : (G.comap f).IsClique (s : Set U)) :
    G.IsClique (s.image f : Set V) := by
  rintro _ hx _ hy hne
  obtain ⟨x, hsx, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y, hsy, rfl⟩ := Finset.mem_image.mp hy
  exact hs hsx hsy (ne_of_apply_ne f hne)

private theorem transferSeven (finiteCase :
    ∀ (G R : SimpleGraph (Fin 7)), R ≤ G → R.CliqueFree 3 →
      ∃ A : Finset (Fin 7), R.IsIndepSet (A : Set (Fin 7)) ∧
        ∀ q : Finset (Fin 7), q.Nonempty →
          Maximal (fun t : Finset (Fin 7) => G.IsClique (t : Set (Fin 7))) q →
          (∃ x ∈ q, x ∈ A) ∨ ∃ x ∈ q, ∃ y ∈ q, R.Adj x y) : OMA.R_Erdos151_erdos_151_R3.H1 := by
  classical
  intro n G R N hRG htri hbound
  let S := N.filter fun x => ∃ y ∈ N, G.Adj x y
  have subN : S ⊆ N := Finset.filter_subset _ _
  have active {x y} (hx : x ∈ N) (hy : y ∈ N) (h : R.Adj x y) : x ∈ S :=
    Finset.mem_filter.mpr ⟨hx, y, hy, hRG h⟩
  by_cases hS : S.Nonempty
  · obtain ⟨s, hs⟩ := hS
    let : Nonempty (↥S) := ⟨⟨s, hs⟩⟩
    let e : S ↪ Fin 7 := (Fintype.equivFin S).toEmbedding.trans
      (Fin.castLEEmb (by rw [Fintype.card_coe]; exact hbound))
    let f (i : Fin 7) : Fin n := (Function.invFun e i).val
    let g (z : Fin n) : Fin 7 := if hz : z ∈ S then e ⟨z, hz⟩ else 0
    have inverse {z} (hz : z ∈ S) : f (g z) = z := by
      simp only [g, dif_pos hz, f]
      exact congrArg Subtype.val (Function.leftInverse_invFun e.injective ⟨z, hz⟩)
    have lands (i) : f i ∈ N := subN (Function.invFun e i).property
    have noTri : (R.comap f).CliqueFree 3 := by
      intro c hc
      have inj : Set.InjOn f (c : Set (Fin 7)) := by
        intro x hx y hy he
        by_contra hn
        have bad : R.Adj (f x) (f y) := hc.isClique hx hy hn
        exact bad.ne he
      exact htri (c.image f) ⟨imageClique R f hc.isClique,
        (Finset.card_image_of_injOn inj).trans hc.card_eq⟩
    obtain ⟨B, hind, hit⟩ := finiteCase (G.comap f) (R.comap f) (fun _ _ h => hRG h) noTri
    let A := B.image f ∪ (N \ S)
    have inN : A ⊆ N := by
      intro z hz
      rcases Finset.mem_union.mp hz with h | h
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
        exact lands i
      · exact (Finset.mem_sdiff.mp h).1
    refine ⟨A, inN, ?_, ?_⟩
    · rw [SimpleGraph.isIndepSet_iff] at hind ⊢
      intro x hx y hy hne hadj
      have lift_mem {v} (hv : v ∈ A) (ht : v ∈ S) : v ∈ B.image f :=
        (Finset.mem_union.mp hv).resolve_right (fun h => (Finset.mem_sdiff.mp h).2 ht)
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (lift_mem hx (active (inN hx) (inN hy) hadj))
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (lift_mem hy (active (inN hy) (inN hx) hadj.symm))
      exact hind hi hj (ne_of_apply_ne f hne) hadj
    · intro q hq hmax
      by_cases hqs : q ⊆ S
      · have start : (G.comap f).IsClique ((q.image g : Finset (Fin 7)) : Set (Fin 7)) := by
          intro i hi j hj hne
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
          change G.Adj (f (g u)) (f (g v))
          rw [inverse (hqs hu), inverse (hqs hv)]
          exact hmax.1.2 hu hv (ne_of_apply_ne g hne)
        obtain ⟨Q, extended, maximal⟩ := Finite.exists_le_maximal
          (p := fun t : Finset (Fin 7) => (G.comap f).IsClique (t : Set (Fin 7))) start
        have qsub : q ⊆ Q.image f := by
          intro z hz
          exact Finset.mem_image.mpr ⟨g z, extended (Finset.mem_image_of_mem g hz), inverse (hqs hz)⟩
        have Qin : Q.image f ⊆ N := by
          intro z hz
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
          exact lands i
        have back : Q.image f ⊆ q := hmax.2 ⟨Qin, imageClique G f maximal.1⟩ qsub
        have proj {i} (hi : i ∈ Q) : f i ∈ q := back (Finset.mem_image_of_mem f hi)
        rcases hit Q ((hq.image g).mono extended) maximal with ⟨i, hi, hiB⟩ | ⟨i, hi, j, hj, hij⟩
        · exact Or.inl ⟨f i, proj hi, Finset.mem_union_left _ (Finset.mem_image_of_mem f hiB)⟩
        · exact Or.inr ⟨f i, proj hi, f j, proj hj, hij⟩
      · obtain ⟨z, hz, hnot⟩ := Finset.not_subset.mp hqs
        exact Or.inl ⟨z, hz, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hmax.1.1 hz, hnot⟩)⟩
  · refine ⟨N, Subset.rfl, ?_, ?_⟩
    · rw [SimpleGraph.isIndepSet_iff]
      intro x hx y hy _ hxy
      exact hS ⟨x, active hx hy hxy⟩
    · intro q hq hmax
      obtain ⟨x, hx⟩ := hq
      exact Or.inl ⟨x, hx, hmax.1.1 hx⟩

theorem sevenExtension : OMA.R_Erdos151_erdos_151_R3.H1 := by
  apply transferSeven (SevenCanonical.of_minimal SevenGraphs.graphMask ?_)
  intro G R hmin hRG htri
  apply SevenGraphs.realize
  have hsub := SevenGraphs.subMask hRG
  rcases SevenMasks.classified _ (SevenGraphs.maskBound G)
      (SevenGraphs.perm_not_smaller G hmin) with ⟨s,hs,hstable⟩ | he
  · refine ⟨s,hs,?_,fun q hq hm => Or.inl (hstable.2 q hq hm)⟩
    apply (SevenGraphs.indep_mask R hs).mpr
    have hG := (SevenGraphs.indep_mask G hs).mp hstable.1
    intro x hx y hy hne hr
    exact hG hx hy hne (hRG hr)
  · exact SevenMasks.exceptional_extends he hsub (SevenGraphs.noTriangle R htri)

end UpstreamSeven

section UpstreamExoo

/-
# Exoo 39-Vertex Ramsey(3, 10) Lower Bound (Erdős 151)

Proves `OMA.R_Erdos151_erdos_151_R3_H4_R1.H2`: if `Erdos151.H m = 10`, then `40 ≤ m`.
We exhibit Geoffrey Exoo's 39-vertex triangle-free graph (`r3.10.39` complement) on `Fin 39` and
verify by pure kernel reduction (`decide`) both triangle-freeness and a branch-and-bound
certificate covering every non-neighborhood leaf with disjoint `v1`, `e2`, and `c5` blocks
whose independence-number upper bound is `< 10`. Any `m ≤ 39` yields an induced triangle-free
subgraph on `Fin m` of `Erdos151.H m ≤ 9`, ruling out `Erdos151.H m = 10`.
-/

open SimpleGraph

def e151_pow2 : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | 5 => 32
  | 6 => 64
  | 7 => 128
  | 8 => 256
  | 9 => 512
  | 10 => 1024
  | 11 => 2048
  | 12 => 4096
  | 13 => 8192
  | 14 => 16384
  | 15 => 32768
  | 16 => 65536
  | 17 => 131072
  | 18 => 262144
  | 19 => 524288
  | 20 => 1048576
  | 21 => 2097152
  | 22 => 4194304
  | 23 => 8388608
  | 24 => 16777216
  | 25 => 33554432
  | 26 => 67108864
  | 27 => 134217728
  | 28 => 268435456
  | 29 => 536870912
  | 30 => 1073741824
  | 31 => 2147483648
  | 32 => 4294967296
  | 33 => 8589934592
  | 34 => 17179869184
  | 35 => 34359738368
  | 36 => 68719476736
  | 37 => 137438953472
  | 38 => 274877906944
  | _ => 0

def e151_row : Nat → Nat
  | 0 => 8665465938
  | 1 => 17330931845
  | 2 => 138782314762
  | 3 => 2686722580
  | 4 => 347926446121
  | 5 => 17718973008
  | 6 => 69831237793
  | 7 => 2223522114
  | 8 => 279323903620
  | 9 => 146298439976
  | 10 => 71408568577
  | 11 => 4336948738
  | 12 => 283551803428
  | 13 => 154754240584
  | 14 => 1344545936
  | 15 => 17450993921
  | 16 => 70334452226
  | 17 => 2189762596
  | 18 => 279257432136
  | 19 => 8725496976
  | 20 => 279259390468
  | 21 => 77448921128
  | 22 => 429775717440
  | 23 => 70351194241
  | 24 => 139629695234
  | 25 => 9210824784
  | 26 => 154787909761
  | 27 => 35771654402
  | 28 => 71542292996
  | 29 => 38965150760
  | 30 => 294347948100
  | 31 => 5654054024
  | 32 => 148714555664
  | 33 => 55870755329
  | 34 => 78454497314
  | 35 => 490297360384
  | 36 => 51818595408
  | 37 => 38742794756
  | 38 => 35438989584
  | _ => 0

def e151_adj (u v : Nat) : Bool :=
  (e151_row u / e151_pow2 v) % 2 == 1

def e151_checkSymm : Bool :=
  (List.range 39).all fun u => (List.range 39).all fun v => e151_adj u v == e151_adj v u

def e151_checkIrrefl : Bool :=
  (List.range 39).all fun u => !e151_adj u u

def e151_checkTri : Bool :=
  (List.range 39).all fun u =>
    (List.range 39).all fun v =>
      !e151_adj u v || (List.range 39).all fun w => !(e151_adj u w && e151_adj v w)

lemma e151_checkSymm_ok : e151_checkSymm = true := by decide
lemma e151_checkIrrefl_ok : e151_checkIrrefl = true := by decide
lemma e151_checkTri_ok : e151_checkTri = true := by decide

lemma e151_adj_symm {u v : Fin 39} (h : e151_adj u.1 v.1 = true) :
    e151_adj v.1 u.1 = true := by
  have h1 := List.all_eq_true.mp e151_checkSymm_ok u.1 (List.mem_range.mpr u.2)
  have h2 := List.all_eq_true.mp h1 v.1 (List.mem_range.mpr v.2)
  rw [← beq_iff_eq.mp h2]
  exact h

lemma e151_adj_irrefl (u : Fin 39) : e151_adj u.1 u.1 = false := by
  have h1 := List.all_eq_true.mp e151_checkIrrefl_ok u.1 (List.mem_range.mpr u.2)
  simpa using h1

def e151_graph : SimpleGraph (Fin 39) where
  Adj u v := e151_adj u.1 v.1 = true
  symm := ⟨fun _ _ h => e151_adj_symm h⟩
  loopless := ⟨fun u h => by
    have hir := e151_adj_irrefl u
    rw [h] at hir
    cases hir⟩

lemma e151_graph_triFree : e151_graph.CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
  have hab' : e151_adj a.1 b.1 = true := hs.isClique (by simp) (by simp) hab
  have hac' : e151_adj a.1 c.1 = true := hs.isClique (by simp) (by simp) hac
  have hbc' : e151_adj b.1 c.1 = true := hs.isClique (by simp) (by simp) hbc
  have h1 := List.all_eq_true.mp e151_checkTri_ok a.1 (List.mem_range.mpr a.2)
  have h2 := List.all_eq_true.mp h1 b.1 (List.mem_range.mpr b.2)
  rw [hab'] at h2
  simp only [Bool.not_true, Bool.false_or] at h2
  have h3 := List.all_eq_true.mp h2 c.1 (List.mem_range.mpr c.2)
  rw [hac', hbc'] at h3
  simp at h3

inductive E151Block where
  | v1 (a : Nat)
  | e2 (a b : Nat)
  | c5 (a b c d e : Nat)

inductive E151Cert where
  | leaf (blocks : List E151Block)
  | branch (v : Nat) (tIn tOut : E151Cert)

def e151_blockMem (x : Nat) : E151Block → Bool
  | .v1 a => x == a
  | .e2 a b => x == a || x == b
  | .c5 a b c d e => x == a || x == b || x == c || x == d || x == e

def e151_blockValid : E151Block → Bool
  | .v1 a => Nat.ble (a + 1) 39
  | .e2 a b => Nat.ble (a + 1) 39 && Nat.ble (b + 1) 39 && e151_adj a b
  | .c5 a b c d e =>
      Nat.ble (a + 1) 39 && Nat.ble (b + 1) 39 && Nat.ble (c + 1) 39 &&
      Nat.ble (d + 1) 39 && Nat.ble (e + 1) 39 &&
      e151_adj a b && e151_adj b c && e151_adj c d && e151_adj d e && e151_adj e a

def e151_blockCap : E151Block → Nat
  | .v1 _ => 1
  | .e2 _ _ => 1
  | .c5 _ _ _ _ _ => 2

def e151_blocksMem (x : Nat) (blocks : List E151Block) : Bool :=
  blocks.any (e151_blockMem x)

def e151_capSum : List E151Block → Nat
  | [] => 0
  | b :: bs => e151_blockCap b + e151_capSum bs

def e151_checkCert : E151Cert → List Nat → Nat → Bool
  | .leaf blocks, rem, need =>
      blocks.all e151_blockValid &&
      rem.all (fun x => e151_blocksMem x blocks) &&
      Nat.ble (e151_capSum blocks + 1) need
  | .branch v tIn tOut, rem, need =>
      if need == 0 then false
      else
        Nat.ble (v + 1) 39 &&
        e151_checkCert tIn (rem.filter (fun x => x != v && !e151_adj v x)) (need - 1) &&
        e151_checkCert tOut (rem.filter (fun x => x != v)) need

lemma e151_lt_of_ble {a b : Nat} (h : Nat.ble (a + 1) b = true) : a < b :=
  Nat.le_of_ble_eq_true h

lemma e151_edge_card_le {s : Finset (Fin 39)} (hs : e151_graph.IsIndepSet (s : Set (Fin 39)))
    {a b : Nat} (ha : a < 39) (hb : b < 39) (hadj : e151_adj a b = true) :
    (s.filter (fun x : Fin 39 => x.1 == a || x.1 == b)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun x hx y hy => ?_
  by_contra hxy
  have hxv := (Finset.mem_filter.mp hx).1
  have hyv := (Finset.mem_filter.mp hy).1
  have hxab := (Finset.mem_filter.mp hx).2
  have hyab := (Finset.mem_filter.mp hy).2
  have hneq : x.1 ≠ y.1 := fun h => hxy (Fin.ext h)
  simp only [Bool.or_eq_true, beq_iff_eq] at hxab hyab
  rcases hxab with hxa | hxa <;> rcases hyab with hye | hye
  · exact hneq (hxa.trans hye.symm)
  · have h1 : x = ⟨a, ha⟩ := Fin.ext hxa
    have h2 : y = ⟨b, hb⟩ := Fin.ext hye
    subst h1; subst h2
    exact hs hxv hyv hxy hadj
  · have h1 : x = ⟨b, hb⟩ := Fin.ext hxa
    have h2 : y = ⟨a, ha⟩ := Fin.ext hye
    subst h1; subst h2
    exact hs hxv hyv hxy (e151_adj_symm (u := ⟨a, ha⟩) (v := ⟨b, hb⟩) hadj)
  · exact hneq (hxa.trans hye.symm)

lemma e151_block_card_le {s : Finset (Fin 39)} (hs : e151_graph.IsIndepSet (s : Set (Fin 39)))
    {b : E151Block} (hb : e151_blockValid b = true) :
    (s.filter (fun x => e151_blockMem x.1 b = true)).card ≤ e151_blockCap b := by
  cases b with
  | v1 a =>
    dsimp only [e151_blockValid] at hb
    have ha : a < 39 := e151_lt_of_ble hb
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    have hxa := beq_iff_eq.mp (Finset.mem_filter.mp hx).2
    have hya := beq_iff_eq.mp (Finset.mem_filter.mp hy).2
    exact Fin.ext (hxa.trans hya.symm)
  | e2 a b =>
    dsimp only [e151_blockValid] at hb
    simp only [Bool.and_eq_true] at hb
    exact e151_edge_card_le hs (e151_lt_of_ble hb.1.1) (e151_lt_of_ble hb.1.2) hb.2
  | c5 a b c d e =>
    dsimp only [e151_blockValid] at hb
    simp only [Bool.and_eq_true] at hb
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb'⟩, hc⟩, hd⟩, he⟩, hab⟩, hbc⟩, hcd⟩, hde⟩, hea⟩ := hb
    have ha' : a < 39 := e151_lt_of_ble ha
    have hb'' : b < 39 := e151_lt_of_ble hb'
    have hc' : c < 39 := e151_lt_of_ble hc
    have hd' : d < 39 := e151_lt_of_ble hd
    have he' : e < 39 := e151_lt_of_ble he
    let t := s.filter (fun x : Fin 39 => e151_blockMem x.1 (.c5 a b c d e) = true)
    change t.card ≤ 2
    by_cases hmem : (⟨e, he'⟩ : Fin 39) ∈ s
    · have hsub : t ⊆ insert ⟨e, he'⟩ (s.filter (fun x : Fin 39 => x.1 == b || x.1 == c)) := by
        intro x hx
        have hxs := (Finset.mem_filter.mp hx).1
        have hxm := (Finset.mem_filter.mp hx).2
        dsimp only [e151_blockMem] at hxm
        simp only [Bool.or_eq_true, beq_iff_eq] at hxm
        rcases hxm with (((hxa | hxb) | hxc) | hxd) | hxe
        · refine False.elim (hs hmem hxs ?_ ?_)
          · intro h
            have hne : e ≠ a := fun heq => by
              have hir := e151_adj_irrefl ⟨e, he'⟩
              rw [← heq] at hea
              rw [hea] at hir
              cases hir
            exact hne ((congrArg Fin.val h).trans hxa)
          · change e151_adj e x.1 = true
            rw [hxa]
            exact hea
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxs, by simp [hxb]⟩)
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxs, by simp [hxc]⟩)
        · refine False.elim (hs hxs hmem ?_ ?_)
          · intro h
            have hne : d ≠ e := fun heq => by
              have hir := e151_adj_irrefl ⟨e, he'⟩
              rw [heq] at hde
              rw [hde] at hir
              cases hir
            exact hne (hxd.symm.trans (congrArg Fin.val h))
          · change e151_adj x.1 e = true
            rw [hxd]
            exact hde
        · exact Finset.mem_insert.mpr (Or.inl (Fin.ext hxe))
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hbc_card := e151_edge_card_le hs hb'' hc' hbc
      omega
    · have hsub : t ⊆ s.filter (fun x : Fin 39 => x.1 == a || x.1 == b) ∪
          s.filter (fun x : Fin 39 => x.1 == c || x.1 == d) := by
        intro x hx
        have hxs := (Finset.mem_filter.mp hx).1
        have hxm := (Finset.mem_filter.mp hx).2
        dsimp only [e151_blockMem] at hxm
        simp only [Bool.or_eq_true, beq_iff_eq] at hxm
        rcases hxm with (((hxa | hxb) | hxc) | hxd) | hxe
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxs, by simp [hxa]⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxs, by simp [hxb]⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxs, by simp [hxc]⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxs, by simp [hxd]⟩)
        · exact False.elim (hmem (by convert hxs using 1; exact Fin.ext hxe.symm))
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hab_card := e151_edge_card_le hs ha' hb'' hab
      have hcd_card := e151_edge_card_le hs hc' hd' hcd
      omega

lemma e151_blocks_card_le {s : Finset (Fin 39)} (hs : e151_graph.IsIndepSet (s : Set (Fin 39)))
    : ∀ (blocks : List E151Block), blocks.all e151_blockValid = true →
      ∀ (t : Finset (Fin 39)), t ⊆ s → (∀ x ∈ t, e151_blocksMem x.1 blocks = true) →
        t.card ≤ e151_capSum blocks
  | [], _, t, _, htmem => by
    have hempty : t = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
      have hm := htmem x hx
      simp [e151_blocksMem] at hm
    simp [hempty, e151_capSum]
  | b :: bs, hval, t, hsub, htmem => by
    simp only [List.all_cons, Bool.and_eq_true] at hval
    let tb := t.filter (fun x => e151_blockMem x.1 b = true)
    let tr := t.filter (fun x => e151_blockMem x.1 b = false)
    have hdisj : Disjoint tb tr := Finset.disjoint_left.mpr fun x hx₁ hx₂ => by
      have h1 := (Finset.mem_filter.mp hx₁).2
      have h2 := (Finset.mem_filter.mp hx₂).2
      rw [h1] at h2
      cases h2
    have hunion : t = tb ∪ tr := by
      ext x
      simp only [Finset.mem_union, tb, tr, Finset.mem_filter]
      cases hbm : e151_blockMem x.1 b <;> simp
    have htb_sub : tb ⊆ s.filter (fun x => e151_blockMem x.1 b = true) := fun x hx =>
      Finset.mem_filter.mpr ⟨hsub (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
    have htb_le : tb.card ≤ e151_blockCap b :=
      (Finset.card_le_card htb_sub).trans (e151_block_card_le hs hval.1)
    have htr_le : tr.card ≤ e151_capSum bs := by
      apply e151_blocks_card_le hs bs hval.2 tr (fun x hx => hsub (Finset.mem_filter.mp hx).1)
      intro x hx
      have hxt := (Finset.mem_filter.mp hx).1
      have hxnb := (Finset.mem_filter.mp hx).2
      have hm := htmem x hxt
      dsimp only [e151_blocksMem] at hm ⊢
      simp only [List.any_cons, Bool.or_eq_true] at hm
      rcases hm with hxb | hxbs
      · rw [hxb] at hxnb
        cases hxnb
      · exact hxbs
    have hcard : t.card = tb.card + tr.card := by
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    dsimp only [e151_capSum]
    omega

lemma e151_checkCert_sound :
    ∀ (c : E151Cert) (rem : List Nat) (need : Nat),
      e151_checkCert c rem need = true →
      ∀ (s : Finset (Fin 39)), e151_graph.IsIndepSet (s : Set (Fin 39)) →
        (∀ x ∈ s, x.1 ∈ rem) → need ≤ s.card → False
  | .leaf blocks, rem, need, hc, s, hs, hrem, hneed => by
    dsimp only [e151_checkCert] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hval, hall⟩, hcap⟩ := hc
    have hcap_lt : e151_capSum blocks < need := e151_lt_of_ble hcap
    have hle : s.card ≤ e151_capSum blocks := by
      apply e151_blocks_card_le hs blocks hval s (Finset.Subset.refl s)
      intro x hx
      exact List.all_eq_true.mp hall x.1 (hrem x hx)
    omega
  | .branch v tIn tOut, rem, need, hc, s, hs, hrem, hneed => by
    dsimp only [e151_checkCert] at hc
    by_cases hn0 : need = 0
    · simp [hn0] at hc
    have hne0 : (need == 0) = false := beq_false_of_ne hn0
    rw [if_neg (by simp [hne0])] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hv_ble, hcIn⟩, hcOut⟩ := hc
    have hv : v < 39 := e151_lt_of_ble hv_ble
    by_cases hvs : (⟨v, hv⟩ : Fin 39) ∈ s
    · let s' := s.erase ⟨v, hv⟩
      have hs' : e151_graph.IsIndepSet (s' : Set (Fin 39)) :=
        fun x hx y hy hxy => hs (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hxy
      have hrem' : ∀ x ∈ s', x.1 ∈ rem.filter (fun u => u != v && !e151_adj v u) := by
        intro x hx
        have hxs := Finset.mem_of_mem_erase hx
        have hne : x ≠ ⟨v, hv⟩ := (Finset.mem_erase.mp hx).1
        have hne_val : x.1 ≠ v := fun h => hne (Fin.ext h)
        have hnadj : e151_adj v x.1 = false := by
          by_contra h
          have hadj : e151_adj v x.1 = true := Bool.eq_true_of_not_eq_false h
          exact hs hvs hxs hne.symm hadj
        exact List.mem_filter.mpr ⟨hrem x hxs, by simp [hne_val, hnadj]⟩
      have hcard' : need - 1 ≤ s'.card := by
        rw [Finset.card_erase_of_mem hvs]
        omega
      exact e151_checkCert_sound tIn _ (need - 1) hcIn s' hs' hrem' hcard'
    · have hrem' : ∀ x ∈ s, x.1 ∈ rem.filter (fun u => u != v) := by
        intro x hx
        have hne : x.1 ≠ v := fun h => hvs (by convert hx using 1; exact Fin.ext h.symm)
        exact List.mem_filter.mpr ⟨hrem x hx, bne_iff_ne.mpr hne⟩
      exact e151_checkCert_sound tOut _ need hcOut s hs hrem' hneed

def e151_cert_00 : E151Cert :=
  .branch 38
    (
      .leaf [.c5 2 17 31 24 37, .c5 7 14 21 27 19, .e2 0 6, .e2 9 11]
    )
    (
      .branch 7
        (
          .leaf [.c5 2 12 11 9 20, .e2 0 4, .e2 17 18, .e2 21 27, .e2 24 37]
        )
        (
          .branch 24
            (
              .leaf [.c5 4 14 21 27 19, .e2 0 6, .e2 2 17, .e2 9 11]
            )
            (
              .branch 2
                (
                  .leaf [.c5 0 4 14 18 6, .e2 9 11, .e2 19 27, .v1 21, .v1 31]
                )
                (
                  .branch 19
                    (
                      .leaf [.e2 0 6, .e2 8 9, .e2 11 12, .e2 14 21, .e2 17 31, .v1 37]
                    )
                    (
                      .leaf [.c5 0 4 14 18 6, .c5 8 9 20 21 27, .e2 11 12, .e2 17 31, .v1 37]
                    )
                )
            )
        )
    )

def e151_cert_01 : E151Cert :=
  .branch 24
    (
      .branch 6
        (
          .branch 21
            (
              .leaf [.e2 2 17, .e2 9 11, .e2 19 4, .v1 26, .v1 38]
            )
            (
              .leaf [.c5 9 11 15 19 33, .e2 2 17, .e2 14 4, .e2 26 27, .v1 38]
            )
        )
        (
          .branch 21
            (
              .leaf [.c5 0 4 19 7 26, .e2 9 11, .e2 13 17, .e2 2 30, .v1 38]
            )
            (
              .branch 19
                (
                  .leaf [.c5 2 17 13 14 30, .e2 0 26, .e2 9 11, .e2 22 38, .v1 36]
                )
                (
                  .branch 14
                    (
                      .leaf [.c5 0 15 11 9 33, .e2 2 17, .e2 22 38, .e2 26 27, .v1 36]
                    )
                    (
                      .leaf [.c5 0 15 11 9 33, .c5 2 17 13 27 30, .e2 7 26, .e2 22 38, .e2 4 36]
                    )
                )
            )
        )
    )
    (
      .branch 38
        (
          .branch 7
            (
              .leaf [.c5 0 15 11 9 33, .e2 36 21, .e2 27 13, .e2 17 2, .v1 37]
            )
            (
              .branch 27
                (
                  .leaf [.c5 0 15 11 9 33, .e2 6 36, .e2 31 17, .e2 2 37, .v1 14]
                )
                (
                  .leaf [.c5 0 1 2 37 26, .c5 6 13 14 21 36, .c5 9 11 15 19 33, .e2 17 31]
                )
            )
        )
        (
          .branch 26
            (
              .branch 2
                (
                  .leaf [.c5 4 14 13 6 36, .c5 9 11 15 19 33, .e2 21 22, .v1 31]
                )
                (
                  .branch 21
                    (
                      .leaf [.c5 6 13 17 31 30, .e2 1 11, .e2 4 19, .e2 8 9]
                    )
                    (
                      .branch 6
                        (
                          .leaf [.c5 8 9 33 19 15, .e2 1 11, .e2 4 14, .e2 17 31]
                        )
                        (
                          .leaf [.c5 8 9 33 19 15, .c5 13 14 30 31 17, .e2 1 11, .e2 4 36, .v1 22]
                        )
                    )
                )
            )
            (
              .branch 21
                (
                  .branch 6
                    (
                      .leaf [.c5 1 2 8 9 11, .e2 4 19, .e2 17 31, .v1 12, .v1 37]
                    )
                    (
                      .leaf [.c5 0 1 7 19 4, .c5 2 8 9 11 12, .e2 18 17, .e2 13 37, .e2 30 31]
                    )
                )
                (
                  .branch 8
                    (
                      .branch 13
                        (
                          .leaf [.e2 11 1, .e2 18 19, .e2 30 31, .e2 33 0, .e2 4 36, .v1 22]
                        )
                        (
                          .branch 6
                            (
                              .leaf [.e2 1 11, .e2 12 33, .e2 14 4, .e2 17 31, .e2 19 20, .v1 37]
                            )
                            (
                              .leaf [.c5 0 1 11 12 33, .c5 14 18 17 31 30, .e2 20 19, .e2 4 36, .e2 22 37]
                            )
                        )
                    )
                    (
                      .branch 19
                        (
                          .branch 12
                            (
                              .leaf [.e2 1 0, .e2 9 37, .e2 14 30, .e2 17 31, .e2 22 6, .v1 36]
                            )
                            (
                              .leaf [.c5 0 1 2 30 6, .e2 11 9, .e2 14 13, .e2 17 31, .e2 22 37, .v1 36]
                            )
                        )
                        (
                          .branch 13
                            (
                              .branch 1
                                (
                                  .leaf [.e2 4 36, .e2 9 33, .e2 30 31, .v1 15, .v1 18, .v1 22]
                                )
                                (
                                  .leaf [.c5 0 15 11 9 33, .e2 2 30, .e2 4 36, .e2 7 31, .v1 18, .v1 22]
                                )
                            )
                            (
                              .branch 0
                                (
                                  .leaf [.c5 2 12 11 9 20, .c5 7 14 18 17 31, .e2 22 37, .e2 27 30, .v1 36]
                                )
                                (
                                  .branch 30
                                    (
                                      .leaf [.e2 4 36, .e2 7 1, .e2 15 11, .e2 12 33, .e2 17 18, .e2 20 9, .e2 22 37]
                                    )
                                    (
                                      .branch 2
                                        (
                                          .branch 6
                                            (
                                              .leaf [.e2 4 14, .e2 15 11, .e2 9 33, .v1 27, .v1 31]
                                            )
                                            (
                                              .leaf [.e2 15 11, .e2 9 33, .e2 18 14, .e2 4 36, .e2 7 31, .v1 22, .v1 27]
                                            )
                                        )
                                        (
                                          .branch 7
                                            (
                                              .leaf [.e2 4 36, .e2 15 11, .e2 12 33, .e2 17 18, .e2 20 9, .e2 22 37, .v1 27]
                                            )
                                            (
                                              .leaf [.c5 4 14 18 6 36, .e2 15 11, .e2 1 27, .e2 12 33, .e2 17 31, .e2 20 9, .e2 22 37]
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )
    )

def e151_cert_10 : E151Cert :=
  .branch 26
    (
      .branch 8
        (
          .leaf [.c5 3 13 14 30 31, .e2 1 11, .e2 5 17, .e2 19 33, .v1 22]
        )
        (
          .branch 30
            (
              .leaf [.c5 3 9 5 17 13, .c5 11 15 19 33 32, .e2 1 24, .v1 22]
            )
            (
              .branch 9
                (
                  .leaf [.c5 1 2 17 31 24, .e2 13 14, .e2 15 19, .e2 22 38, .v1 32]
                )
                (
                  .leaf [.c5 1 2 3 31 24, .c5 11 15 19 33 32, .e2 5 17, .e2 13 14, .e2 22 38]
                )
            )
        )
    )
    (
      .branch 24
        (
          .branch 33
            (
              .branch 30
                (
                  .leaf [.e2 3 13, .e2 5 17, .e2 11 15, .v1 7, .v1 22]
                )
                (
                  .leaf [.e2 5 17, .e2 2 3, .e2 7 14, .e2 11 15, .e2 13 27, .e2 22 38]
                )
            )
            (
              .branch 30
                (
                  .leaf [.c5 3 9 5 17 13, .e2 0 15, .e2 7 19, .e2 11 32, .v1 22]
                )
                (
                  .leaf [.c5 2 3 9 5 17, .c5 7 14 13 27 19, .e2 0 15, .e2 11 32, .e2 22 38]
                )
            )
        )
        (
          .branch 32
            (
              .branch 13
                (
                  .leaf [.c5 0 1 7 19 15, .e2 2 30, .e2 5 9, .e2 22 38, .v1 25]
                )
                (
                  .branch 1
                    (
                      .leaf [.e2 3 9, .e2 14 30, .e2 15 19, .e2 22 38, .e2 12 5, .e2 17 25]
                    )
                    (
                      .leaf [.c5 2 3 9 5 12, .c5 7 14 30 27 19, .e2 0 15, .e2 17 25, .e2 22 38]
                    )
                )
            )
            (
              .branch 33
                (
                  .branch 2
                    (
                      .leaf [.e2 11 15, .e2 22 38, .e2 18 14, .e2 7 31, .e2 13 27, .v1 5]
                    )
                    (
                      .branch 13
                        (
                          .leaf [.c5 1 7 8 15 11, .e2 18 38, .e2 30 31, .v1 5, .v1 22]
                        )
                        (
                          .branch 7
                            (
                              .leaf [.e2 3 18, .e2 5 17, .e2 11 15, .e2 20 38, .e2 22 37, .e2 27 30]
                            )
                            (
                              .leaf [.c5 1 11 15 8 27, .c5 3 18 14 30 31, .e2 5 17, .e2 20 38, .e2 22 37]
                            )
                        )
                    )
                )
                (
                  .branch 2
                    (
                      .branch 19
                        (
                          .leaf [.e2 5 9, .e2 11 25, .e2 13 14, .e2 22 38, .v1 0, .v1 31]
                        )
                        (
                          .leaf [.e2 0 15, .e2 5 9, .e2 11 25, .e2 22 38, .e2 18 14, .e2 7 31, .e2 13 27]
                        )
                    )
                    (
                      .branch 13
                        (
                          .leaf [.c5 0 1 7 8 15, .e2 5 9, .e2 11 25, .e2 19 18, .e2 22 38, .e2 30 31]
                        )
                        (
                          .branch 9
                            (
                              .branch 7
                                (
                                  .leaf [.e2 0 15, .e2 12 38, .e2 18 17, .e2 27 30, .v1 22, .v1 25]
                                )
                                (
                                  .leaf [.c5 0 1 27 19 15, .c5 14 18 17 31 30, .e2 12 38, .v1 22, .v1 25]
                                )
                            )
                            (
                              .branch 19
                                (
                                  .leaf [.c5 5 12 11 25 17, .e2 0 1, .e2 3 31, .e2 8 38, .e2 14 30, .e2 22 37]
                                )
                                (
                                  .branch 7
                                    (
                                      .leaf [.c5 5 12 11 25 17, .e2 0 15, .e2 3 18, .e2 20 38, .e2 22 37, .e2 27 30]
                                    )
                                    (
                                      .leaf [.c5 0 1 27 8 15, .c5 3 18 14 30 31, .c5 5 12 11 25 17, .e2 20 38, .e2 22 37]
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )
    )

def e151_cert_11 : E151Cert :=
  .branch 18
    (
      .branch 34
        (
          .branch 8
            (
              .leaf [.c5 0 4 25 11 23, .e2 12 16, .e2 20 21, .e2 28 31, .e2 35 37]
            )
            (
              .branch 11
                (
                  .leaf [.c5 2 20 21 27 28, .e2 0 4, .e2 7 31, .e2 35 37, .v1 16]
                )
                (
                  .branch 28
                    (
                      .leaf [.e2 7 23, .e2 10 0, .e2 4 25, .e2 12 16, .e2 20 21, .e2 35 37]
                    )
                    (
                      .leaf [.c5 0 10 31 7 23, .c5 2 12 16 9 20, .e2 4 25, .e2 21 27, .e2 35 37]
                    )
                )
            )
        )
        (
          .branch 9
            (
              .branch 27
                (
                  .leaf [.c5 0 10 31 7 23, .e2 2 12, .e2 4 25, .v1 15, .v1 22]
                )
                (
                  .branch 0
                    (
                      .leaf [.e2 7 31, .e2 13 12, .e2 2 30, .e2 21 22, .v1 25, .v1 35]
                    )
                    (
                      .branch 31
                        (
                          .leaf [.e2 1 2, .e2 4 25, .e2 12 13, .e2 15 21, .e2 22 23, .v1 35]
                        )
                        (
                          .leaf [.c5 1 2 30 23 7, .e2 4 25, .e2 10 22, .e2 12 13, .e2 15 21, .v1 35]
                        )
                    )
                )
            )
            (
              .branch 11
                (
                  .branch 27
                    (
                      .leaf [.e2 5 4, .e2 0 33, .e2 7 31, .e2 16 22, .e2 20 2, .v1 37]
                    )
                    (
                      .branch 2
                        (
                          .leaf [.c5 0 4 5 21 33, .e2 7 31, .e2 16 22, .v1 13, .v1 35]
                        )
                        (
                          .leaf [.c5 0 4 5 21 33, .c5 16 22 28 31 30, .e2 7 8, .e2 20 13, .e2 35 37]
                        )
                    )
                )
                (
                  .branch 27
                    (
                      .branch 0
                        (
                          .leaf [.c5 2 12 16 22 37, .e2 7 31, .v1 5, .v1 20, .v1 25]
                        )
                        (
                          .branch 22
                            (
                              .leaf [.c5 4 5 12 33 25, .e2 2 20, .e2 7 31, .v1 15]
                            )
                            (
                              .leaf [.c5 4 5 12 33 25, .e2 10 31, .e2 7 23, .e2 15 16, .e2 20 2, .v1 37]
                            )
                        )
                    )
                    (
                      .branch 2
                        (
                          .branch 0
                            (
                              .leaf [.e2 5 21, .e2 7 31, .e2 16 22, .v1 13, .v1 25, .v1 35]
                            )
                            (
                              .leaf [.c5 4 5 21 33 25, .c5 7 23 22 10 31, .e2 15 16, .v1 13, .v1 35]
                            )
                        )
                        (
                          .branch 22
                            (
                              .leaf [.c5 0 1 7 8 15, .c5 4 5 12 33 25, .e2 13 20, .e2 30 31, .v1 35]
                            )
                            (
                              .branch 0
                                (
                                  .leaf [.c5 5 12 13 20 21, .e2 8 7, .e2 16 30, .e2 28 31, .e2 35 37, .v1 25]
                                )
                                (
                                  .branch 21
                                    (
                                      .leaf [.c5 1 7 23 30 16, .e2 4 25, .e2 8 10, .e2 12 13, .e2 28 31, .e2 35 37]
                                    )
                                    (
                                      .branch 7
                                        (
                                          .leaf [.c5 4 5 12 33 25, .e2 20 13, .e2 28 15, .e2 16 30, .e2 35 37, .v1 10]
                                        )
                                        (
                                          .leaf [.c5 4 5 12 33 25, .c5 8 10 31 28 15, .e2 1 16, .e2 20 13, .e2 23 30, .e2 35 37]
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )
    )
    (
      .branch 22
        (
          .branch 33
            (
              .branch 2
                (
                  .leaf [.c5 7 14 13 27 26, .e2 4 5, .e2 11 15, .e2 24 31]
                )
                (
                  .branch 31
                    (
                      .leaf [.c5 1 11 15 8 27, .e2 5 4, .e2 14 13, .e2 20 26]
                    )
                    (
                      .leaf [.c5 1 7 8 15 11, .c5 3 4 5 17 13, .e2 14 30, .e2 24 20, .e2 26 27]
                    )
                )
            )
            (
              .branch 27
                (
                  .branch 4
                    (
                      .leaf [.c5 2 12 11 9 20, .e2 7 31, .v1 15, .v1 17, .v1 24]
                    )
                    (
                      .leaf [.c5 2 3 9 5 12, .c5 11 25 17 31 32, .e2 0 15, .e2 7 14, .e2 20 24]
                    )
                )
                (
                  .branch 20
                    (
                      .branch 4
                        (
                          .leaf [.c5 1 7 8 15 11, .e2 17 31, .v1 12, .v1 30, .v1 35]
                        )
                        (
                          .leaf [.c5 0 1 7 8 15, .c5 5 12 11 25 17, .e2 3 31, .e2 14 30, .v1 35]
                        )
                    )
                    (
                      .branch 4
                        (
                          .branch 12
                            (
                              .leaf [.e2 1 7, .e2 9 8, .e2 17 31, .v1 15, .v1 30, .v1 35]
                            )
                            (
                              .branch 24
                                (
                                  .leaf [.e2 7 26, .e2 9 11, .e2 13 17, .e2 2 30, .v1 15, .v1 35]
                                )
                                (
                                  .leaf [.c5 1 2 8 9 11, .e2 13 17, .e2 26 7, .e2 30 31, .v1 15, .v1 35]
                                )
                            )
                        )
                        (
                          .branch 12
                            (
                              .branch 7
                                (
                                  .leaf [.e2 0 15, .e2 3 9, .e2 17 25, .v1 30, .v1 32, .v1 35]
                                )
                                (
                                  .leaf [.c5 3 9 8 32 31, .e2 1 0, .e2 14 30, .e2 15 19, .e2 17 25, .v1 35]
                                )
                            )
                            (
                              .branch 8
                                (
                                  .leaf [.c5 0 1 11 25 26, .c5 3 13 14 30 31, .e2 5 17, .v1 19, .v1 35]
                                )
                                (
                                  .branch 31
                                    (
                                      .leaf [.c5 0 1 11 25 26, .e2 5 9, .e2 13 14, .e2 15 19, .v1 2, .v1 35]
                                    )
                                    (
                                      .branch 11
                                        (
                                          .leaf [.c5 2 3 13 14 30, .e2 0 26, .e2 5 17, .e2 7 19, .v1 24, .v1 35]
                                        )
                                        (
                                          .branch 2
                                            (
                                              .leaf [.c5 0 15 19 7 26, .e2 5 9, .e2 13 14, .e2 24 25, .v1 32, .v1 35]
                                            )
                                            (
                                              .branch 7
                                                (
                                                  .leaf [.c5 3 9 5 17 13, .e2 0 15, .e2 24 25, .v1 30, .v1 32, .v1 35]
                                                )
                                                (
                                                  .leaf [.c5 0 1 24 25 26, .c5 3 9 5 17 13, .e2 14 30, .e2 15 19, .v1 32, .v1 35]
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )
        (
          .branch 27
            (
              .branch 4
                (
                  .branch 24
                    (
                      .leaf [.c5 9 11 15 34 33, .e2 2 17, .e2 6 7, .v1 10, .v1 16]
                    )
                    (
                      .branch 11
                        (
                          .leaf [.e2 6 7, .e2 16 17, .e2 20 2, .e2 33 34, .v1 31, .v1 37]
                        )
                        (
                          .branch 16
                            (
                              .leaf [.e2 6 7, .e2 10 31, .e2 20 2, .e2 33 34, .v1 23, .v1 37]
                            )
                            (
                              .leaf [.c5 2 12 33 9 20, .e2 6 7, .e2 10 31, .e2 15 34, .e2 17 23, .v1 37]
                            )
                        )
                    )
                )
                (
                  .branch 12
                    (
                      .branch 7
                        (
                          .leaf [.e2 3 9, .e2 10 0, .e2 15 34, .e2 17 25, .e2 20 32, .v1 37]
                        )
                        (
                          .leaf [.c5 0 6 25 17 23, .c5 3 9 20 32 31, .e2 10 14, .e2 15 34, .v1 37]
                        )
                    )
                    (
                      .branch 25
                        (
                          .branch 31
                            (
                              .leaf [.c5 5 9 16 15 34, .e2 0 23, .e2 37 2, .e2 20 38, .v1 14]
                            )
                            (
                              .leaf [.c5 0 10 14 7 23, .c5 5 9 16 15 34, .e2 3 2, .e2 37 32, .e2 20 38]
                            )
                        )
                        (
                          .branch 9
                            (
                              .leaf [.c5 0 6 7 14 10, .e2 2 17, .e2 15 34, .e2 23 24, .e2 31 32, .v1 38]
                            )
                            (
                              .branch 17
                                (
                                  .leaf [.c5 0 6 7 14 10, .c5 11 15 34 33 32, .e2 37 24, .e2 20 38, .v1 3]
                                )
                                (
                                  .branch 31
                                    (
                                      .branch 15
                                        (
                                          .leaf [.e2 5 6, .e2 37 2, .e2 20 38, .v1 14, .v1 23, .v1 33]
                                        )
                                        (
                                          .leaf [.c5 0 6 5 34 33, .e2 11 23, .e2 37 2, .e2 20 38, .v1 14, .v1 16]
                                        )
                                    )
                                    (
                                      .branch 0
                                        (
                                          .leaf [.e2 3 2, .e2 5 34, .e2 7 14, .e2 11 32, .e2 37 24, .e2 20 38, .v1 16]
                                        )
                                        (
                                          .branch 32
                                            (
                                              .leaf [.e2 2 3, .e2 10 14, .e2 16 15, .e2 24 23, .e2 7 6, .e2 5 34, .v1 38]
                                            )
                                            (
                                              .leaf [.c5 7 14 10 11 23, .e2 3 2, .e2 6 5, .e2 16 15, .e2 33 34, .e2 37 24, .e2 20 38]
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
            (
              .branch 20
                (
                  .branch 15
                    (
                      .branch 25
                        (
                          .leaf [.e2 1 7, .e2 3 31, .e2 5 12, .e2 10 14, .e2 23 30, .e2 35 37]
                        )
                        (
                          .branch 23
                            (
                              .leaf [.c5 3 4 14 10 31, .e2 6 5, .e2 12 33, .e2 35 37, .v1 1]
                            )
                            (
                              .leaf [.c5 3 4 5 17 31, .e2 1 7, .e2 6 30, .e2 10 14, .e2 12 33, .e2 35 37]
                            )
                        )
                    )
                    (
                      .branch 33
                        (
                          .branch 31
                            (
                              .leaf [.e2 6 5, .e2 4 14, .e2 16 1, .e2 11 23, .v1 8, .v1 37]
                            )
                            (
                              .branch 14
                                (
                                  .leaf [.c5 1 11 23 17 16, .e2 5 6, .v1 3, .v1 8, .v1 37]
                                )
                                (
                                  .branch 16
                                    (
                                      .leaf [.c5 7 8 10 11 23, .e2 3 4, .e2 5 6, .v1 28, .v1 37]
                                    )
                                    (
                                      .leaf [.c5 1 7 8 10 11, .c5 5 6 30 23 17, .e2 3 4, .v1 28, .v1 37]
                                    )
                                )
                            )
                        )
                        (
                          .branch 30
                            (
                              .branch 11
                                (
                                  .leaf [.e2 0 4, .e2 5 17, .e2 7 8, .e2 35 37, .v1 3, .v1 28]
                                )
                                (
                                  .leaf [.c5 0 1 7 8 10, .e2 3 4, .e2 12 5, .e2 17 25, .e2 35 37, .v1 28]
                                )
                            )
                            (
                              .branch 5
                                (
                                  .branch 10
                                    (
                                      .leaf [.e2 16 1, .e2 7 23, .e2 35 37, .v1 3, .v1 25, .v1 28]
                                    )
                                    (
                                      .leaf [.e2 3 31, .e2 8 7, .e2 14 28, .e2 16 1, .e2 0 23, .e2 11 25, .e2 35 37]
                                    )
                                )
                                (
                                  .branch 11
                                    (
                                      .branch 7
                                        (
                                          .leaf [.e2 0 4, .e2 16 17, .e2 35 37, .v1 3, .v1 28, .v1 34]
                                        )
                                        (
                                          .leaf [.c5 3 4 14 28 31, .e2 0 6, .e2 16 17, .e2 35 37, .v1 8, .v1 34]
                                        )
                                    )
                                    (
                                      .branch 31
                                        (
                                          .leaf [.e2 12 16, .e2 14 4, .e2 23 0, .e2 1 34, .e2 6 25, .e2 35 37, .v1 8]
                                        )
                                        (
                                          .branch 7
                                            (
                                              .leaf [.e2 3 4, .e2 0 10, .e2 12 16, .e2 17 25, .e2 35 37, .v1 28, .v1 34]
                                            )
                                            (
                                              .branch 0
                                                (
                                                  .leaf [.e2 12 16, .e2 14 28, .e2 17 25, .e2 35 37, .v1 3, .v1 8, .v1 34]
                                                )
                                                (
                                                  .leaf [.e2 3 4, .e2 6 25, .e2 8 10, .e2 12 16, .e2 1 34, .e2 14 28, .e2 17 23, .e2 35 37]
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
                (
                  .branch 33
                    (
                      .branch 30
                        (
                          .leaf [.c5 1 7 8 10 11, .c5 3 4 5 17 13, .e2 15 28, .e2 24 37, .v1 26]
                        )
                        (
                          .branch 14
                            (
                              .leaf [.c5 1 2 3 31 24, .c5 11 15 16 17 23, .e2 5 6, .e2 8 38, .e2 26 37]
                            )
                            (
                              .branch 1
                                (
                                  .leaf [.c5 3 4 5 6 13, .c5 8 10 31 28 15, .e2 17 23, .e2 26 37, .v1 38]
                                )
                                (
                                  .branch 31
                                    (
                                      .leaf [.e2 16 15, .e2 11 23, .e2 26 37, .e2 2 8, .e2 13 6, .e2 5 4, .v1 38]
                                    )
                                    (
                                      .branch 8
                                        (
                                          .leaf [.c5 3 4 5 6 13, .e2 11 23, .e2 16 17, .e2 26 37, .v1 28]
                                        )
                                        (
                                          .branch 17
                                            (
                                              .leaf [.e2 3 4, .e2 6 7, .e2 10 11, .e2 15 28, .e2 24 37, .v1 26, .v1 38]
                                            )
                                            (
                                              .leaf [.c5 3 4 5 6 13, .c5 7 23 24 37 26, .e2 2 28, .e2 10 11, .e2 15 16, .v1 38]
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    )
                    (
                      .branch 7
                        (
                          .branch 5
                            (
                              .leaf [.c5 2 28 15 16 30, .c5 11 25 24 37 32, .e2 0 10, .e2 3 13, .e2 35 38]
                            )
                            (
                              .branch 37
                                (
                                  .branch 15
                                    (
                                      .leaf [.e2 3 4, .e2 12 38, .e2 17 25, .v1 10, .v1 30]
                                    )
                                    (
                                      .leaf [.c5 0 4 25 11 10, .e2 3 21, .e2 17 16, .e2 12 38, .e2 30 34, .v1 28]
                                    )
                                )
                                (
                                  .branch 12
                                    (
                                      .branch 15
                                        (
                                          .leaf [.e2 9 3, .e2 17 25, .e2 4 32, .v1 10, .v1 30, .v1 35]
                                        )
                                        (
                                          .leaf [.e2 10 0, .e2 17 25, .e2 21 3, .e2 4 32, .e2 9 28, .e2 30 34, .v1 35]
                                        )
                                    )
                                    (
                                      .branch 30
                                        (
                                          .branch 32
                                            (
                                              .leaf [.c5 3 9 28 15 21, .e2 0 10, .e2 13 17, .e2 24 25, .v1 35]
                                            )
                                            (
                                              .leaf [.c5 0 4 3 21 15, .e2 10 11, .e2 9 28, .e2 13 17, .e2 24 25, .v1 35]
                                            )
                                        )
                                        (
                                          .branch 11
                                            (
                                              .leaf [.e2 0 4, .e2 16 17, .e2 21 3, .e2 2 28, .e2 13 34, .e2 35 38, .v1 24]
                                            )
                                            (
                                              .branch 3
                                                (
                                                  .leaf [.e2 10 0, .e2 24 25, .e2 17 16, .e2 28 15, .e2 35 38, .v1 32, .v1 34]
                                                )
                                                (
                                                  .leaf [.c5 2 17 16 9 28, .e2 10 0, .e2 13 34, .e2 15 21, .e2 24 25, .e2 32 4, .e2 35 38]
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                        )
                        (
                          .branch 30
                            (
                              .branch 37
                                (
                                  .branch 0
                                    (
                                      .leaf [.c5 5 12 11 25 17, .e2 3 21, .v1 8, .v1 19, .v1 28]
                                    )
                                    (
                                      .leaf [.c5 3 4 19 15 21, .c5 5 12 11 25 17, .e2 8 10, .v1 1, .v1 28]
                                    )
                                )
                                (
                                  .branch 4
                                    (
                                      .branch 11
                                        (
                                          .leaf [.e2 8 24, .e2 13 17, .v1 21, .v1 26, .v1 28, .v1 35]
                                        )
                                        (
                                          .leaf [.e2 1 24, .e2 10 8, .e2 9 28, .e2 15 21, .e2 17 13, .e2 12 26, .v1 35]
                                        )
                                    )
                                    (
                                      .branch 9
                                        (
                                          .branch 26
                                            (
                                              .leaf [.e2 1 24, .e2 10 19, .e2 13 17, .e2 15 21, .v1 32, .v1 35]
                                            )
                                            (
                                              .leaf [.c5 12 13 17 25 24, .e2 1 0, .e2 10 19, .e2 15 21, .v1 32, .v1 35]
                                            )
                                        )
                                        (
                                          .branch 12
                                            (
                                              .leaf [.e2 1 0, .e2 3 21, .e2 17 25, .e2 28 15, .e2 19 10, .e2 8 32, .v1 35]
                                            )
                                            (
                                              .branch 24
                                                (
                                                  .leaf [.c5 3 13 17 5 21, .e2 26 0, .e2 28 15, .e2 19 10, .e2 11 32, .v1 35]
                                                )
                                                (
                                                  .leaf [.c5 0 1 11 25 26, .c5 3 13 17 5 21, .e2 28 15, .e2 19 10, .e2 8 32, .v1 35]
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                            (
                              .branch 12
                                (
                                  .branch 4
                                    (
                                      .leaf [.c5 8 9 28 31 10, .e2 1 34, .e2 15 21, .e2 17 23, .e2 35 37, .v1 6]
                                    )
                                    (
                                      .branch 31
                                        (
                                          .leaf [.e2 14 21, .e2 19 15, .e2 8 9, .e2 23 0, .e2 1 34, .e2 6 25, .e2 35 37]
                                        )
                                        (
                                          .branch 15
                                            (
                                              .leaf [.e2 3 9, .e2 6 25, .e2 10 14, .e2 17 23, .e2 32 37, .v1 1, .v1 35]
                                            )
                                            (
                                              .leaf [.c5 0 6 25 17 23, .c5 3 9 28 14 21, .e2 1 34, .e2 19 10, .e2 8 32, .e2 35 37]
                                            )
                                        )
                                    )
                                )
                                (
                                  .branch 15
                                    (
                                      .branch 4
                                        (
                                          .leaf [.c5 1 2 17 23 24, .e2 6 13, .e2 9 37, .e2 10 31, .v1 26, .v1 35]
                                        )
                                        (
                                          .branch 31
                                            (
                                              .leaf [.c5 5 6 13 37 9, .e2 1 2, .e2 25 26, .e2 35 38, .v1 14, .v1 23]
                                            )
                                            (
                                              .leaf [.c5 1 2 17 23 24, .c5 3 9 5 6 13, .e2 10 14, .e2 25 26, .e2 32 37, .e2 35 38]
                                            )
                                        )
                                    )
                                    (
                                      .branch 17
                                        (
                                          .branch 10
                                            (
                                              .leaf [.c5 1 24 37 26 34, .e2 21 3, .e2 9 28, .e2 32 4, .e2 35 38, .v1 6]
                                            )
                                            (
                                              .branch 37
                                                (
                                                  .leaf [.e2 6 0, .e2 8 38, .e2 11 1, .e2 19 4, .e2 3 21, .e2 14 28, .v1 34]
                                                )
                                                (
                                                  .branch 32
                                                    (
                                                      .leaf [.c5 3 9 28 14 21, .e2 6 0, .e2 24 1, .e2 26 34, .e2 35 38, .v1 19]
                                                    )
                                                    (
                                                      .leaf [.c5 1 11 9 8 24, .e2 6 0, .e2 19 4, .e2 3 21, .e2 14 28, .e2 26 34, .e2 35 38]
                                                    )
                                                )
                                            )
                                        )
                                        (
                                          .branch 9
                                            (
                                              .branch 4
                                                (
                                                  .leaf [.e2 2 1, .e2 6 13, .e2 10 31, .e2 23 24, .e2 26 34, .v1 21, .v1 35]
                                                )
                                                (
                                                  .branch 0
                                                    (
                                                      .leaf [.e2 21 14, .e2 13 34, .e2 25 24, .e2 31 32, .e2 35 38, .v1 2, .v1 19]
                                                    )
                                                    (
                                                      .branch 24
                                                        (
                                                          .leaf [.e2 6 13, .e2 19 10, .e2 14 21, .e2 26 34, .e2 35 38, .v1 2, .v1 32]
                                                        )
                                                        (
                                                          .leaf [.c5 6 13 34 26 25, .e2 1 2, .e2 19 10, .e2 14 21, .e2 31 32, .e2 35 38, .v1 23]
                                                        )
                                                    )
                                                )
                                            )
                                            (
                                              .branch 4
                                                (
                                                  .branch 37
                                                    (
                                                      .leaf [.e2 8 10, .e2 16 1, .e2 11 23, .e2 28 31, .v1 6, .v1 21, .v1 34]
                                                    )
                                                    (
                                                      .branch 1
                                                        (
                                                          .leaf [.e2 6 13, .e2 8 10, .e2 28 31, .v1 21, .v1 23, .v1 26, .v1 35]
                                                        )
                                                        (
                                                          .branch 31
                                                            (
                                                              .leaf [.e2 2 8, .e2 6 13, .e2 11 23, .e2 26 34, .v1 16, .v1 21, .v1 35]
                                                            )
                                                            (
                                                              .leaf [.c5 8 10 11 23 24, .e2 2 28, .e2 6 13, .e2 26 34, .v1 16, .v1 21, .v1 35]
                                                            )
                                                        )
                                                    )
                                                )
                                                (
                                                  .branch 13
                                                    (
                                                      .branch 24
                                                        (
                                                          .leaf [.e2 2 28, .e2 5 21, .e2 19 10, .e2 0 26, .e2 11 32, .e2 35 38, .v1 16]
                                                        )
                                                        (
                                                          .branch 10
                                                            (
                                                              .leaf [.e2 5 21, .e2 16 1, .e2 2 28, .e2 25 26, .e2 35 38, .v1 23, .v1 32]
                                                            )
                                                            (
                                                              .branch 11
                                                                (
                                                                  .leaf [.e2 0 26, .e2 5 21, .e2 31 28, .e2 2 8, .e2 35 38, .v1 16, .v1 19]
                                                                )
                                                                (
                                                                  .leaf [.c5 2 8 32 31 28, .e2 5 21, .e2 16 1, .e2 23 0, .e2 25 26, .e2 35 38, .v1 19]
                                                                )
                                                            )
                                                        )
                                                    )
                                                    (
                                                      .branch 24
                                                        (
                                                          .leaf [.c5 0 6 5 34 26, .c5 2 3 21 14 28, .e2 19 10, .e2 11 32, .e2 35 38, .v1 16]
                                                        )
                                                        (
                                                          .branch 11
                                                            (
                                                              .branch 2
                                                                (
                                                                  .leaf [.c5 0 6 5 34 26, .e2 14 21, .e2 35 38, .v1 16, .v1 19, .v1 31]
                                                                )
                                                                (
                                                                  .leaf [.c5 0 6 5 34 26, .c5 3 21 14 28 31, .e2 8 38, .e2 35 37, .v1 16, .v1 19]
                                                                )
                                                            )
                                                            (
                                                              .branch 2
                                                                (
                                                                  .branch 0
                                                                    (
                                                                      .leaf [.e2 14 21, .e2 5 34, .e2 31 32, .e2 35 38, .v1 16, .v1 19, .v1 25]
                                                                    )
                                                                    (
                                                                      .leaf [.c5 5 6 25 26 34, .e2 19 10, .e2 14 21, .e2 31 32, .e2 35 38, .v1 16, .v1 23]
                                                                    )
                                                                )
                                                                (
                                                                  .branch 10
                                                                    (
                                                                      .leaf [.c5 5 6 25 26 34, .e2 1 16, .e2 3 21, .e2 32 37, .e2 35 38, .v1 23, .v1 28]
                                                                    )
                                                                    (
                                                                      .branch 0
                                                                        (
                                                                          .leaf [.c5 3 21 14 28 31, .c5 8 32 37 35 38, .e2 5 34, .v1 16, .v1 19, .v1 25]
                                                                        )
                                                                        (
                                                                          .leaf [.c5 3 21 14 28 31, .c5 5 6 25 26 34, .c5 8 32 37 35 38, .e2 1 16, .v1 19, .v1 23]
                                                                        )
                                                                    )
                                                                )
                                                            )
                                                        )
                                                    )
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )
    )

def e151_rem_0 : List Nat := [0, 1, 2, 4, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 26, 27, 30, 31, 33, 34, 36, 37, 38]
def e151_rem_1 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38]
def e151_rem_00 : List Nat := [0, 2, 4, 6, 7, 8, 9, 11, 12, 14, 17, 18, 19, 20, 21, 24, 27, 31, 37, 38]
def e151_rem_01 : List Nat := [0, 1, 2, 4, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 26, 27, 30, 31, 33, 36, 37, 38]
def e151_rem_10 : List Nat := [0, 1, 2, 3, 5, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 24, 25, 26, 27, 30, 31, 32, 33, 37, 38]
def e151_rem_11 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 37, 38]

lemma e151_ok_00 : e151_checkCert e151_cert_00 e151_rem_00 8 = true := by decide
lemma e151_ok_01 : e151_checkCert e151_cert_01 e151_rem_01 9 = true := by decide
lemma e151_ok_10 : e151_checkCert e151_cert_10 e151_rem_10 9 = true := by decide
lemma e151_ok_11 : e151_checkCert e151_cert_11 e151_rem_11 10 = true := by decide

lemma e151_rem_0_eq :
    (List.range 39).filter (fun x => x != 29 && !e151_adj 29 x) = e151_rem_0 := by decide

lemma e151_rem_1_eq :
    (List.range 39).filter (fun x => x != 29) = e151_rem_1 := by decide

lemma e151_rem_00_eq :
    e151_rem_0.filter (fun x => x != 34 && !e151_adj 34 x) = e151_rem_00 := by decide

lemma e151_rem_01_eq :
    e151_rem_0.filter (fun x => x != 34) = e151_rem_01 := by decide

lemma e151_rem_10_eq :
    e151_rem_1.filter (fun x => x != 36 && !e151_adj 36 x) = e151_rem_10 := by decide

lemma e151_rem_11_eq :
    e151_rem_1.filter (fun x => x != 36) = e151_rem_11 := by decide

def e151_cert : E151Cert :=
  .branch 29
    (.branch 34 e151_cert_00 e151_cert_01)
    (.branch 36 e151_cert_10 e151_cert_11)

lemma e151_cert_ok : e151_checkCert e151_cert (List.range 39) 10 = true := by
  dsimp only [e151_cert, e151_checkCert]
  rw [e151_rem_0_eq, e151_rem_1_eq, e151_rem_00_eq, e151_rem_01_eq, e151_rem_10_eq, e151_rem_11_eq]
  change (if (10 == 0) = true then false else
    Nat.ble (29 + 1) 39 &&
    (if (9 == 0) = true then false else
      Nat.ble (34 + 1) 39 &&
      e151_checkCert e151_cert_00 e151_rem_00 8 &&
      e151_checkCert e151_cert_01 e151_rem_01 9) &&
    (if (10 == 0) = true then false else
      Nat.ble (36 + 1) 39 &&
      e151_checkCert e151_cert_10 e151_rem_10 9 &&
      e151_checkCert e151_cert_11 e151_rem_11 10)) = true
  rw [e151_ok_00, e151_ok_01, e151_ok_10, e151_ok_11]
  decide

lemma e151_graph_no_indep10 : ∀ s : Finset (Fin 39), ¬ e151_graph.IsNIndepSet 10 s := by
  intro s hs
  exact e151_checkCert_sound e151_cert (List.range 39) 10 e151_cert_ok s hs.isIndepSet
    (fun x _ => List.mem_range.mpr x.2) hs.card_eq.ge

theorem exooBound {m : ℕ} (hle : m ≤ 39) : Erdos151.H m ≤ 9 := by
  by_contra! h
  let F : SimpleGraph (Fin m) := e151_graph.comap (Fin.castLE hle)
  have hF_tri : F.CliqueFree 3 := by
    intro t ht
    apply e151_graph_triFree (t.image (Fin.castLE hle))
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
      have hab : a ≠ b := fun h => huv (by rw [h])
      exact ht.isClique ha hb hab
    · rw [Finset.card_image_of_injective _ (Fin.castLE_injective hle), ht.card_eq]
  obtain ⟨s, hs⟩ := OMA.R_Erdos151_erdos_151_R3.H_attained F hF_tri
  obtain ⟨t,ht,htc⟩ := Finset.exists_subset_card_eq (show 10 ≤ s.card by rw [hs.card_eq]; omega)
  apply e151_graph_no_indep10 (t.image (Fin.castLE hle))
  refine ⟨?_, ?_⟩
  · intro u hu v hv huv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    have hab : a ≠ b := fun h => huv (by rw [h])
    exact hs.isIndepSet (ht ha) (ht hb) hab
  · rw [Finset.card_image_of_injective _ (Fin.castLE_injective hle), htc]

end UpstreamExoo

namespace E151Bounded

open SimpleGraph Finset
open scoped Classical

section Counting
variable {n h : ℕ} (G : SimpleGraph (Fin n))

noncomputable def N (u : Fin n) := univ.filter (G.Adj u)
noncomputable def c (u y : Fin n) := ((N G u).filter (G.Adj y)).card

lemma memN {u y : Fin n} : y ∈ N G u ↔ G.Adj u y := by simp [N]

lemma csum (u : Fin n) (S : Finset (Fin n)) :
    ∑ y ∈ S, c G u y = ∑ x ∈ N G u, (S.filter (G.Adj x)).card := by
  have eq (x : Fin n) (T : Finset (Fin n)) :
      (T.filter (G.Adj x)).card = ∑ z ∈ T, if G.Adj x z then 1 else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  simp only [c, eq]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [G.adj_comm]

/-- For any set A of neighbours of u, at most h-d+|A|-1 neighbours
of v outside N(u) have all their common neighbours with u inside A.
Only the part of A outside N(v) actually has to be charged. -/
lemma charge (cover : ∀ (u v : Fin n) (C : Finset (Fin n)),
      (∀ x y, G.Adj u x → ¬ G.Adj v x → G.Adj v y → ¬ G.Adj u y →
        G.Adj x y → x ∈ C ∨ y ∈ C) →
      (univ.filter fun x => (G.Adj u x ∨ G.Adj v x) ∧ x ∉ C).card < h)
    (u v : Fin n) (A W : Finset (Fin n)) (ha : A ⊆ N G u)
    (hw : ∀ y ∈ W, ¬ G.Adj u y ∧ G.Adj v y ∧
      ∀ x, G.Adj u x → ¬ G.Adj v x → G.Adj x y → x ∈ A) :
    (N G u).card + W.card < h + A.card := by
  let C := (univ.filter fun y => ¬ G.Adj u y ∧ y ∉ W) ∪ A
  have hc := cover u v C (by
    intro x y hx hx' hy hy' he
    by_cases h : y ∈ W
    · exact Or.inl (mem_union_right _ ((hw y h).2.2 x hx hx' he))
    · exact Or.inr (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hy',h⟩)))
  have hdis : Disjoint (N G u) W :=
    disjoint_left.mpr fun _ hn hw' => (hw _ hw').1 ((memN G).mp hn)
  have cnt : ((N G u \ A) ∪ W).card < h := by
    refine lt_of_le_of_lt (card_le_card ?_) hc
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨hx,he⟩ := mem_sdiff.mp hx
      have hj := (memN G).mp hx
      refine ⟨.inl hj,fun hh => ?_⟩
      exact (mem_filter.mp ((mem_union.mp hh).resolve_right he)).2.1 hj
    · have he : x ∉ A := fun hx' => disjoint_left.mp hdis (ha hx') hx
      refine ⟨.inr (hw x hx).2.1,fun hh => ?_⟩
      exact (mem_filter.mp ((mem_union.mp hh).resolve_right he)).2.2 hx
  rw [card_union_of_disjoint (Disjoint.mono_left sdiff_subset hdis),
    card_sdiff_of_subset ha] at cnt
  have := card_le_card ha
  omega

noncomputable def singles (u : Fin n) :=
  univ.filter fun y => y ≠ u ∧ ¬ G.Adj u y ∧ c G u y = 1

lemma single_bound (cover : ∀ (u v : Fin n) (C : Finset (Fin n)),
      (∀ x y, G.Adj u x → ¬ G.Adj v x → G.Adj v y → ¬ G.Adj u y →
        G.Adj x y → x ∈ C ∨ y ∈ C) →
      (univ.filter fun x => (G.Adj u x ∨ G.Adj v x) ∧ x ∉ C).card < h)
    (u : Fin n) : (singles G u).card ≤ (N G u).card * (h - (N G u).card) := by
  have he : (singles G u).card = ∑ y ∈ singles G u, c G u y := by
    symm
    simpa using (sum_congr (s₁ := singles G u) (s₂ := singles G u) (f := c G u)
      (g := fun _ => 1) rfl (fun y hy => (mem_filter.mp hy).2.2.2))
  rw [he, csum]
  refine (sum_le_sum (g := fun _ => h - (N G u).card) ?_).trans_eq (by simp)
  intro x hx
  let W := (singles G u).filter (G.Adj x)
  have hb := charge G cover u x {x} W (singleton_subset_iff.mpr hx) (by
    intro y hy
    obtain ⟨hs,hxy⟩ := mem_filter.mp hy
    obtain ⟨_,_,hn,hc⟩ := mem_filter.mp hs
    refine ⟨hn,hxy,?_⟩
    intro z hz _ hzy
    obtain ⟨w,hw⟩ := Finset.card_eq_one.mp hc
    have h1 : x ∈ (N G u).filter (G.Adj y) := mem_filter.mpr ⟨hx,hxy.symm⟩
    have h2 : z ∈ (N G u).filter (G.Adj y) := mem_filter.mpr ⟨(memN G).mpr hz,hzy.symm⟩
    rw [hw,mem_singleton] at h1 h2
    exact mem_singleton.mpr (h2.trans h1.symm))
  rw [card_singleton] at hb
  change W.card ≤ _
  omega

noncomputable def outer (u : Fin n) := univ.filter (fun y => y ≠ u ∧ ¬ G.Adj u y)

lemma reach (diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w)
    (u : Fin n) : 2*n + (∑ y ∈ N G u, c G u y) +
      (∑ y ∈ outer G u, (c G u y - 2)) + (N G u).card ≤
      (∑ y, c G u y) + 2 + 2*(N G u).card + (singles G u).card := by
  have ht (y : Fin n) :
      2 + (if y ∈ N G u then c G u y else 0) +
        (if y ∈ outer G u then c G u y - 2 else 0) +
        (if y = u then (N G u).card else 0) ≤
      c G u y + (if y = u then 2 else 0) + (if y ∈ N G u then 2 else 0) +
        (if y ∈ singles G u then 1 else 0) := by
    by_cases hy : y = u
    · subst y
      have hc : c G u u = (N G u).card := by
        unfold c
        rw [filter_true_of_mem (fun _ hj => (memN G).mp hj)]
      simp [outer,singles,memN,hc,Nat.add_comm]
    by_cases h : G.Adj u y
    · simp [outer, singles, memN, h, hy, Nat.add_comm]
    obtain ⟨w,hw,hw'⟩ := diam u y (Ne.symm hy) h
    have hp : 0 < c G u y := card_pos.mpr
      ⟨w,mem_filter.mpr ⟨(memN G).mpr hw,hw'⟩⟩
    simp [outer,singles,memN,hy,h]
    split <;> omega
  have hs := sum_le_sum (s := univ) (fun y _ => ht y)
  simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, card_univ,
    Fintype.card_fin, filter_mem_eq_inter, univ_inter, mul_one] at hs
  have he : (univ.filter fun y : Fin n => y = u) = {u} := by ext; simp
  simpa [he,Nat.mul_comm 2] using hs

/-- Shortfalls in neighbouring degrees, links at u and coincidences
beyond the second at distance two all use up the same budget. -/
lemma budget (cover : ∀ (u v : Fin n) (C : Finset (Fin n)),
      (∀ x y, G.Adj u x → ¬ G.Adj v x → G.Adj v y → ¬ G.Adj u y →
        G.Adj x y → x ∈ C ∨ y ∈ C) →
      (univ.filter fun x => (G.Adj u x ∨ G.Adj v x) ∧ x ∉ C).card < h)
    (diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w)
    (deg : ∀ v, (N G v).card < h) (u : Fin n) :
    2*n + (N G u).card^2 + (∑ y ∈ N G u, c G u y) +
      (∑ y ∈ outer G u, (c G u y - 2)) +
      (∑ x ∈ N G u, (h-1-(N G x).card)) ≤ 2+2*h*(N G u).card := by
  have hreach := reach G diam u
  rw [csum G u univ] at hreach
  have hdeg : (∑ x ∈ N G u, (univ.filter (G.Adj x)).card) +
      ∑ x ∈ N G u, (h-1-(N G x).card) = (N G u).card*(h-1) := by
    rw [← sum_add_distrib]
    trans ∑ _x ∈ N G u, (h-1)
    · apply sum_congr rfl
      intro x _
      change (N G x).card + (h-1-(N G x).card) = h-1
      have := deg x
      omega
    · simp
  have hs := single_bound G cover u
  have hd := deg u
  rw [Nat.mul_sub, Nat.mul_one] at hdeg
  rw [Nat.mul_sub] at hs
  have hdm := Nat.mul_le_mul_left (N G u).card hd.le
  have hdm' := Nat.mul_le_mul_left (N G u).card (show 1 ≤ h by omega)
  rw [Nat.mul_one] at hdm'
  rw [pow_two, mul_assoc 2 h, mul_comm h (N G u).card]
  omega

/-- In an obstructed link there are at least eight nonisolated vertices.
The excess of at least two above degree two contributes at least three
to the sum beyond the first neighbour of each nonisolated vertex. -/
lemma eleven (u : Fin n) (U : Finset (Fin n))
    (h8 : 8 ≤ ((U.filter (G.Adj u)).filter fun x =>
      ∃ y ∈ U.filter (G.Adj u), G.Adj x y).card)
    (hex : 2 ≤ ∑ x ∈ U.filter (G.Adj u),
      (((U.filter (G.Adj u)).filter (G.Adj x)).card - 2)) :
    11 ≤ ∑ x ∈ N G u, c G u x := by
  classical
  let S := U.filter (G.Adj u)
  let f := fun x => (S.filter (G.Adj x)).card
  have hp : 8 ≤ (S.filter fun x => 0 < f x).card := by
    refine h8.trans (card_le_card ?_)
    intro x hx
    obtain ⟨hx,y,hy,hadj⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,hadj⟩⟩⟩
  have large : ∃ x ∈ S, 2 < f x := by
    by_contra! ht
    have hz : (∑ x ∈ S, (f x - 2)) = 0 :=
      sum_eq_zero (fun x hx => Nat.sub_eq_zero_of_le (ht x hx))
    change 2 ≤ ∑ x ∈ S, (f x - 2) at hex
    omega
  obtain ⟨x,hx,ht⟩ := large
  have hs : (∑ y ∈ S, ((if 0 < f y then 1 else 0) + (f y - 2))) <
      ∑ y ∈ S, f y := by
    refine Finset.sum_lt_sum (fun y _ => ?_) ⟨x,hx,?_⟩ <;> split <;> omega
  rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one] at hs
  change 2 ≤ ∑ x ∈ S, (f x - 2) at hex
  have hsub : S ⊆ N G u := filter_subset_filter _ (subset_univ _)
  have step : (∑ y ∈ S, f y) ≤ ∑ y ∈ N G u, c G u y := by
    refine (sum_le_sum (g := c G u) (fun y _ => ?_)).trans
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _))
    exact card_le_card (filter_subset_filter _ hsub)
  omega

end Counting

namespace R35

-- Source: J. G. Kalbfleisch (1966), circulant C_35(1,7,11,16).
-- See J. Goedgebeur, Generation Algorithms for Mathematical and Chemical
-- Problems, Figure 5.5 and the preceding text:
-- https://people.cs.kuleuven.be/~jan.goedgebeur/Thesis_Jan_Goedgebeur.pdf#page=181
-- The mask has bits 1, 7, 11, 16, 19, 24, 28, 34 set.
private def edge (x y : ℕ) : Bool :=
  Nat.testBit 17465673858 (x - y + (y - x))

/-- To exclude k pairwise compatible candidates, either skip the head
or select it and retain only candidates compatible with it. -/
private def check (keep : ℕ → ℕ → Bool) : ℕ → ℕ → List ℕ → Bool
  | 0, k, xs => decide (xs.length < k)
  | _+1, k, [] => decide (0 < k)
  | n+1, k, x::xs =>
    if xs.length < k - 1 then true
    else check keep n k xs && check keep n (k-1) (xs.filter (keep x))

private theorem triangles : check edge 35 3 (List.range 35) = true := by decide +kernel

set_option maxHeartbeats 3800000 in
private theorem independent : check (fun x y => !edge x y) 35 9 (List.range 35) = true := by
  decide +kernel

/-- Soundness of the finite search. Its fuel can be arbitrary; when it is
exhausted only a strict bound on the number of candidates is accepted. -/
private theorem sound {keep : ℕ → ℕ → Bool} {n k : ℕ} {xs : List ℕ}
    (ok : check keep n k xs = true) (s : Finset ℕ)
    (sub : ∀ x ∈ s, x ∈ xs)
    (pair : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → keep x y = true) :
    s.card < k := by
  have size {ys : List ℕ} {t : Finset ℕ} (inc : ∀ x ∈ t, x ∈ ys) : t.card ≤ ys.length :=
    (Finset.card_le_card (show t ⊆ ys.toFinset from
      fun x h => List.mem_toFinset.mpr (inc x h))).trans (List.toFinset_card_le ys)
  induction n generalizing k xs s with
  | zero =>
    rw [check, decide_eq_true_eq] at ok
    exact (size sub).trans_lt ok
  | succ n ih =>
    have hsize := size sub
    cases xs with
    | nil =>
      rw [check, decide_eq_true_eq] at ok
      simp only [List.length_nil] at hsize
      omega
    | cons x xs =>
      rw [check] at ok
      simp only [List.length_cons] at hsize
      split at ok
      · omega
      obtain ⟨no,yes⟩ := Bool.and_eq_true_iff.mp ok
      have tail (y : ℕ) (hy : y ∈ s) (hne : y ≠ x) : y ∈ xs :=
        (List.mem_cons.mp (sub y hy)).resolve_left hne
      by_cases hx : x ∈ s
      · have sub' : ∀ y ∈ s.erase x, y ∈ xs.filter (keep x) := by
          intro y hy
          obtain ⟨hyx,hys⟩ := Finset.mem_erase.mp hy
          exact List.mem_filter.mpr ⟨tail y hys hyx,pair x hx y hys hyx.symm⟩
        have pair' : ∀ y ∈ s.erase x, ∀ z ∈ s.erase x, y ≠ z → keep y z = true :=
          fun y hy z hz => pair y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz)
        have h' := ih yes (s.erase x) sub' pair'
        rw [Finset.card_erase_of_mem hx] at h'
        omega
      · exact ih no s (fun y hy => tail y hy (by rintro rfl; exact hx hy)) pair

/-- Apply the checked bound to any initial segment of the 35 vertices. -/
private theorem on_fin {n k : ℕ} {keep : ℕ → ℕ → Bool}
    (hn : n ≤ 35) (ok : check keep 35 k (List.range 35) = true)
    (s : Finset (Fin n))
    (pair : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → keep x.val y.val = true) :
    s.card < k := by
  let e : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  have h : (s.map e).card < k := by
    apply sound ok
    · intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
      exact List.mem_range.mpr (i.isLt.trans_le hn)
    · intro x hx y hy hne
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
      exact pair i hi j hj (fun h => hne (congrArg e h))
  rwa [Finset.card_map] at h

/-- The lower-bound half of R(3,9) = 36, restricted to the threshold H(n) = 9. -/
theorem low {n : ℕ} (h : Erdos151.H n = 9) : 36 ≤ n := by
  by_contra! hn
  have hle : n ≤ 35 := by omega
  let G : SimpleGraph (Fin n) :=
    { Adj := fun x y => edge x.val y.val = true
      symm := ⟨by
        intro x y hxy
        change edge x.val y.val = true at hxy
        unfold edge at hxy ⊢
        rwa [Nat.add_comm]⟩
      loopless := ⟨by
        intro x
        unfold edge
        rw [Nat.sub_self]
        decide⟩ }
  have free : G.CliqueFree 3 := by
    intro s hs
    have lt := on_fin hle triangles s
      (fun _ hx _ hy hne => hs.isClique hx hy hne)
    exact lt.ne hs.card_eq
  obtain ⟨s,hs⟩ := OMA.R_Erdos151_erdos_151_R3.H_attained G free
  have lt : s.card < 9 := by
    apply on_fin hle independent
    intro x hx y hy hne
    have hno : ¬ edge x.val y.val = true := hs.isIndepSet hx hy hne
    simp [hno]
  exact lt.ne (hs.card_eq.trans h)

end R35
end E151Bounded

namespace E151Bounded

open SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open scoped Classical

/-- Unconditional for all graph orders with the Ramsey parameter at most nine. -/
theorem at_most_nine {n : ℕ} (hs : Erdos151.H n ≤ 9) (original : SimpleGraph (Fin n)) :
    original.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  obtain ⟨G, _, _, keeps, diam⟩ := saturate_triangles original
  apply (transversal_mono_cliques original G keeps).trans
  by_contra fail
  have deg (u : Fin n) : (N G u).card < Erdos151.H n :=
    lt_of_not_ge (fun h => fail (neighborhood_bound G u h))
  have no : ¬ ∃ F : SimpleGraph (Fin n), F.CliqueFree 3 ∧
      ∀ q, G.IsBigMaximalClique q → ∃ x ∈ q, ∃ y ∈ q, F.Adj x y := by
    rintro ⟨F,tf,hit⟩
    exact fail (bound_of_hitting G F tf hit)
  obtain ⟨U,hu,hcore⟩ := bad_core sevenExtension G no
  obtain ⟨u,hum⟩ := hu
  obtain ⟨h8,R,sub,_,blocked⟩ := hcore u hum
  have hex := link_excess_of_obstruction G R (U.filter (G.Adj u)) sub blocked
  have hel := eleven G u U h8 hex
  have hd := deg u
  have hlo : 8 ≤ (N G u).card :=
    h8.trans (card_le_card ((filter_subset _ _).trans (filter_subset_filter _ (subset_univ _))))
  have h9 : Erdos151.H n = 9 := by omega
  have hn := R35.low h9
  have hd8 : (N G u).card = 8 := by omega
  have hb := budget G (h := Erdos151.H n) (by
    intro x y C cover
    by_contra! large
    exact fail ((union_of_two_neighbors G x y C cover).trans (Nat.sub_le_sub_left large _)))
    diam deg u
  rw [h9, hd8] at hb
  omega

/-- The exact Erdős 151 bound for every graph on at most 39 vertices. -/
theorem through39 {n : ℕ} (hn : n ≤ 39) (G : SimpleGraph (Fin n)) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n :=
  at_most_nine (exooBound hn) G

end E151Bounded
#print axioms E151Bounded.at_most_nine
#print axioms E151Bounded.through39

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/70febc63acb9d6fec0bc945b71cd77940e29acf2/proofs/Erdos151.erdos_151.R3.H4.R1.H3.lean
-- Adapted to prove the bound directly.
-- Builds on proofs/Erdos151.erdos_151.R1.H1.R1.H1.lean (lefttosolve main).
-- Originality note: the 46-vertex witness array and the branch-and-bound certificate below are
-- taken, with credit, from that merged chain and from the assembly
-- proofs/Erdos151.erdos_151.lean; the step statement and its assembly are new.

/-!
# Erdős Problem 151, step `R3.H4.R1.H3`: `Erdos151.H m = 11 -> 47 <= m`

`Erdos151.H n` is the largest `k` such that every triangle-free graph on `n` vertices contains an
independent set of size `k`.  Exoo's 46-vertex triangle-free graph (`r3.11.46`) has independence
number at most 10, so `Erdos151.H 46 <= 10`; every triangle-free graph on `m <= 46` vertices embeds
in it by adding isolated vertices, hence `Erdos151.H m <= 10` and `Erdos151.H m = 11` forces
`47 <= m`.

The 46-vertex witness (zero off-diagonal entries of Exoo's colouring, in bit-mask form) and the
branch-and-bound independent-set certificate are taken from the assembly file
`proofs/Erdos151.erdos_151.lean` (which in turn assembles the merged reductions); the reduction
chain module `R_Erdos151_erdos_151_R3` supplies `H_attained`. Credit: step reduction
`Erdos151.erdos_151.R3.H4.R1` (same-problem source path), witness machinery and assembly:
`proofs/Erdos151.erdos_151.lean` (same-problem source path).
-/

namespace E151Witness46

open SimpleGraph

/-! ## A branch-and-bound certificate for "no independent set larger than cap". -/

namespace Cert

/-- Branch on whether an independent set contains the first candidate. -/
def bounded {V : Type*} (adj : V → V → Bool) : ℕ → ℕ → List V → Bool
  | 0, cap, xs => decide (xs.length ≤ cap)
  | fuel + 1, cap, xs =>
    if xs.length ≤ cap then true else
      match cap, xs with
      | k + 1, a :: tail =>
        bounded adj fuel (k + 1) tail && bounded adj fuel k (tail.filter fun b => !adj a b)
      | _, _ => false

theorem bounded_sound {V : Type*} [DecidableEq V] (adj : V → V → Bool)
    (fuel cap : ℕ) (xs : List V) (s : Finset V) (checked : bounded adj fuel cap xs = true)
    (mem : ∀ x ∈ s, x ∈ xs) (ind : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → adj x y = false) :
    s.card ≤ cap := by
  have size_bound {t : Finset V} {ys : List V} (incl : ∀ x ∈ t, x ∈ ys) : t.card ≤ ys.length := by
    refine (Finset.card_le_card (show t ⊆ ys.toFinset from ?_)).trans ys.toFinset_card_le
    exact fun x hx => List.mem_toFinset.mpr (incl x hx)
  induction fuel generalizing cap xs s with
  | zero => exact (size_bound mem).trans (by simpa [bounded] using checked)
  | succ fuel ih =>
    by_cases short : xs.length ≤ cap
    · exact (size_bound mem).trans short
    cases xs with
    | nil => simp at short
    | cons a tail =>
      cases cap with
      | zero => simp [bounded] at checked
      | succ k =>
        have both : bounded adj fuel (k+1) tail = true ∧
            bounded adj fuel k (tail.filter fun b => !adj a b) = true := by
          have long : ¬ tail.length ≤ k := by simpa using short
          simpa [bounded, long] using checked
        by_cases ha : a ∈ s
        · have hsmall : (s.erase a).card ≤ k := by
            apply ih k _ (s.erase a) both.2
            · intro x hx
              obtain ⟨hxa, hs⟩ := Finset.mem_erase.mp hx
              apply List.mem_filter.mpr
              exact ⟨(List.mem_cons.mp (mem x hs)).resolve_left hxa, by simp [ind a ha x hs hxa.symm]⟩
            · intro x hx y hy hxy
              exact ind x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
          have := Finset.card_erase_add_one ha
          omega
        · apply ih (k+1) tail s both.1 _ ind
          intro x hx
          exact (List.mem_cons.mp (mem x hx)).resolve_left (fun he => ha (he ▸ hx))

end Cert
/-! ## Exoo's 46-vertex triangle-free graph. -/

-- Zero off-diagonal entries in Exoo's r3.11.46 coloring, in bit-mask form.
private def adNeighbors : Array Nat := #[
  11683385853442, 275457048785, 6608915021848, 601295461540,
  10449924002822, 2336533725960, 24192494355458, 45093264424970,
  4975753728032, 17592465502241, 35193129861209, 3588722130952,
  2406256493336, 13489569792512, 1409026101349, 8796519137544,
  9931307615266, 121333909680, 53957741289474, 1546259530564,
  21990304059393, 1475388408320, 101470208032, 48395825728002,
  35880727257152, 18764796003590, 9346691629088, 2886226453632,
  85966572176, 23125265743874, 4832047173, 35356177082692,
  4433520101520, 34383072644, 2336745464072, 2214593249288,
  13744204025856, 22009711431713, 52776560781314, 17661123625241,
  573393040, 35236045920357, 210999714116, 17660981125265,
  9758737433152, 2476074075264 ]

private def ad (a b : Fin 46) : Bool := (adNeighbors[a.val]!).testBit b.val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ad_symm : ∀ a b : Fin 46, ad a b = ad b a := by
  decide +kernel

private theorem ad_loopless : ∀ a : Fin 46, ad a a = false := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ad_no_triangle :
    ∀ a b : Fin 46, ad a b = true → ∀ c : Fin 46, ad a c = true → ad b c = false := by
  decide +kernel

/-- The 46-vertex graph whose edges are the `true` entries of Exoo's colouring. -/
private def G46 : SimpleGraph (Fin 46) where
  Adj a b := ad a b = true
  symm := ⟨by intro a b h; rwa [ad_symm]⟩
  loopless := ⟨by intro a h; exact Bool.noConfusion ((ad_loopless a).symm.trans h)⟩

private theorem G46_triFree : G46.CliqueFree 3 := by
  intro t ht
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp ht
  exact Bool.noConfusion ((ad_no_triangle a b hab c hac).symm.trans hbc)

/-- Candidates for the rest of an independent set containing `i` as its least element. -/
private def adTail (i : Fin 46) : List (Fin 46) :=
  (List.finRange 46).filter fun j => decide (i < j) && !ad i j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem adTail_cap (i : Fin 46) : Cert.bounded ad 46 9 (adTail i) = true := by
  fin_cases i <;> decide +kernel

/-- No 11 vertices of `G46` are independent. -/
private theorem G46_no_indep11 (T : Finset (Fin 46))
    (hind : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ad a b = false) : T.card ≤ 10 := by
  classical
  by_cases hT : T.Nonempty
  · let i := T.min' hT
    have hi : i ∈ T := T.min'_mem hT
    have hcard : (T.erase i).card ≤ 9 := by
      apply Cert.bounded_sound ad 46 9 (adTail i) _ (adTail_cap i)
      · intro j hj
        obtain ⟨hji, hjT⟩ := Finset.mem_erase.mp hj
        have hlt : i < j := lt_of_le_of_ne (T.min'_le j hjT) hji.symm
        have hnj := hind i hi j hjT hji.symm
        exact List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hlt, hnj]⟩
      · intro a ha b hb hne
        exact hind a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hne
    have heq := Finset.card_erase_add_one hi
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hT]

end E151Witness46


/-- Restrict Exoo's graph on 46 vertices to the first m vertices. -/
theorem E151Bounded.exoo46Bound {m : ℕ} (hle : m ≤ 46) : Erdos151.H m ≤ 10 := by
  let F : SimpleGraph (Fin m) := E151Witness46.G46.comap (Fin.castLE hle)
  have hF_tri : F.CliqueFree 3 := by
    intro t ht
    apply E151Witness46.G46_triFree (t.image (Fin.castLE hle))
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
      exact ht.isClique ha hb (fun h => huv (by rw [h]))
    · rw [Finset.card_image_of_injective _ (Fin.castLE_injective hle), ht.card_eq]
  obtain ⟨s, hs⟩ := OMA.R_Erdos151_erdos_151_R3.H_attained F hF_tri
  have hcard : (s.image (Fin.castLE hle)).card = Erdos151.H m := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hle), hs.card_eq]
  have h10 : (s.image (Fin.castLE hle)).card ≤ 10 := by
    apply E151Witness46.G46_no_indep11
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact Bool.eq_false_iff.mpr (hs.isIndepSet ha hb (fun he => hxy (congrArg (Fin.castLE hle) he)))
  omega

namespace E151Bounded

open SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open scoped Classical

private def blockedLink {n : ℕ} (G R : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ¬ ∃ A ⊆ S, R.IsIndepSet (A : Set (Fin n)) ∧
    ∀ q : Finset (Fin n), q.Nonempty →
      Maximal (fun t : Finset (Fin n) => t ⊆ S ∧ G.IsClique (t : Set (Fin n))) q →
      (∃ x ∈ q, x ∈ A) ∨ ∃ x ∈ q, ∃ y ∈ q, R.Adj x y

/-- Deleting a vertex of degree at most one preserves a blocked link.
An independent selection in the smaller link can be enlarged by z unless
it contains a red neighbour of z. In that case every maximal clique
through z already contains the red neighbour. -/
private lemma blockedLink_erase {n : ℕ} (G R : SimpleGraph (Fin n)) (sub : R ≤ G)
    (S : Finset (Fin n)) (blk : blockedLink G R S)
    (z : Fin n) (hz : z ∈ S) (hd : (S.filter (G.Adj z)).card ≤ 1) :
    blockedLink G R (S.erase z) := by
  rintro ⟨A,ha,hi,hit⟩
  have ha' : A ⊆ S := ha.trans (erase_subset _ _)
  obtain ⟨B,hb,hab,hbi,hzB⟩ : ∃ B ⊆ S, A ⊆ B ∧ R.IsIndepSet (B : Set (Fin n)) ∧
      (z ∈ B ∨ ∃ w ∈ A, R.Adj z w) := by
    by_cases red : ∃ w ∈ A, R.Adj z w
    · exact ⟨A,ha',Subset.rfl,hi,Or.inr red⟩
    refine ⟨insert z A,insert_subset hz ha',subset_insert _ _,?_,Or.inl (mem_insert_self _ _)⟩
    intro x hx y hy hxy hadj
    rcases mem_insert.mp hx with rfl | hxa
    · rcases mem_insert.mp hy with rfl | hya
      · exact hxy rfl
      · exact red ⟨y,hya,hadj⟩
    · rcases mem_insert.mp hy with rfl | hya
      · exact red ⟨x,hxa,hadj.symm⟩
      · exact hi hxa hya hxy hadj
  apply blk
  refine ⟨B,hb,hbi,?_⟩
  intro q hq hm
  by_cases he : z ∈ q
  · left
    rcases hzB with h | ⟨w,hw,hr⟩
    · exact ⟨z,he,h⟩
    have hg : G.Adj z w := sub hr
    have hpair : G.IsClique (({z,w} : Finset (Fin n)) : Set (Fin n)) := by
      rw [coe_insert, coe_singleton]
      exact isClique_pair.mpr (fun _ => hg)
    have hsub : q ⊆ ({z,w} : Finset (Fin n)) := by
      intro x hx
      by_cases h : x = z
      · exact mem_insert.mpr (Or.inl h)
      have hs : x = w := (card_le_one.mp hd) x
        (mem_filter.mpr ⟨hm.1.1 hx,hm.1.2 he hx (Ne.symm h)⟩) w (mem_filter.mpr ⟨ha' hw,hg⟩)
      exact mem_insert.mpr (Or.inr (mem_singleton.mpr hs))
    have hws : ({z,w} : Finset (Fin n)) ⊆ S :=
      insert_subset hz (singleton_subset_iff.mpr (ha' hw))
    exact ⟨w,hm.2 ⟨hws,hpair⟩ hsub (mem_insert_of_mem (mem_singleton_self _)),hab hw⟩
  · have hm' : Maximal (fun t : Finset (Fin n) =>
        t ⊆ S.erase z ∧ G.IsClique (t : Set (Fin n))) q := by
      refine ⟨⟨?_,hm.1.2⟩,?_⟩
      · intro x hx
        exact mem_erase.mpr ⟨fun h => he (h ▸ hx),hm.1.1 hx⟩
      · intro t ht hqt
        exact hm.2 ⟨ht.1.trans (erase_subset _ _),ht.2⟩ hqt
    rcases hit q hq hm' with ⟨x,hx,hA⟩ | hr
    · exact Or.inl ⟨x,hx,hab hA⟩
    · exact Or.inr hr

private lemma linkSum_mono {n : ℕ} (G : SimpleGraph (Fin n))
    {S T : Finset (Fin n)} (h : S ⊆ T) :
    (∑ x ∈ S, (S.filter (G.Adj x)).card) ≤ ∑ x ∈ T, (T.filter (G.Adj x)).card := by
  refine (sum_le_sum (g := fun x => (T.filter (G.Adj x)).card) (fun x _ => ?_)).trans
    (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _))
  exact card_le_card (filter_subset_filter _ h)

/-- A minimal blocked link has minimum degree two. The seven-vertex
extension gives at least eight vertices and the link obstruction adds
at least two more incidences to their degree sum. -/
private lemma blockedLink_sum {n : ℕ} (G R : SimpleGraph (Fin n))
    (sub : R ≤ G) (tf : R.CliqueFree 3)
    (S : Finset (Fin n)) (blk : blockedLink G R S) :
    18 ≤ ∑ x ∈ S, (S.filter (G.Adj x)).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases low : ∃ z ∈ S, (S.filter (G.Adj z)).card ≤ 1
    · obtain ⟨z,hz,hd⟩ := low
      have small := ih (S.erase z) (erase_ssubset hz)
        (blockedLink_erase G R sub S blk z hz hd)
      exact small.trans (linkSum_mono G (erase_subset _ _))
    have hsize : 8 ≤ S.card := by
      by_contra! hs
      apply blk
      exact sevenExtension n G R S sub tf
        ((card_le_card (filter_subset _ _)).trans (by omega))
    have hx := link_excess_of_obstruction G R S sub blk
    have eq : (∑ x ∈ S, (S.filter (G.Adj x)).card) =
        S.card * 2 + ∑ x ∈ S, ((S.filter (G.Adj x)).card - 2) := by
      have two : S.card * 2 = ∑ _x ∈ S, (2 : ℕ) := by simp
      rw [two, ← sum_add_distrib]
      apply sum_congr rfl
      intro x hxS
      have hh : ¬ (S.filter (G.Adj x)).card ≤ 1 := fun h => low ⟨x,hxS,h⟩
      omega
    omega

theorem link18 {n : ℕ} (G R : SimpleGraph (Fin n)) (u : Fin n) (U : Finset (Fin n))
    (sub : R ≤ G) (tf : R.CliqueFree 3)
    (blocked : ¬ ∃ A ⊆ U.filter (G.Adj u), R.IsIndepSet (A : Set (Fin n)) ∧
      ∀ q : Finset (Fin n), q.Nonempty →
        Maximal (fun t : Finset (Fin n) => t ⊆ U.filter (G.Adj u) ∧
          G.IsClique (t : Set (Fin n))) q →
        (∃ x ∈ q, x ∈ A) ∨ ∃ x ∈ q, ∃ y ∈ q, R.Adj x y) :
    18 ≤ ∑ x ∈ N G u, c G u x := by
  have hs : U.filter (G.Adj u) ⊆ N G u := filter_subset_filter _ (subset_univ _)
  exact (blockedLink_sum G R sub tf _ blocked).trans (linkSum_mono G hs)

end E151Bounded

namespace E151Bounded
open SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open scoped Classical
/- Count directed pairs on the degree-nine vertices of the core. -/
section ThresholdTen

open SimpleGraph Finset
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))

private noncomputable def tLinks (U : Finset (Fin n)) (u : Fin n) :=
  (U.filter (G.Adj u)).filter fun x => ∃ y ∈ U.filter (G.Adj u), G.Adj x y

private noncomputable def tFull (U : Finset (Fin n)) :=
  U.filter fun x => (N G x).card = 9

private noncomputable def tDefect (u : Fin n) :=
  ∑ x ∈ N G u, (9 - (N G x).card)

private def tCover : Prop :=
  ∀ (u v : Fin n) (C : Finset (Fin n)),
    (∀ x y, G.Adj u x → ¬ G.Adj v x → G.Adj v y → ¬ G.Adj u y →
      G.Adj x y → x ∈ C ∨ y ∈ C) →
    (univ.filter fun x => (G.Adj u x ∨ G.Adj v x) ∧ x ∉ C).card < 10

private def tCore (U : Finset (Fin n)) : Prop :=
  ∀ u ∈ U, 8 ≤ (tLinks G U u).card ∧ 18 ≤ ∑ x ∈ N G u, c G u x

private def tSends (U : Finset (Fin n)) (u x : Fin n) : Prop :=
  x ∈ tLinks G U u ∧ ∃ y ∈ singles G u, G.Adj x y

private lemma tLinks_sub (U : Finset (Fin n)) (u : Fin n) :
    tLinks G U u ⊆ N G u :=
  (filter_subset _ _).trans (filter_subset_filter _ (subset_univ _))

private lemma tSing_eq {u x y z : Fin n} (hs : y ∈ singles G u)
    (hu : G.Adj u x) (hxy : G.Adj x y) (hz : G.Adj u z) (hzy : G.Adj z y) : z = x := by
  have hc : ((N G u).filter (G.Adj y)).card = 1 := (mem_filter.mp hs).2.2.2
  obtain ⟨w,hw⟩ := card_eq_one.mp hc
  have h1 : x ∈ (N G u).filter (G.Adj y) := mem_filter.mpr ⟨(memN G).mpr hu,hxy.symm⟩
  have h2 : z ∈ (N G u).filter (G.Adj y) := mem_filter.mpr ⟨(memN G).mpr hz,hzy.symm⟩
  rw [hw,mem_singleton] at h1 h2
  exact h2.trans h1.symm

private lemma tSing_cap (cover : tCover G) {u x : Fin n}
    (hd : (N G u).card = 9) (hx : x ∈ N G u) :
    ((singles G u).filter (G.Adj x)).card ≤ 1 := by
  have h := charge G (h := 10) cover u x {x} ((singles G u).filter (G.Adj x))
      (singleton_subset_iff.mpr hx) (by
    intro y hy
    obtain ⟨hs,hxy⟩ := mem_filter.mp hy
    refine ⟨(mem_filter.mp hs).2.2.1,hxy,?_⟩
    intro z hz _ hzy
    exact mem_singleton.mpr (tSing_eq G hs ((memN G).mp hx) hxy hz hzy))
  rw [card_singleton] at h
  omega

/-- With a degree-nine source, the second edge of a singly reached
two-step path cannot lie in any triangle. -/
private lemma tNoTriangle (cover : tCover G) {u x y : Fin n}
    (hd : (N G u).card = 9) (hx : x ∈ N G u)
    (hs : y ∈ singles G u) (hxy : G.Adj x y) :
    ∀ v, G.Adj x v → ¬ G.Adj y v := by
  intro v hxv hyv
  have h := charge G (h := 10) cover u v ∅ {y} (empty_subset _) (by
    intro w hw
    obtain rfl : w = y := mem_singleton.mp hw
    refine ⟨(mem_filter.mp hs).2.2.1,hyv.symm,?_⟩
    intro z hz hn hzy
    have he := tSing_eq G hs ((memN G).mp hx) hxy hz hzy
    exact (hn (he.symm ▸ hxv.symm)).elim)
  rw [card_singleton,card_empty] at h
  omega

private lemma tOutside {U : Finset (Fin n)} {x y : Fin n}
    (hxy : G.Adj x y) (hnt : ∀ v, G.Adj x v → ¬ G.Adj y v) :
    y ∈ N G x \ tLinks G U x := by
  refine mem_sdiff.mpr ⟨(memN G).mpr hxy,?_⟩
  intro h
  obtain ⟨v,hv,hyv⟩ := (mem_filter.mp h).2
  exact hnt v (mem_filter.mp hv).2 hyv

private lemma tReceiver (cover : tCover G) (deg : ∀ v, (N G v).card < 10)
    {U : Finset (Fin n)} (core : tCore G U)
    {u x : Fin n} (hu : u ∈ tFull G U) (hs : tSends G U u x) :
    x ∈ tFull G U := by
  obtain ⟨hl,y,hy,hxy⟩ := hs
  have hxU := (mem_filter.mp (mem_filter.mp hl).1).1
  have hnt := tNoTriangle G cover (mem_filter.mp hu).2 (tLinks_sub G U u hl) hy hxy
  have hp := card_pos.mpr (show (N G x \ tLinks G U x).Nonempty from
    ⟨y,tOutside G hxy hnt⟩)
  rw [card_sdiff_of_subset (tLinks_sub G U x)] at hp
  exact mem_filter.mpr ⟨hxU,by have := (core x hxU).1; have := deg x; omega⟩

private lemma tDefect_le {u x : Fin n} (hx : x ∈ N G u) :
    9 - (N G x).card ≤ tDefect G u :=
  single_le_sum (f := fun y => 9 - (N G y).card) (fun _ _ => Nat.zero_le _) hx

private lemma tMany (hn : 40 ≤ n)
    (diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w)
    (deg : ∀ v, (N G v).card < 10) {u : Fin n}
    (hd : (N G u).card = 9) (hl : 18 ≤ ∑ x ∈ N G u, c G u x) :
    6 + tDefect G u ≤ (singles G u).card := by
  have h := reach G diam u
  rw [csum G u univ,hd] at h
  have he : (∑ x ∈ N G u, (univ.filter (G.Adj x)).card) + tDefect G u = 81 := by
    unfold tDefect
    rw [← sum_add_distrib]
    trans ∑ _x ∈ N G u, 9
    · apply sum_congr rfl
      intro x _
      change (N G x).card + (9 - (N G x).card) = 9
      have := deg x
      omega
    · simp [hd]
  omega

private lemma tOut (hn : 40 ≤ n)
    (diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w)
    (cover : tCover G) (deg : ∀ v, (N G v).card < 10)
    {U : Finset (Fin n)} (core : tCore G U)
    (u : Fin n) (hu : u ∈ tFull G U) :
    5 + tDefect G u ≤ ((tFull G U).filter (tSends G U u)).card := by
  obtain ⟨huU,hd⟩ := mem_filter.mp hu
  obtain ⟨h8,hl⟩ := core u huU
  let F := fun x => ((singles G u).filter (G.Adj x)).card
  let A := (N G u).filter fun x => 0 < F x
  let B := (tFull G U).filter (tSends G U u)
  have hp : (singles G u).card ≤ A.card := by
    have eq : (singles G u).card = ∑ x ∈ N G u, F x := by
      have h : ∑ y ∈ singles G u, c G u y = (singles G u).card := by
        simpa using (sum_congr (s₁ := singles G u) (s₂ := singles G u) (f := c G u)
          (g := fun _ => 1) rfl (fun y hy => (mem_filter.mp hy).2.2.2))
      exact h.symm.trans (csum G u (singles G u))
    rw [eq]
    trans ∑ x ∈ N G u, if 0 < F x then 1 else 0
    · apply sum_le_sum
      intro x hx
      have hx' : F x ≤ 1 := tSing_cap G cover hd hx
      split <;> omega
    · rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  have hs : A ⊆ B ∪ (N G u \ tLinks G U u) := by
    intro x hx
    obtain ⟨hx,hpos⟩ := mem_filter.mp hx
    by_cases h : x ∈ tLinks G U u
    · obtain ⟨y,hy⟩ := card_pos.mp hpos
      have send : tSends G U u x := ⟨h,y,mem_filter.mp hy⟩
      exact mem_union_left _ (mem_filter.mpr
        ⟨tReceiver G cover deg core (mem_filter.mpr ⟨huU,hd⟩) send,send⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩)
  have hle := (card_le_card hs).trans (card_union_le _ _)
  rw [card_sdiff_of_subset (tLinks_sub G U u)] at hle
  have hm := tMany G hn diam deg hd hl
  change 5 + tDefect G u ≤ B.card
  omega

/-- All incoming pairs at x have the same second vertex y. The degree
shortfall of y is already included in the outgoing lower bound at x. -/
private lemma tIn (cover : tCover G) {U : Finset (Fin n)} (core : tCore G U)
    (x : Fin n) (hx : x ∈ tFull G U) :
    ((tFull G U).filter (fun u => tSends G U u x)).card ≤ 1 + tDefect G x := by
  let T := (tFull G U).filter fun u => tSends G U u x
  change T.card ≤ _
  obtain ⟨hxU,h9⟩ := mem_filter.mp hx
  rcases T.eq_empty_or_nonempty with he|⟨u,hu⟩
  · simp [he]
  have hT : T ⊆ N G x := by
    intro v hv
    have hl : v ∈ tFull G U ∧ tSends G U v x := mem_filter.mp hv
    exact (memN G).mpr ((memN G).mp (tLinks_sub G U v hl.2.1)).symm
  obtain ⟨huS,hl,y,hy,hxy⟩ := mem_filter.mp hu
  have hnt := tNoTriangle G cover (mem_filter.mp huS).2 (tLinks_sub G U u hl) hy hxy
  let D := N G x \ tLinks G U x
  have hyD : y ∈ D := tOutside G hxy hnt
  have how : D = {y} := by
    have hc : D.card = 1 := by
      have hp := card_pos.mpr (show D.Nonempty from ⟨y,hyD⟩)
      have h8 := (core x hxU).1
      have he : D.card = (N G x).card - (tLinks G U x).card :=
        card_sdiff_of_subset (tLinks_sub G U x)
      omega
    obtain ⟨v,hv⟩ := card_eq_one.mp hc
    rw [hv,mem_singleton] at hyD
    rw [hyD,hv]
  have sy (a : Fin n) (ha : a ∈ T) : y ∈ singles G a := by
    obtain ⟨haS,hl',z,hz,hxz⟩ := mem_filter.mp ha
    have hnt' := tNoTriangle G cover (mem_filter.mp haS).2 (tLinks_sub G U a hl') hz hxz
    have hzD : z ∈ D := tOutside G hxz hnt'
    rw [how,mem_singleton] at hzD
    exact hzD ▸ hz
  have hb := charge G (h := 10) cover x y (N G x \ T) ((N G y).erase x)
    sdiff_subset (by
      intro w hw
      obtain ⟨hwx,hw⟩ := mem_erase.mp hw
      have hyw := (memN G).mp hw
      refine ⟨fun hxw => hnt w hxw hyw,hyw,?_⟩
      intro a hxa _ haw
      exact mem_sdiff.mpr ⟨(memN G).mpr hxa,fun ha =>
        hwx (tSing_eq G (sy a ha) hxa.symm hxy haw hyw.symm)⟩)
  rw [card_sdiff_of_subset hT] at hb
  have hc := card_erase_add_one ((memN G).mpr hxy.symm)
  have ht := tDefect_le G ((memN G).mpr hxy)
  have hm := card_le_card hT
  omega

private lemma tFull_ne (hn : 40 ≤ n)
    (diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w)
    (cover : tCover G) (deg : ∀ v, (N G v).card < 10)
    {U : Finset (Fin n)} (hne : U.Nonempty) (core : tCore G U) :
    (tFull G U).Nonempty := by
  obtain ⟨u,hu⟩ := hne
  obtain ⟨h8,hl⟩ := core u hu
  have hlo := h8.trans (card_le_card (tLinks_sub G U u))
  have hd := deg u
  by_cases he : (N G u).card = 9
  · exact ⟨u,mem_filter.mpr ⟨hu,he⟩⟩
  have hd8 : (N G u).card = 8 := by omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (tLinks G U u).card by omega)
  have hxU := (mem_filter.mp (mem_filter.mp hx).1).1
  have hb := budget G (h := 10) cover diam deg u
  rw [hd8, show (10 : ℕ) - 1 = 9 by decide] at hb
  have hs := tDefect_le G (tLinks_sub G U u hx)
  unfold tDefect at hs
  have hdx := deg x
  exact ⟨x,mem_filter.mpr ⟨hxU,by omega⟩⟩

theorem threshold_ten_counting (hn : 40 ≤ n)
    (diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w)
    (cover : ∀ (u v : Fin n) (C : Finset (Fin n)),
      (∀ x y, G.Adj u x → ¬ G.Adj v x → G.Adj v y → ¬ G.Adj u y →
        G.Adj x y → x ∈ C ∨ y ∈ C) →
      (univ.filter fun x => (G.Adj u x ∨ G.Adj v x) ∧ x ∉ C).card < 10)
    (deg : ∀ v, (N G v).card < 10)
    (U : Finset (Fin n)) (hne : U.Nonempty)
    (core : ∀ u ∈ U, 8 ≤ ((U.filter (G.Adj u)).filter fun x =>
        ∃ y ∈ U.filter (G.Adj u), G.Adj x y).card ∧
      18 ≤ ∑ x ∈ N G u, c G u x) : False := by
  let S := tFull G U
  have hs : S.Nonempty := tFull_ne G hn diam cover deg hne core
  have each (v : Fin n) (hv : v ∈ S) :
      (S.filter fun u => tSends G U u v).card < (S.filter (tSends G U v)).card := by
    have h1 := tOut G hn diam cover deg (U := U) core v hv
    have h2 := tIn G cover (U := U) core v hv
    unfold S
    omega
  have lt := Finset.sum_lt_sum (s := S)
    (f := fun v => (S.filter fun u => tSends G U u v).card)
    (g := fun v => (S.filter (tSends G U v)).card)
    (fun v hv => (each v hv).le) (by obtain ⟨v,hv⟩ := hs; exact ⟨v,hv,each v hv⟩)
  have eq (p : Fin n → Prop) [DecidablePred p] :
      (S.filter p).card = ∑ v ∈ S, if p v then 1 else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  simp only [eq] at lt
  rw [sum_comm] at lt
  exact lt_irrefl _ lt

end ThresholdTen

end E151Bounded

namespace E151Bounded
open SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open scoped Classical

/-- The transversal bound at every order with Ramsey parameter at most ten. -/
theorem at_most_ten {n : ℕ} (hs : Erdos151.H n ≤ 10) (original : SimpleGraph (Fin n)) :
    original.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  by_cases hl : Erdos151.H n ≤ 9
  · exact at_most_nine hl original
  have he : Erdos151.H n = 10 := by omega
  have hn : 40 ≤ n := by
    by_contra! small
    have h9 := exooBound (show n ≤ 39 by omega)
    omega
  obtain ⟨G, _, _, keeps, diam⟩ := saturate_triangles original
  apply (transversal_mono_cliques original G keeps).trans
  by_contra fail
  have deg (u : Fin n) : (N G u).card < Erdos151.H n :=
    lt_of_not_ge (fun h => fail (neighborhood_bound G u h))
  have no : ¬ ∃ F : SimpleGraph (Fin n), F.CliqueFree 3 ∧
      ∀ q, G.IsBigMaximalClique q → ∃ x ∈ q, ∃ y ∈ q, F.Adj x y := by
    rintro ⟨F,tf,hit⟩
    exact fail (bound_of_hitting G F tf hit)
  obtain ⟨U,hu,hcore⟩ := bad_core sevenExtension G no
  refine threshold_ten_counting G hn diam ?_ ?_ U hu ?_
  · intro u v C cover
    rw [← he]
    by_contra! large
    exact fail ((union_of_two_neighbors G u v C cover).trans (Nat.sub_le_sub_left large _))
  · rw [← he]
    exact deg
  · intro u hu'
    obtain ⟨h8,R,sub,tf,blocked⟩ := hcore u hu'
    exact ⟨h8, link18 G R u U sub tf blocked⟩

/-- Erdős 151 holds for every graph with at most 46 vertices. -/
theorem through46 {n : ℕ} (hn : n ≤ 46) (G : SimpleGraph (Fin n)) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n :=
  at_most_ten (exoo46Bound hn) G

end E151Bounded
#print axioms E151Bounded.at_most_ten
#print axioms E151Bounded.through46
