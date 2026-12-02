import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Find
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Packing monochromatic cliques at sampled Ramsey thresholds

Partial result for Erdős Problem 77. The numerical value and existence of the
diagonal Ramsey root limit are open. The sampling question follows a prior
vertex-deletion obstruction and a disjoint packing estimate of Altrocore
in desk note 782288. This file gives explicit finite bounds using greedy
packing and uniform thinning. The last theorem assumes an adjacent ratio
bound. A uniform such bound is known by Conlon, Fox and Sudakov
(Short proofs of some extremal results III, after Lemma 5.5). That input is external.
https://www.erdosproblems.com/77
https://github.com/Altrocore/open-math-agents/blob/90a6e0308e258672884afe9a2025df1db2dfc535/research/erdos77/THRESHOLD_OBSTRUCTIONS.md

The threshold and median theorems below use the original classical Ramsey
numbers in FormalConjecturesForMathlib (revision 9097e2f90e66).
-/
noncomputable section

section
/-! A greedy packing estimate for finite uniform hypergraphs. -/
namespace RamseyPacking

open Finset

variable {V : Type*} {m k : ℕ} (good : Finset V → Prop)

/-- A family of pairwise vertex-disjoint good k-sets in the host. -/
def Packing (s : Finset V) (k : ℕ) (F : Finset (Finset V)) : Prop :=
  (∀ t ∈ F, t ⊆ s ∧ t.card = k ∧ good t) ∧
    (F : Set (Finset V)).Pairwise Disjoint

/-- If every restriction with more than m vertices contains a good k-set,
greedy deletion packs enough disjoint good sets to leave at most m vertices. -/
theorem greedy (hk : 0 < k) (s : Finset V)
    (hits : ∀ u ⊆ s, m < u.card → ∃ t ⊆ u, t.card = k ∧ good t) :
    ∃ F, Packing good s k F ∧ s.card ≤ m + k * F.card := by
  classical
  by_cases hs : s.card ≤ m
  · exact ⟨∅, by simp [Packing], by simpa using hs⟩
  obtain ⟨t,ht,hcard,hgood⟩ := hits s Subset.rfl (by omega)
  have hc : (s \ t).card + k = s.card := by
    rw [card_sdiff_of_subset ht, ← hcard]
    exact Nat.sub_add_cancel (card_le_card ht)
  obtain ⟨F,⟨hall,hpair⟩,hbound⟩ := greedy hk (s \ t)
    (fun u hu => hits u (hu.trans sdiff_subset))
  have hd (v : Finset V) (hv : v ∈ F) : Disjoint t v := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (mem_sdiff.mp ((hall v hv).1 hj)).2 hi
  have htF : t ∉ F := by
    intro ht'
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < t.card by omega)
    exact Finset.disjoint_left.mp (hd t ht') hi hi
  refine ⟨insert t F, ⟨?_,?_⟩,?_⟩
  · intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact ⟨ht,hcard,hgood⟩
    · exact ⟨(hall v hv).1.trans sdiff_subset,(hall v hv).2⟩
  · intro u hu v hv hne
    rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
    · exact (hne rfl).elim
    · exact hd _ hv'
    · exact (hd _ hu').symm
    · exact hpair hu' hv' hne
  · rw [card_insert_of_notMem htF, Nat.mul_add, Nat.mul_one]
    omega
termination_by s.card
decreasing_by omega

theorem greedy_ceil (hk : 0 < k) (s : Finset V) (j : ℕ) (hs : m+j ≤ s.card)
    (hits : ∀ u ⊆ s, m < u.card → ∃ t ⊆ u, t.card = k ∧ good t) :
    ∃ F, Packing good s k F ∧ (j+k-1)/k ≤ F.card := by
  obtain ⟨F,hF,hcount⟩ := greedy good hk s hits
  refine ⟨F,hF,?_⟩
  rw [← Nat.ceilDiv_eq_add_pred_div, ceilDiv_le_iff_le_mul hk]
  omega

end RamseyPacking
end

section
namespace RamseyPacking
open SimpleGraph Finset
variable {V W : Type*}

/-- Every host of at least r vertices contains a red a-clique or a blue b-clique. -/
def Forces (G : SimpleGraph V) (a b r : ℕ) : Prop :=
  ∀ s : Finset V, r ≤ s.card → ∃ t ⊆ s, G.IsNClique a t ∨ Gᶜ.IsNClique b t

/-- Partition the neighbors of one vertex into red and blue to obtain Pascal's bound. -/
theorem forces_step {G : SimpleGraph V} {a b r z : ℕ} (h : Forces G a (b+1) r)
    (j : Forces G (a+1) b z) (hpos : 0 < r+z) : Forces G (a+1) (b+1) (r+z) := by
  classical
  intro s hs
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < s.card by omega)
  let red := (s.erase v).filter (G.Adj v)
  let blue := (s.erase v).filter (fun w => ¬G.Adj v w)
  have hr : red ⊆ s := (filter_subset _ _).trans (erase_subset _ _)
  have hb : blue ⊆ s := (filter_subset _ _).trans (erase_subset _ _)
  have hn : red.card + blue.card + 1 = s.card := by
    unfold red blue
    rw [card_filter_add_card_filter_not,card_erase_of_mem hv]
    omega
  by_cases hasRed : r ≤ red.card
  · obtain ⟨t,ht,htR | htB⟩ := h red hasRed
    · exact ⟨insert v t,insert_subset hv (ht.trans hr),.inl (htR.insert fun w hw => (mem_filter.mp (ht hw)).2)⟩
    · exact ⟨t,ht.trans hr,.inr htB⟩
  · obtain ⟨t,ht,htR | htB⟩ := j blue (by omega)
    · exact ⟨t,ht.trans hb,.inl htR⟩
    · refine ⟨insert v t,insert_subset hv (ht.trans hb),.inr (htB.insert ?_)⟩
      intro w hw
      obtain ⟨hvw,hnr⟩ := mem_filter.mp (ht hw)
      exact (G.compl_adj _ _).mpr ⟨(mem_erase.mp hvw).1.symm,hnr⟩

/-- A coarse finite Ramsey bound suffices to certify that the defining set is nonempty. -/
theorem forces_pow (G : SimpleGraph V) (a b : ℕ) : Forces G a b (2^(a+b)) := by
  induction a generalizing b with
  | zero => exact fun s _ => ⟨∅,empty_subset _,.inl (isNClique_zero.mpr rfl)⟩
  | succ a ih =>
    induction b with
    | zero => exact fun s _ => ⟨∅,empty_subset _,.inr (isNClique_zero.mpr rfl)⟩
    | succ b ih' =>
      have hp : 0 < 2^(a+(b+1)) + 2^(a+1+b) := Nat.add_pos_left (pow_pos (by decide) _) _
      have he : 2^(a+1+(b+1)) = 2^(a+(b+1)) + 2^(a+1+b) := by
        rw [show a+1+(b+1)=(a+1+b)+1 by omega,pow_succ,show a+(b+1)=a+1+b by omega]
        omega
      rw [he]
      exact forces_step (ih (b+1)) ih' hp

theorem ramsey_hit (k : ℕ) (C : SimpleGraph (Fin (diagonalRamsey k))) :
    (completeGraph (Fin k)).IsContained C ∨ (completeGraph (Fin k)).IsContained Cᶜ := by
  let P := {n : ℕ | ∀ D : SimpleGraph (Fin n),
    (completeGraph (Fin k)).IsContained D ∨ (completeGraph (Fin k)).IsContained Dᶜ}
  have hP : P.Nonempty := by
    refine ⟨2^(k+k),?_⟩
    intro D
    obtain ⟨t,_,ht | ht⟩ := forces_pow D k k Finset.univ (by simp)
    · exact .inl ((not_cliqueFree_iff_top_isContained k).mp ht.not_cliqueFree)
    · exact .inr ((not_cliqueFree_iff_top_isContained k).mp ht.not_cliqueFree)
  exact (Nat.sInf_mem hP) C

private theorem transfer {H : SimpleGraph W} {G : SimpleGraph V} {k : ℕ} (f : W ↪ V)
    (hf : ∀ x y, H.Adj x y → G.Adj (f x) (f y)) (s : Finset V) (hs : ∀ x, f x ∈ s)
    (hc : (completeGraph (Fin k)).IsContained H) : ∃ t ⊆ s, G.IsNClique k t := by
  classical
  obtain ⟨t,ht⟩ : ∃ t : Finset W, H.IsNClique k t := by
    simpa [CliqueFree] using hc.not_cliqueFree
  refine ⟨t.map f,?_,⟨?_,by simpa using ht.card_eq⟩⟩
  · intro x hx
    obtain ⟨u,_,rfl⟩ := mem_map.mp hx
    exact hs u
  · intro x hx y hy hne
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    exact hf u v (ht.isClique hu hv (fun h => hne (congrArg f h)))

theorem host_hit (G : SimpleGraph V) (k : ℕ) (s : Finset V) (hs : diagonalRamsey k ≤ s.card) :
    ∃ t ⊆ s, G.IsNClique k t ∨ Gᶜ.IsNClique k t := by
  classical
  obtain ⟨u,hu,hcu⟩ := exists_subset_card_eq hs
  let e := (u.equivFinOfCardEq hcu).symm
  let f : Fin (diagonalRamsey k) ↪ V := e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have hf (x) : f x ∈ s := hu (e x).property
  let C := G.comap f
  rcases ramsey_hit k C with h | h
  · obtain ⟨t,ht,hc⟩ := transfer (G:=G) f (fun _ _ h => h) s hf h
    exact ⟨t,ht,.inl hc⟩
  · have hcomp (x y) (h : Cᶜ.Adj x y) : Gᶜ.Adj (f x) (f y) := by
      obtain ⟨hne,hn⟩ := (C.compl_adj _ _).mp h
      exact (G.compl_adj _ _).mpr ⟨f.injective.ne hne,hn⟩
    obtain ⟨t,ht,hc⟩ := transfer f hcomp s hf h
    exact ⟨t,ht,.inr hc⟩

end RamseyPacking
end

section
namespace RamseyPacking
open SimpleGraph Finset
variable {V : Type*}

/-- Starting at the largest possible clique-free host size, adding j vertices
guarantees at least ⌈j/k⌉ vertex-disjoint monochromatic k-cliques. -/
theorem diagonal_packing (G : SimpleGraph V) (k j : ℕ) (hk : 0 < k) (s : Finset V)
    (hs : diagonalRamsey k - 1 + j ≤ s.card) :
    ∃ F : Finset (Finset V),
      (∀ t ∈ F, t ⊆ s ∧ (G.IsNClique k t ∨ Gᶜ.IsNClique k t)) ∧
      (F : Set (Finset V)).Pairwise Disjoint ∧ (j+k-1)/k ≤ F.card := by
  let good := fun t : Finset V => G.IsNClique k t ∨ Gᶜ.IsNClique k t
  have hits : ∀ u ⊆ s, diagonalRamsey k - 1 < u.card →
      ∃ t ⊆ u, t.card = k ∧ good t := by
    intro u _ hu
    obtain ⟨t,ht,hc⟩ := host_hit G k u (by omega)
    exact ⟨t,ht,hc.elim (fun h => h.card_eq) (fun h => h.card_eq),hc⟩
  obtain ⟨F,⟨h,hp⟩,hc⟩ := greedy_ceil good hk s j hs hits
  exact ⟨F,fun t ht => ⟨(h t ht).1,(h t ht).2.2⟩,hp,hc⟩

end RamseyPacking
end

section
/-!
# Adjacent diagonal Ramsey numbers

At fixed k, the mixed target (i+1,k+1) costs at most 1+i R(k) vertices:
each Pascal step consumes only one more host of size R(k). Switching colors
and taking one final step gives R(k+1) ≤ 2 (1+(k-1) R(k)).
-/

open SimpleGraph RamseyPacking

namespace RamseyGrowth

theorem lower (k : ℕ) : k ≤ diagonalRamsey k := by
  classical
  let G : SimpleGraph (Fin (diagonalRamsey k)) := ⊥
  obtain ⟨t, ht, h | h⟩ := host_hit G k Finset.univ (by simp)
  all_goals simpa [h.card_eq] using Finset.card_le_card ht

private theorem column {V : Type} (G : SimpleGraph V) (k i : ℕ) (hi : i < k) :
    Forces G (i + 1) (k + 1) (1 + i * diagonalRamsey k) := by
  classical
  induction i with
  | zero =>
    intro s hs
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by simpa using hs)
    exact ⟨{v}, Finset.singleton_subset_iff.mpr hv, Or.inl (by simp)⟩
  | succ i ih =>
    have small : Forces G (i + 1 + 1) k (diagonalRamsey k) := by
      intro s hs
      obtain ⟨t, ht, h | h⟩ := host_hit G k s hs
      · obtain ⟨u, hu, hc⟩ := Finset.exists_subset_card_eq (show i + 1 + 1 ≤ t.card by
          rw [h.card_eq]; omega)
        exact ⟨u, hu.trans ht, Or.inl ⟨h.isClique.subset hu, hc⟩⟩
      · exact ⟨t, ht, Or.inr h⟩
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact forces_step (ih (by omega)) small (by omega)

theorem step_sharp (k : ℕ) (hk : 1 ≤ k) :
    diagonalRamsey (k + 1) ≤ 2 * (1 + (k - 1) * diagonalRamsey k) := by
  classical
  apply Nat.sInf_le
  intro G
  let r := 1 + (k - 1) * diagonalRamsey k
  have col (H : SimpleGraph (Fin (2 * r))) : Forces H k (k + 1) r := by
    simpa only [Nat.sub_add_cancel hk] using column H k (k - 1) (by omega)
  have row : Forces G (k + 1) k r := by
    intro s hs
    obtain ⟨t, ht, h⟩ := col Gᶜ s hs
    exact ⟨t, ht, by simpa only [compl_compl] using h.symm⟩
  have both := forces_step (col G) row (by dsimp [r]; omega)
  obtain ⟨t, _, h | h⟩ := both Finset.univ (by simp [r, two_mul])
  · exact Or.inl ((not_cliqueFree_iff_top_isContained _).mp h.not_cliqueFree)
  · exact Or.inr ((not_cliqueFree_iff_top_isContained _).mp h.not_cliqueFree)

theorem step (k : ℕ) (hk : 1 ≤ k) :
    diagonalRamsey (k + 1) ≤ 2 * k * diagonalRamsey k := by
  refine (step_sharp k hk).trans ?_
  have hr := lower k
  rw [Nat.mul_assoc, Nat.sub_mul, one_mul]
  have hh := Nat.mul_le_mul_right (diagonalRamsey k) hk
  omega

theorem two : diagonalRamsey 2 = 2 :=
  le_antisymm (by simpa using step_sharp 1 le_rfl) (lower 2)

end RamseyGrowth
end

section
/-! Finite counting for sampling a deleted set uniformly without replacement. -/

open Finset
namespace Erdos77Deletion
variable {α : Type*} [DecidableEq α]

/-- The number of deletions containing a prescribed `r`-set. -/
def extensions (N D r : ℕ) : ℕ :=
  if r ≤ D then (N - r).choose (D - r) else 0

theorem card_extensions (U T : Finset α) (D : ℕ) (h : T ⊆ U) :
    ((U.powersetCard D).filter (T ⊆ ·)).card = extensions U.card D T.card := by
  unfold extensions
  split
  · exact card_filter_powersetCard_subset _ _ _ h ‹_›
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro A hA hTA
    exact ‹¬ T.card ≤ D› ((card_le_card hTA).trans_eq (mem_powersetCard.mp hA).2)

theorem extensions_le (N D r : ℕ) (h : D ≤ N) :
    (extensions N D r : ℝ) ≤ N.choose D * ((D : ℝ) / N) ^ r := by
  induction r with
  | zero => simp [extensions]
  | succ r ih =>
    by_cases hr : r + 1 ≤ D
    swap
    · simp only [extensions, if_neg hr, Nat.cast_zero]
      positivity
    have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hNr : (0 : ℝ) < (↑(N - r) : ℝ) := by
      exact_mod_cast (show 0 < N - r by omega)
    have key : (N - r) * extensions N D (r + 1) = extensions N D r * (D - r) := by
      simpa only [extensions, if_pos hr, if_pos (show r ≤ D by omega),
        show N - (r + 1) + 1 = N - r by omega,
        show D - (r + 1) + 1 = D - r by omega] using
        Nat.add_one_mul_choose_eq (N - (r + 1)) (D - (r + 1))
    have ratio : (↑(D - r) : ℝ) / ↑(N - r) ≤ (D : ℝ) / N := by
      rw [div_le_div_iff₀ hNr hN, Nat.cast_sub (show r ≤ D by omega),
        Nat.cast_sub (show r ≤ N by omega)]
      have : (D : ℝ) ≤ N := by exact_mod_cast h
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ r by positivity) (sub_nonneg.mpr this)]
    rw [pow_succ, ← mul_assoc]
    calc
      _ = (extensions N D r : ℝ) * (↑(D - r) / ↑(N - r)) := by
        rw [← mul_div_assoc, eq_div_iff hNr.ne', mul_comm]
        exact_mod_cast key
      _ ≤ _ := mul_le_mul ih ratio (by positivity) (by positivity)

/-- Union bound for any family of `r`-element witnesses. -/
theorem card_le_of_witness (U : Finset α) (D r : ℕ) (bad C : Finset (Finset α))
    (hC : C ⊆ U.powersetCard r) (hbad : bad ⊆ U.powersetCard D)
    (hw : ∀ A ∈ bad, ∃ T ∈ C, T ⊆ A) :
    bad.card ≤ C.card * extensions U.card D r := by
  let F := fun T : Finset α => (U.powersetCard D).filter (T ⊆ ·)
  have sub : bad ⊆ C.biUnion F := by
    intro A hA
    obtain ⟨T, hT, hTA⟩ := hw A hA
    exact mem_biUnion.mpr ⟨T, hT, mem_filter.mpr ⟨hbad hA, hTA⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans_eq ?_)
  apply sum_const_nat
  intro T hT
  obtain ⟨htu, htr⟩ := mem_powersetCard.mp (hC hT)
  exact (card_extensions _ _ _ htu).trans (by rw [htr])

theorem card_inter_tail (U W : Finset α) (D r : ℕ) (h : W ⊆ U) :
    ((U.powersetCard D).filter (fun A => r ≤ (W ∩ A).card)).card ≤
      W.card.choose r * extensions U.card D r := by
  rw [← card_powersetCard]
  apply card_le_of_witness _ _ _ _ _ _ (filter_subset _ _)
  · intro A hA
    obtain ⟨T, hT, ht⟩ := exists_subset_card_eq (mem_filter.mp hA).2
    exact ⟨T, mem_powersetCard.mpr ⟨hT.trans inter_subset_left, ht⟩,
      hT.trans inter_subset_right⟩
  · intro T hT
    exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp hT).1.trans h,
      (mem_powersetCard.mp hT).2⟩

/-- All transversals of the block family `J`. -/
def transversals (J : Finset (Finset α)) : Finset (Finset α) :=
  (Fintype.piFinset (fun i : J => i.val)).image (fun f => univ.image f)

theorem card_transversals_le (J : Finset (Finset α)) (k : ℕ)
    (hk : ∀ B ∈ J, B.card = k) : (transversals J).card ≤ k ^ J.card := by
  unfold transversals
  refine card_image_le.trans_eq ?_
  rw [Fintype.card_piFinset]
  have h (i : J) := hk i.val i.property
  simp [h]

theorem transversals_subset (U : Finset α) (J : Finset (Finset α))
    (hu : ∀ B ∈ J, B ⊆ U)
    (hd : (J : Set (Finset α)).Pairwise Disjoint) :
    transversals J ⊆ U.powersetCard J.card := by
  intro T hT
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hT
  rw [Fintype.mem_piFinset] at hf
  have inj : Function.Injective f := by
    intro i j hij
    by_contra ne
    have dis := hd i.property j.property (fun h => ne (Subtype.ext h))
    exact disjoint_left.mp dis (hf i) (hij.symm ▸ hf j)
  refine mem_powersetCard.mpr ⟨?_, by simp [card_image_of_injective _ inj]⟩
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  exact hu i.val i.property (hf i)

/-- The blocks met by the deleted set `A`. -/
def hit (S : Finset (Finset α)) (A : Finset α) : Finset (Finset α) :=
  S.filter (fun B => (B ∩ A).Nonempty)

theorem card_hit_tail (U : Finset α) (S : Finset (Finset α)) (D k r : ℕ)
    (hS : S ⊆ U.powersetCard k) (hd : (S : Set (Finset α)).Pairwise Disjoint) :
    ((U.powersetCard D).filter (fun A => r ≤ (hit S A).card)).card ≤
      S.card.choose r * k ^ r * extensions U.card D r := by
  let C := (S.powersetCard r).biUnion transversals
  have hC : C ⊆ U.powersetCard r := by
    intro T hT
    obtain ⟨J, hJ, hTJ⟩ := mem_biUnion.mp hT
    obtain ⟨hs, hr⟩ := mem_powersetCard.mp hJ
    rw [← hr]
    exact transversals_subset U J (fun B hB => (mem_powersetCard.mp (hS (hs hB))).1)
      (hd.mono hs) hTJ
  have hc : C.card ≤ S.card.choose r * k ^ r := by
    calc
      _ ≤ ∑ J ∈ S.powersetCard r, (transversals J).card := card_biUnion_le
      _ ≤ ∑ _J ∈ S.powersetCard r, k ^ r := by
        apply sum_le_sum
        intro J hJ
        obtain ⟨hs, hr⟩ := mem_powersetCard.mp hJ
        rw [← hr]
        exact card_transversals_le J k (fun B hB => (mem_powersetCard.mp (hS (hs hB))).2)
      _ = _ := by simp
  refine (card_le_of_witness U D r _ C hC (filter_subset _ _) ?_).trans
    (Nat.mul_le_mul_right _ hc)
  intro A hA
  obtain ⟨J, hJ, hr⟩ := exists_subset_card_eq (mem_filter.mp hA).2
  have hs : J ∈ S.powersetCard r :=
    mem_powersetCard.mpr ⟨hJ.trans (filter_subset _ _), hr⟩
  have hex (i : J) : ∃ x, x ∈ i.val ∧ x ∈ A := by
    obtain ⟨x, hx⟩ := (mem_filter.mp (hJ i.property)).2
    exact ⟨x, mem_inter.mp hx⟩
  choose f hf hg using hex
  refine ⟨univ.image f, mem_biUnion.mpr ⟨J, hs, ?_⟩, ?_⟩
  · exact mem_image.mpr ⟨f, Fintype.mem_piFinset.mpr hf, rfl⟩
  · exact image_subset_iff.mpr (fun i _ => hg i)

theorem probability_le_of_card_bound {N D r b c : ℕ} (hD : D ≤ N)
    (hb : b ≤ c * extensions N D r) :
    (b : ℝ) / N.choose D ≤ c * ((D : ℝ) / N) ^ r := by
  have hp : (0 : ℝ) < N.choose D := by exact_mod_cast Nat.choose_pos hD
  rw [div_le_iff₀ hp]
  calc
    _ ≤ (c : ℝ) * extensions N D r := by exact_mod_cast hb
    _ ≤ (c : ℝ) * (N.choose D * ((D : ℝ) / N) ^ r) :=
      mul_le_mul_of_nonneg_left (extensions_le N D r hD) (Nat.cast_nonneg _)
    _ = _ := by ring

theorem probability_inter_tail (U W : Finset α) (D r : ℕ) (h : W ⊆ U) (hD : D ≤ U.card) :
    (((U.powersetCard D).filter (fun A => r ≤ (W ∩ A).card)).card : ℝ) /
      U.card.choose D ≤ W.card.choose r * ((D : ℝ) / U.card) ^ r :=
  probability_le_of_card_bound hD (card_inter_tail U W D r h)

theorem probability_hit_tail (U : Finset α) (S : Finset (Finset α)) (D k r : ℕ)
    (hS : S ⊆ U.powersetCard k) (hd : (S : Set (Finset α)).Pairwise Disjoint)
    (hD : D ≤ U.card) :
    (((U.powersetCard D).filter (fun A => r ≤ (hit S A).card)).card : ℝ) /
      U.card.choose D ≤ S.card.choose r * (k : ℝ) ^ r * ((D : ℝ) / U.card) ^ r := by
  simpa only [Nat.cast_mul, Nat.cast_pow] using
    probability_le_of_card_bound hD (card_hit_tail U S D k r hS hd)


end Erdos77Deletion
end

section
/-! Uniform restriction of a uniform subset, by counting nested pairs of sets. -/

open Finset
namespace Erdos77Sampling
variable {α : Type*} [DecidableEq α]

theorem card_delete (T : Finset α) (bad : Finset α → Prop) [DecidablePred bad]
    (D : ℕ) (hD : D ≤ T.card) :
    ((T.powersetCard D).filter (fun A => bad (T \ A))).card =
      ((T.powersetCard (T.card - D)).filter bad).card := by
  refine card_bij' (fun A _ => T \ A) (fun S _ => T \ S) ?_ ?_ ?_ ?_
  · intro A hA
    obtain ⟨hm, hb⟩ := mem_filter.mp hA
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hm
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨sdiff_subset, by rw [card_sdiff_of_subset hs, hc]⟩, hb⟩
  · intro S hS
    obtain ⟨hm, hb⟩ := mem_filter.mp hS
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hm
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset, ?_⟩, ?_⟩
    · rw [card_sdiff_of_subset hs, hc, Nat.sub_sub_self hD]
    · rwa [Finset.sdiff_sdiff_eq_self hs]
  all_goals
    intro X hX
    exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp (mem_filter.mp hX).1).1

/-- Every bad `s`-set occurs in exactly the same number of intermediate `t`-sets. -/
theorem sum_card_restrict (U : Finset α) (bad : Finset α → Prop) [DecidablePred bad]
    (t s : ℕ) (hs : s ≤ t) :
    ∑ T ∈ U.powersetCard t, ((T.powersetCard s).filter bad).card =
      ((U.powersetCard s).filter bad).card * (U.card - s).choose (t - s) := by
  let C := (U.powersetCard s).filter bad
  let R := fun T S : Finset α => S ⊆ T
  calc
    _ = ∑ T ∈ U.powersetCard t, (C.bipartiteAbove R T).card := by
      apply sum_congr rfl
      intro T hT
      have ht := (mem_powersetCard.mp hT).1
      congr 1
      ext S
      simp only [mem_bipartiteAbove, C, R, mem_filter, mem_powersetCard]
      exact ⟨fun ⟨⟨h, hc⟩, hb⟩ => ⟨⟨⟨h.trans ht, hc⟩, hb⟩, h⟩,
        fun ⟨⟨⟨_, hc⟩, hb⟩, h⟩ => ⟨⟨h, hc⟩, hb⟩⟩
    _ = ∑ S ∈ C, ((U.powersetCard t).bipartiteBelow R S).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    _ = _ := by
      apply sum_const_nat
      intro S hS
      obtain ⟨hu, hc⟩ := mem_powersetCard.mp (mem_filter.mp hS).1
      exact (card_filter_powersetCard_subset S U t hu (hc.le.trans hs)).trans (by rw [hc])

theorem lift_restrict (U : Finset α) (bad : Finset α → Prop) [DecidablePred bad]
    (t s : ℕ) (b : ℝ) (hs : s ≤ t) (ht : t ≤ U.card)
    (hlocal : ∀ T ∈ U.powersetCard t,
      (((T.powersetCard s).filter bad).card : ℝ) / t.choose s ≤ b) :
    (((U.powersetCard s).filter bad).card : ℝ) / U.card.choose s ≤ b := by
  have hp : (0 : ℝ) < t.choose s := by exact_mod_cast Nat.choose_pos hs
  have hq : (0 : ℝ) < U.card.choose s := by exact_mod_cast Nat.choose_pos (hs.trans ht)
  have he : (0 : ℝ) < (U.card - s).choose (t - s) := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right ht s)
  rw [div_le_iff₀ hq, ← mul_le_mul_iff_left₀ he]
  calc
    _ = ∑ T ∈ U.powersetCard t, (((T.powersetCard s).filter bad).card : ℝ) := by
      exact_mod_cast (sum_card_restrict U bad t s hs).symm
    _ ≤ ∑ _T ∈ U.powersetCard t, b * t.choose s :=
      sum_le_sum (fun T hT => (div_le_iff₀ hp).mp (hlocal T hT))
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_powersetCard, mul_left_comm, ← Nat.cast_mul,
        Nat.choose_mul hs, Nat.cast_mul, mul_assoc]

/-- A bound for deleting `D` vertices from every `t`-set bounds a uniform
`(t - D)`-set of the entire host. -/
theorem lift_deletion (U : Finset α) (bad : Finset α → Prop) [DecidablePred bad]
    (t D : ℕ) (b : ℝ) (hD : D ≤ t) (ht : t ≤ U.card)
    (hlocal : ∀ T ∈ U.powersetCard t,
      (((T.powersetCard D).filter (fun A => bad (T \ A))).card : ℝ) / T.card.choose D ≤ b) :
    (((U.powersetCard (t - D)).filter bad).card : ℝ) / U.card.choose (t - D) ≤ b := by
  apply lift_restrict U bad t (t - D) b (Nat.sub_le _ _) ht
  intro T hT
  have hc := (mem_powersetCard.mp hT).2
  have h := hlocal T hT
  rw [card_delete T bad D (hD.trans_eq hc.symm), hc] at h
  rwa [Nat.choose_symm hD]


end Erdos77Sampling
end

section
/-! A deterministic choice of the most informative scale for a random restriction. -/
namespace RamseyIntervals

/-- Number of vertices above R(k)-1 retained before the final uniform restriction. -/
def excess (R : ℕ → ℕ) (k : ℕ) : ℕ :=
  min (R (k+1) - R k) (R k / (16*k) + 1)

theorem omission_bound (R : ℕ → ℕ) (k : ℕ) :
    16*k*(excess R k - 1) ≤ R k := by
  have h : excess R k ≤ R k / (16*k) + 1 := min_le_right _ _
  exact (Nat.mul_le_mul_left _ (Nat.sub_le_of_le_add h)).trans
    (Nat.mul_div_le _ _)

/-- Some scale no larger than K accounts for the final threshold up to a quadratic factor.
The recurrence controls a capped step, while an uncapped step adds at most its excess. -/
theorem informative_scale (R : ℕ → ℕ) (h2 : R 2 = 2) (h3 : 3 ≤ R 3)
    (hg : ∀ k, 2 ≤ k → R (k+1) ≤ 2*k*R k) (K : ℕ) (hK : 2 ≤ K) :
    ∃ i, 2 ≤ i ∧ i ≤ K ∧ R (K+1) ≤ 32*K^2*excess R i := by
  induction K, hK using Nat.le_induction with
  | base =>
    have h := hg 2 (by decide)
    have he : 1 ≤ excess R 2 := by
      unfold excess
      apply le_min
      · change 1 ≤ R 3 - R 2
        omega
      · omega
    refine ⟨2, le_rfl, le_rfl, ?_⟩
    norm_num [h2] at h ⊢
    omega
  | succ K hK ih =>
    let k := K+1
    have hk : 2 ≤ k := by omega
    obtain ⟨i,hi,hiK,hbound⟩ := ih
    change ∃ i, 2 ≤ i ∧ i ≤ k ∧ R (k+1) ≤ 32*k^2*excess R i
    by_cases hcap : R k / (16*k) + 1 ≤ R (k+1) - R k
    · have he : excess R k = R k / (16*k) + 1 := min_eq_right hcap
      have hR : R k ≤ 16*k*excess R k := by
        have hm := Nat.mod_lt (R k) (show 0 < 16*k by omega)
        have hd := Nat.mod_add_div (R k) (16*k)
        rw [he, mul_add, mul_one]
        omega
      refine ⟨k,hk,le_rfl,?_⟩
      calc
        R (k+1) ≤ 2*k*R k := hg k hk
        _ ≤ 2*k*(16*k*excess R k) := Nat.mul_le_mul_left _ hR
        _ = 32*k^2*excess R k := by ring
    · have he : excess R k = R (k+1) - R k := min_eq_left (by omega)
      let B := max (excess R i) (excess R k)
      have hx : R (k+1) ≤ 32*k^2*B := calc
        R (k+1) ≤ R k + excess R k := by omega
        _ ≤ 32*K^2*B + B :=
          Nat.add_le_add (hbound.trans (Nat.mul_le_mul_left _ (le_max_left _ _)))
            (le_max_right _ _)
        _ = (32*K^2+1)*B := by ring
        _ ≤ 32*k^2*B := Nat.mul_le_mul_right _ (by dsimp [k]; nlinarith)
      rcases le_total (excess R i) (excess R k) with h|h
      · exact ⟨k,hk,le_rfl,by simpa [B,max_eq_right h] using hx⟩
      · exact ⟨i,hi,by omega,by simpa [B,max_eq_left h] using hx⟩

end RamseyIntervals
end

section
/-! Uniform deletion preserves at least half of a disjoint packing with high probability. -/
open Finset RamseyPacking Erdos77Deletion
namespace PackingTail

theorem geometric_bound (s k D N r : ℕ) (hN : 0 < N)
    (hD : 16*k*D ≤ N) (hr : s ≤ 2*r) :
    (s.choose r : ℝ)*k^r*((D:ℝ)/N)^r ≤ (1/2:ℝ)^s := by
  have hp : (0:ℝ) < N := by exact_mod_cast hN
  have hc : (s.choose r : ℝ) ≤ (2:ℝ)^s := by exact_mod_cast Nat.choose_le_two_pow s r
  have hm : (k:ℝ)*((D:ℝ)/N) ≤ 1/16 := by
    rw [← mul_div_assoc, div_le_iff₀ hp]
    have he : (16:ℝ)*k*D ≤ N := by exact_mod_cast hD
    linarith
  calc
    (s.choose r : ℝ)*k^r*((D:ℝ)/N)^r = (s.choose r : ℝ)*((k:ℝ)*((D:ℝ)/N))^r := by rw [mul_pow, mul_assoc]
    _ ≤ (2:ℝ)^s*(1/16:ℝ)^r := by gcongr
    _ = (2:ℝ)^s*(1/4:ℝ)^(2*r) := by rw [pow_mul]; norm_num
    _ ≤ (2:ℝ)^s*(1/4:ℝ)^s := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr) (by positivity)
    _ = (1/2:ℝ)^s := by rw [← mul_pow]; norm_num

variable {α : Type*} [DecidableEq α] (good : Finset α → Prop)

theorem survivors {U A : Finset α} {S : Finset (Finset α)} {k : ℕ}
    (hS : Packing good U k S) :
    Packing good (U \ A) k (S \ hit S A) := by
  constructor
  · intro B hB
    obtain ⟨hB,hmiss⟩ := mem_sdiff.mp hB
    obtain ⟨hu,hk,hgood⟩ := hS.1 B hB
    refine ⟨?_,hk,hgood⟩
    intro x hx
    exact mem_sdiff.mpr ⟨hu hx, fun ha => hmiss (mem_filter.mpr ⟨hB,x,mem_inter.mpr ⟨hx,ha⟩⟩)⟩
  · intro B hb C hc hn
    exact hS.2 (mem_sdiff.mp hb).1 (mem_sdiff.mp hc).1 hn

/-- Failure to have a packing whose size, multiplied by w, reaches the target B. -/
def small (k w B : ℕ) (U : Finset α) : Prop :=
  ¬ ∃ F, Packing good U k F ∧ B ≤ w*F.card

open Classical in
theorem small_probability {U : Finset α} {k D B w : ℕ} {S : Finset (Finset α)}
    (hn : 0 < U.card) (hd : D ≤ U.card) (hratio : 16*k*D ≤ U.card)
    (hS : Packing good U k S) (hB : B ≤ w*S.card) :
    (((U.powersetCard D).filter (fun A => small good k (2*w) B (U \ A))).card : ℝ) /
      U.card.choose D ≤ (1/2:ℝ)^S.card := by
  let r := S.card/2+1
  have hs : S ⊆ U.powersetCard k := by
    intro b hb; exact mem_powersetCard.mpr ⟨(hS.1 b hb).1,(hS.1 b hb).2.1⟩
  have sub : (U.powersetCard D).filter (fun A => small good k (2*w) B (U \ A)) ⊆
      (U.powersetCard D).filter (fun A => r ≤ (hit S A).card) := by
    intro A hA
    obtain ⟨hA,hbad⟩ := mem_filter.mp hA
    refine mem_filter.mpr ⟨hA,?_⟩
    by_contra! h
    have hc : S.card ≤ 2*(S \ hit S A).card := by
      rw [card_sdiff_of_subset (show hit S A ⊆ S from filter_subset _ _)]
      dsimp [r] at h
      omega
    exact hbad ⟨_,survivors good hS,hB.trans (by nlinarith [Nat.mul_le_mul_left w hc])⟩
  have bound := probability_hit_tail U S D k r hs hS.2 hd
  refine (le_trans ?_ bound).trans (geometric_bound _ _ _ _ _ hn hratio (by dsimp [r]; omega))
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card sub) (by positivity)

end PackingTail
end

section
/-! Disjoint monochromatic cliques in restrictions at the actual Ramsey threshold. -/
open Classical SimpleGraph RamseyPacking RamseyIntervals PackingTail Finset
namespace Threshold

local notation "R" => diagonalRamsey
variable {V : Type*} [DecidableEq V]

/-- Number of vertices above the avoiding threshold chosen at scale i. -/
abbrev extra (i : ℕ) := excess R i

/-- A sampled coloring fails if no disjoint family realizes the lower bound. -/
def shortfall (G : SimpleGraph V) (K i : ℕ) (T : Finset V) : Prop :=
  small (fun t => G.IsNClique i t ∨ Gᶜ.IsNClique i t) i (64*K^3) (R (K+1)) T

theorem select_scale (K : ℕ) (hK : 2 ≤ K) :
    ∃ i, 2 ≤ i ∧ i ≤ K ∧ 0 < extra i ∧ R (K+1) ≤ 32*K^2*extra i := by
  obtain ⟨i, hi, hiK, he⟩ := informative_scale R RamseyGrowth.two (RamseyGrowth.lower 3)
    (fun k hk => RamseyGrowth.step k (by omega)) K hK
  refine ⟨i,hi,hiK,?_,he⟩
  change R (K+1) ≤ 32*K^2*extra i at he
  have hp := RamseyGrowth.lower (K+1)
  by_contra! h
  rw [show extra i = 0 by omega, mul_zero] at he
  omega

/-- Conditional estimate on every intermediate host. The ceiling is natural-number division. -/
theorem intermediate (G : SimpleGraph V) (K i : ℕ) (hi : 2 ≤ i) (hiK : i ≤ K)
    (he : 0 < extra i) (hw : R (K+1) ≤ 32*K^2*extra i)
    (T : Finset V) (hT : T.card = R i + (extra i - 1)) :
    (((T.powersetCard (extra i - 1)).filter (fun A => shortfall G K i (T \ A))).card : ℝ) /
      T.card.choose (extra i - 1) ≤ (1/2:ℝ)^(R (K+1) ⌈/⌉ (32*K^3)) := by
  let good := fun t : Finset V => G.IsNClique i t ∨ Gᶜ.IsNClique i t
  have hl := RamseyGrowth.lower i
  obtain ⟨S,hS,hcount⟩ := greedy (m := R i - 1) (k := i) good (by omega) T (by
    intro u hu huc
    obtain ⟨t, ht, h⟩ := host_hit G i u (by omega)
    exact ⟨t, ht, h.elim (fun a => a.card_eq) (fun b => b.card_eq), h⟩)
  have hsize : extra i ≤ i*S.card := by omega
  have hlarge : R (K+1) ≤ 32*K^3*S.card := calc
    R (K+1) ≤ 32*K^2*extra i := hw
    _ ≤ 32*K^2*(K*S.card) :=
      Nat.mul_le_mul_left _ (hsize.trans (Nat.mul_le_mul_right _ hiK))
    _ = 32*K^3*S.card := by ring
  have hK : 0<K := by omega
  have hceil : R (K+1) ⌈/⌉ (32*K^3) ≤ S.card :=
    (ceilDiv_le_iff_le_mul (by positivity)).mpr hlarge
  have hratio : 16*i*(extra i - 1) ≤ T.card := (omission_bound R i).trans (by omega)
  have hb := small_probability good (w:=32*K^3) (B:=R (K+1)) (by omega)
    (by omega) hratio hS hlarge
  rw [show 2*(32*K^3)=64*K^3 by ring] at hb
  exact hb.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hceil)

/-- For each K one scale works uniformly for *every* graph on at least R(i+1)-1
vertices. A random R(i)-vertex induced subgraph has a large disjoint packing except
on a set of samples of exponentially small relative size. -/
theorem uniform_threshold_packing (K : ℕ) (hK : 2 ≤ K) :
    ∃ i, 2 ≤ i ∧ i ≤ K ∧ R i ≤ R (i+1)-1 ∧ R (K+1) ≤ 32*K^2*extra i ∧
      ∀ (α : Type u) [DecidableEq α] (G : SimpleGraph α) (U : Finset α),
      R (i+1)-1 ≤ U.card →
      (((U.powersetCard (R i)).filter (shortfall G K i)).card : ℝ) /
        U.card.choose (R i) ≤ (1/2:ℝ)^(R (K+1) ⌈/⌉ (32*K^3)) := by
  obtain ⟨i,hi,hiK,he,hw⟩ := select_scale K hK
  have hbounds : extra i ≤ R (i+1) - R i := min_le_left _ _
  refine ⟨i,hi,hiK,by omega,hw,?_⟩
  intro α inst G U hU
  let D := extra i - 1
  let t := R i + D
  have hp := Erdos77Sampling.lift_deletion U (shortfall G K i) t D
    ((1/2:ℝ)^(R (K+1) ⌈/⌉ (32*K^3))) (by dsimp [t];omega)
    (by dsimp [t,D];omega) (fun T hT => intermediate G K i hi hiK he hw T (mem_powersetCard.mp hT).2)
  simpa [t] using hp

end Threshold
end

section
open Filter Topology

namespace RamseyPacking

variable {a b : ℕ → ℕ} {c d : ℕ}

/-- A polynomial majorant for the ratio disappears under taking nth roots. -/
theorem polynomial_root_ratio'
    (h : ∀ᶠ n in atTop, 1 ≤ a n ∧ a n ≤ b n ∧ b n ≤ c*n^d*a n) :
    Tendsto (fun n => ((b n : ℝ) / a n) ^ (1/(n:ℝ))) atTop (𝓝 1) := by
  have hp : Tendsto (fun n : ℕ => ((n:ℝ) ^ (1/(n:ℝ))) ^ (d+1)) atTop (𝓝 1) := by
    simpa only [one_pow, Function.comp_apply] using
      (tendsto_rpow_div.comp tendsto_natCast_atTop_atTop).pow (d+1)
  apply tendsto_const_nhds.squeeze' hp
  · filter_upwards [h] with n hn
    have ha : 0 < (a n : ℝ) := Nat.cast_pos.mpr hn.1
    apply Real.one_le_rpow _ (by positivity)
    exact (one_le_div ha).mpr (Nat.cast_le.mpr hn.2.1)
  · filter_upwards [h, eventually_ge_atTop c] with n hn hc
    have ha : 0 < (a n : ℝ) := Nat.cast_pos.mpr hn.1
    have hb : b n ≤ n^(d+1) * a n := by
      rw [pow_succ']
      exact hn.2.2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))
    rw [Real.rpow_pow_comm (Nat.cast_nonneg n)]
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    apply (div_le_iff₀ ha).mpr
    exact_mod_cast hb

theorem polynomial_root_ratio
    (h : ∀ᶠ n in atTop, 1 ≤ a n ∧ a n ≤ b n ∧ b n ≤ c*n^d*a n) :
    Tendsto (fun n => ((a n : ℝ) / b n) ^ (1/(n:ℝ))) atTop (𝓝 1) := by
  have ht := (polynomial_root_ratio' h).inv₀ one_ne_zero
  rw [inv_one] at ht
  refine ht.congr fun n => ?_
  rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), inv_div]

private theorem root_transfer (L : ℝ) (ha : ∀ᶠ n in atTop, 0 < a n)
    (hr : Tendsto (fun n => ((b n : ℝ) / a n) ^ (1/(n:ℝ))) atTop (𝓝 1))
    (ht : Tendsto (fun n => (a n : ℝ) ^ (1/(n:ℝ))) atTop (𝓝 L)) :
    Tendsto (fun n => (b n : ℝ) ^ (1/(n:ℝ))) atTop (𝓝 L) := by
  have hm := hr.mul ht
  rw [one_mul] at hm
  apply hm.congr'
  filter_upwards [ha] with n hn
  have hp : 0 < (a n : ℝ) := Nat.cast_pos.mpr hn
  rw [Real.div_rpow (Nat.cast_nonneg _) hp.le, div_mul_cancel₀ _ (by positivity)]

/-- Sequences comparable up to polynomial factors have the same finite root limits. -/
theorem polynomial_root_iff
    (h : ∀ᶠ n in atTop, 1 ≤ a n ∧ a n ≤ b n ∧ b n ≤ c*n^d*a n) (L : ℝ) :
    Tendsto (fun n => (a n : ℝ) ^ (1/(n:ℝ))) atTop (𝓝 L) ↔
    Tendsto (fun n => (b n : ℝ) ^ (1/(n:ℝ))) atTop (𝓝 L) :=
  ⟨root_transfer L (h.mono fun _ hn => hn.1) (polynomial_root_ratio' h),
   root_transfer L (h.mono fun _ hn => hn.1.trans hn.2.1) (polynomial_root_ratio h)⟩

end RamseyPacking
end

section
/-! The median guarantee for disjoint cliques at randomly sampled Ramsey thresholds. -/
open Classical SimpleGraph RamseyPacking PackingTail Finset Filter
open scoped Topology
namespace Threshold

local notation "R" => diagonalRamsey

theorem ramsey_mono : Monotone R := by
  intro a b hab
  apply Nat.sInf_le
  intro G
  obtain ⟨t, ht, h|h⟩ := host_hit G b Finset.univ (by simp)
  · obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq (show a ≤ t.card by rw [h.card_eq]; exact hab)
    have H : G.IsNClique a s := ⟨h.isClique.subset hs, hc⟩
    exact Or.inl ((not_cliqueFree_iff_top_isContained _).mp H.not_cliqueFree)
  · obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq (show a ≤ t.card by rw [h.card_eq]; exact hab)
    have H : Gᶜ.IsNClique a s := ⟨h.isClique.subset hs, hc⟩
    exact Or.inr ((not_cliqueFree_iff_top_isContained _).mp H.not_cliqueFree)

/-- Uniform median condition, quantified over every finite labelled host large enough
to sample R(i) vertices and at least as large as an extremal (i+1)-avoiding graph. -/
def guaranteed (i q : ℕ) : Prop :=
  ∀ n : ℕ, R i ≤ n → R (i+1)-1 ≤ n → ∀ G : SimpleGraph (Fin n),
    (((univ.powersetCard (R i)).filter
      (small (fun t => G.IsNClique i t ∨ Gᶜ.IsNClique i t) i 1 q)).card : ℝ) /
      n.choose (R i) ≤ 1/2

def median (i : ℕ) := Nat.findGreatest (guaranteed i) (R i)

/-- Largest median guarantee at a scale from 2 through K. -/
def record (K : ℕ) := (Icc 2 K).sup median

theorem record_bound (K : ℕ) (hK : 2 ≤ K) :
    1 ≤ record K ∧ record K ≤ R K ∧ R (K+1) ≤ 64*K^3*record K := by
  obtain ⟨i,hi,hiK,_,he,h⟩ := uniform_threshold_packing.{0} K hK
  have hpos : 0 < 64*K^3 := by positivity
  have hnext : 0 < R (K+1) := by have := RamseyGrowth.lower (K+1); omega
  let q := R (K+1) ⌈/⌉ (64*K^3)
  have hq : 1 ≤ q := by
    have hu := (ceilDiv_le_iff_le_mul hpos).mp (show R (K+1) ⌈/⌉ (64*K^3) ≤ q from le_rfl)
    by_contra! hh
    rw [show q=0 by omega, mul_zero] at hu
    omega
  have hqi : q ≤ R i := by
    apply (ceilDiv_le_iff_le_mul hpos).mpr
    have hr : 0 < R i := by have := RamseyGrowth.lower i; omega
    have hei : extra i ≤ R i :=
      (min_le_right _ _).trans (Nat.div_lt_self hr (by omega))
    have hp : 32*K^2 ≤ 64*K^3 := by nlinarith [show 0 ≤ K^2*(K-1) by positivity]
    exact he.trans (Nat.mul_le_mul hp hei)
  have hpower : 1 ≤ R (K+1) ⌈/⌉ (32*K^3) := by
    by_contra! hh
    have hc : R (K+1) ⌈/⌉ (32*K^3) ≤ 0 := by omega
    have hb := (ceilDiv_le_iff_le_mul (show 0<32*K^3 by positivity)).mp hc
    omega
  have hgood : guaranteed i q := by
    intro n hn hn' G
    have hp := h (Fin n) G univ (by simpa using hn')
    have eqn : small (fun t => G.IsNClique i t ∨ Gᶜ.IsNClique i t) i 1 q =
        shortfall G K i := by
      funext T
      simp [shortfall,small,q,ceilDiv_le_iff_le_mul hpos]
    rw [eqn]
    simp only [card_univ, Fintype.card_fin] at hp
    exact hp.trans (by simpa using (pow_le_pow_of_le_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) hpower))
  have hmed : q ≤ median i := Nat.le_findGreatest hqi hgood
  have hrec : q ≤ record K := hmed.trans (le_sup (mem_Icc.mpr ⟨hi,hiK⟩))
  refine ⟨hq.trans hrec,?_,(ceilDiv_le_iff_le_mul hpos).mp hrec⟩
  exact Finset.sup_le fun j hj => (Nat.findGreatest_le _).trans (ramsey_mono (mem_Icc.mp hj).2)

theorem polynomial_sandwich :
    ∀ᶠ n in atTop, 1 ≤ record n ∧ record n ≤ R n ∧ R n ≤ 64*n^3*record n := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨a,b,c⟩ := record_bound n hn
  exact ⟨a,b,(ramsey_mono (Nat.le_succ n)).trans c⟩

/-- Equivalence for any proposed value of the limit in Erdős Problem 77. -/
theorem ramsey_root_iff (L : ℝ) :
    Tendsto (fun n : ℕ => (R n : ℝ) ^ (1/(n:ℝ))) atTop (𝓝 L) ↔
    Tendsto (fun n : ℕ => (record n : ℝ) ^ (1/(n:ℝ))) atTop (𝓝 L) :=
  (polynomial_root_iff polynomial_sandwich L).symm

end Threshold
end

section
/-! A bound on adjacent ratios through K gives a quadratic packing estimate.
The ratio hypothesis concerns only the indices from 2 through K. -/
noncomputable section
namespace RamseyIntervals

theorem informative_scale_ratio (R : ℕ → ℕ) (h2 : R 2 = 2) (h3 : 3 ≤ R 3)
    (C K : ℕ) (hC : 1 ≤ C) (hK : 2 ≤ K)
    (hg : ∀ k, 2 ≤ k → k ≤ K → R (k+1) ≤ C*R k) :
    ∃ i, 2 ≤ i ∧ i ≤ K ∧ R (K+1) ≤ 16*C*K*excess R i := by
  induction K, hK using Nat.le_induction with
  | base =>
    have h := hg 2 (by decide) le_rfl
    have he : 1 ≤ excess R 2 := by
      unfold excess
      apply le_min
      · change 1 ≤ R 3 - R 2
        omega
      · omega
    refine ⟨2, le_rfl, le_rfl, ?_⟩
    change R 3 ≤ C * R 2 at h
    rw [h2] at h
    change R 3 ≤ 16*C*2*excess R 2
    nlinarith [Nat.mul_le_mul_left C he]
  | succ K hK ih =>
    let k := K+1
    have hk : 2 ≤ k := by omega
    obtain ⟨i,hi,hiK,hbound⟩ := ih (fun j hj hjK => hg j hj (by omega))
    change ∃ i, 2 ≤ i ∧ i ≤ k ∧ R (k+1) ≤ 16*C*k*excess R i
    by_cases hcap : R k / (16*k) + 1 ≤ R (k+1) - R k
    · have he : excess R k = R k / (16*k) + 1 := min_eq_right hcap
      have hR : R k ≤ 16*k*excess R k := by
        have hm := Nat.mod_lt (R k) (show 0 < 16*k by omega)
        have hd := Nat.mod_add_div (R k) (16*k)
        rw [he, mul_add, mul_one]
        omega
      refine ⟨k,hk,le_rfl,?_⟩
      calc
        R (k+1) ≤ C*R k := hg k hk le_rfl
        _ ≤ C*(16*k*excess R k) := Nat.mul_le_mul_left _ hR
        _ = 16*C*k*excess R k := by ring
    · have he : excess R k = R (k+1) - R k := min_eq_left (by omega)
      let B := max (excess R i) (excess R k)
      have hx : R (k+1) ≤ 16*C*k*B := calc
        R (k+1) ≤ R k + excess R k := by omega
        _ ≤ 16*C*K*B + B :=
          Nat.add_le_add (hbound.trans (Nat.mul_le_mul_left _ (le_max_left _ _)))
            (le_max_right _ _)
        _ = (16*C*K+1)*B := by ring
        _ ≤ 16*C*k*B := Nat.mul_le_mul_right _ (by dsimp [k]; nlinarith)
      rcases le_total (excess R i) (excess R k) with h|h
      · exact ⟨k,hk,le_rfl,by simpa [B,max_eq_right h] using hx⟩
      · exact ⟨i,hi,by omega,by simpa [B,max_eq_left h] using hx⟩

end RamseyIntervals

open Classical SimpleGraph RamseyPacking RamseyIntervals PackingTail Finset
namespace Threshold
local notation "R" => diagonalRamsey
variable {V : Type*} [DecidableEq V]

/-- A sampled coloring fails if no disjoint family realizes the lower bound. -/
def shortfall_ratio (G : SimpleGraph V) (C K i : ℕ) (T : Finset V) : Prop :=
  small (fun t => G.IsNClique i t ∨ Gᶜ.IsNClique i t) i (32*C*K^2) (R (K+1)) T

theorem select_scale_ratio (C K : ℕ) (hC : 1 ≤ C) (hK : 2 ≤ K)
    (hg : ∀ k, 2 ≤ k → k ≤ K → R (k+1) ≤ C*R k) :
    ∃ i, 2 ≤ i ∧ i ≤ K ∧ 0 < extra i ∧ R (K+1) ≤ 16*C*K*extra i := by
  obtain ⟨i, hi, hiK, he⟩ := informative_scale_ratio R RamseyGrowth.two (RamseyGrowth.lower 3)
    C K hC hK hg
  refine ⟨i,hi,hiK,?_,he⟩
  change R (K+1) ≤ 16*C*K*extra i at he
  have hp := RamseyGrowth.lower (K+1)
  by_contra! h
  rw [show extra i = 0 by omega, mul_zero] at he
  omega

/-- Conditional estimate on every intermediate host. The ceiling is natural-number division. -/
theorem intermediate_ratio (G : SimpleGraph V) (C K i : ℕ) (hC : 1 ≤ C) (hi : 2 ≤ i) (hiK : i ≤ K)
    (he : 0 < extra i) (hw : R (K+1) ≤ 16*C*K*extra i)
    (T : Finset V) (hT : T.card = R i + (extra i - 1)) :
    (((T.powersetCard (extra i - 1)).filter (fun A => shortfall_ratio G C K i (T \ A))).card : ℝ) /
      T.card.choose (extra i - 1) ≤ (1/2:ℝ)^(R (K+1) ⌈/⌉ (16*C*K^2)) := by
  let good := fun t : Finset V => G.IsNClique i t ∨ Gᶜ.IsNClique i t
  have hl := RamseyGrowth.lower i
  obtain ⟨S,hS,hcount⟩ := greedy (m := R i - 1) (k := i) good (by omega) T (by
    intro u hu huc
    obtain ⟨t, ht, h⟩ := host_hit G i u (by omega)
    exact ⟨t, ht, h.elim (fun a => a.card_eq) (fun b => b.card_eq), h⟩)
  have hsize : extra i ≤ i*S.card := by omega
  have hlarge : R (K+1) ≤ 16*C*K^2*S.card := calc
    R (K+1) ≤ 16*C*K*extra i := hw
    _ ≤ 16*C*K*(K*S.card) :=
      Nat.mul_le_mul_left _ (hsize.trans (Nat.mul_le_mul_right _ hiK))
    _ = 16*C*K^2*S.card := by ring
  have hK : 0<K := by omega
  have hceil : R (K+1) ⌈/⌉ (16*C*K^2) ≤ S.card :=
    (ceilDiv_le_iff_le_mul (by positivity)).mpr hlarge
  have hratio : 16*i*(extra i - 1) ≤ T.card := (omission_bound R i).trans (by omega)
  have hb := small_probability good (w:=16*C*K^2) (B:=R (K+1)) (by omega)
    (by omega) hratio hS hlarge
  rw [show 2*(16*C*K^2)=32*C*K^2 by ring] at hb
  exact hb.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hceil)

/-- For each K one scale works uniformly for *every* graph on at least R(i+1)-1
vertices. A random R(i)-vertex induced subgraph has a large disjoint packing except
on a set of samples of exponentially small relative size. -/
theorem uniform_threshold_packing_ratio (C K : ℕ) (hC : 1 ≤ C) (hK : 2 ≤ K)
    (hg : ∀ k, 2 ≤ k → k ≤ K → R (k+1) ≤ C*R k) :
    ∃ i, 2 ≤ i ∧ i ≤ K ∧ R i ≤ R (i+1)-1 ∧ R (K+1) ≤ 16*C*K*extra i ∧
      ∀ (α : Type u) [DecidableEq α] (G : SimpleGraph α) (U : Finset α),
      R (i+1)-1 ≤ U.card →
      (((U.powersetCard (R i)).filter (shortfall_ratio G C K i)).card : ℝ) /
        U.card.choose (R i) ≤ (1/2:ℝ)^(R (K+1) ⌈/⌉ (16*C*K^2)) := by
  obtain ⟨i,hi,hiK,he,hw⟩ := select_scale_ratio C K hC hK hg
  have hbounds : extra i ≤ R (i+1) - R i := min_le_left _ _
  refine ⟨i,hi,hiK,by omega,hw,?_⟩
  intro α inst G U hU
  let D := extra i - 1
  let t := R i + D
  have hp := Erdos77Sampling.lift_deletion U (shortfall_ratio G C K i) t D
    ((1/2:ℝ)^(R (K+1) ⌈/⌉ (16*C*K^2))) (by dsimp [t];omega)
    (by dsimp [t,D];omega) (fun T hT => intermediate_ratio G C K i hC hi hiK he hw T (mem_powersetCard.mp hT).2)
  simpa [t] using hp

end Threshold
end
end

end
#print axioms RamseyPacking.diagonal_packing
#print axioms Threshold.uniform_threshold_packing
#print axioms Threshold.record_bound
#print axioms Threshold.ramsey_root_iff
#print axioms Threshold.uniform_threshold_packing_ratio
