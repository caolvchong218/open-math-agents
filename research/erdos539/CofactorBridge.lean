/-
Copyright 2026 Kenta Kitamura
SPDX-License-Identifier: Apache-2.0

Modified from Erdos539Dimension.lean and Erdos539Unconditional.lean
in KitaKen1/erdos-539-sqrt-disproof commit 78e0a02a462321e110c182b58e48dbbb8280ad4b.
Retain the unrounded real dimension bound and the upper bound on cardinality.
-/
import Erdos539Dimension

namespace CofactorBridge
open Module Submodule Erdos539Geometry Erdos539Dimension
open scoped Pointwise
noncomputable section

theorem small_dimension_exact {ι : Type*} [Fintype ι]
    (F : Finset (ι → ℤ)) (hF : F.Nonempty) (K : ℝ)
    (hDiff : ((integerDifferences F).card : ℝ) ≤ K * F.card) :
    ∃ m : ℕ, (m : ℝ) ≤ (40 / Real.log 2) * Real.log K ∧
      ∃ B : Finset (Fin m → ℝ), B.Nonempty ∧
        K ^ (-17 : ℝ) * F.card ≤ B.card ∧ B.card ≤ F.card ∧
        (posDiff B).card ≤ (integerPositiveDifferences F).card := by
  classical
  let : DecidableEq (ι → ℤ) := Classical.decEq _
  let : DecidableEq (ι → ℝ) := Classical.decEq _
  have hDiffSet : (Nat.card ((F : Set (ι → ℤ)) - (F : Set (ι → ℤ))) : ℝ) ≤
      K * Nat.card (F : Set (ι → ℤ)) := by
    simpa only [← integerDifferences_coe, Nat.card_coe_set_eq,
      Set.ncard_coe_finset] using hDiff
  obtain ⟨S, hSF, hScard, hSdim⟩ := weak_PFR_int hF hDiffSet
  have hfinite : S.Finite := F.finite_toSet.subset hSF
  let T : Finset (ι → ℤ) := hfinite.toFinset
  have hT : (T : Set (ι → ℤ)) = S := hfinite.coe_toFinset
  have hTF : T ⊆ F := by
    intro x hx
    exact hSF (by simpa only [← hT, Finset.mem_coe] using hx)
  have hK : 0 < K := by
    obtain ⟨x, hx⟩ := hF
    have hzero : (0 : ι → ℤ) ∈ integerDifferences F := by
      change (0 : ι → ℤ) ∈ (integerDifferences F : Set (ι → ℤ))
      rw [integerDifferences_coe]
      exact Set.mem_sub.mpr ⟨x, hx, x, hx, sub_self x⟩
    have hcardpos : (0 : ℝ) < (integerDifferences F).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨0, hzero⟩
    have hprodpos := lt_of_lt_of_le hcardpos hDiff
    nlinarith [show (0 : ℝ) ≤ F.card by positivity]
  have hTcard : K ^ (-17 : ℝ) * F.card ≤ T.card := by
    simpa only [← hT, Nat.card_coe_set_eq, Set.ncard_coe_finset] using hScard
  have hTnonempty : T.Nonempty := by
    apply Finset.card_pos.mp
    have hFp : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
    have hTp : (0 : ℝ) < T.card :=
      lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hK _) hFp) hTcard
    exact_mod_cast hTp
  obtain ⟨m, hm, c, hc⟩ := exists_int_coordinate_projection S
  have hmbound : (m : ℝ) ≤ (40 / Real.log 2) * Real.log K := by
    exact le_trans (by exact_mod_cast hm) hSdim
  let : DecidableEq (Fin m → ℤ) := Classical.decEq _
  let : DecidableEq (Fin m → ℝ) := Classical.decEq _
  let U := T.image (fun x => x ∘ c)
  let B := U.image integerToReal
  have hUcard : U.card = T.card := Finset.card_image_of_injOn (by
    simpa only [hT, Function.comp_def] using hc)
  have hBcard : B.card = T.card := by
    exact (integerToReal_image_card U).trans hUcard
  refine ⟨m, hmbound, B, ?_, ?_, ?_, ?_⟩
  · exact (hTnonempty.image _).image _
  · simpa only [hBcard] using hTcard
  · rw [hBcard]; exact Finset.card_le_card hTF
  · have hB : B = (T.image integerToReal).image (fun x => x ∘ c) := by
      simp only [B, U, Finset.image_image]
      rfl
    rw [hB]
    calc
      (posDiff ((T.image integerToReal).image (fun x => x ∘ c))).card =
          ((posDiff (T.image integerToReal)).image (fun x => x ∘ c)).card := by
        exact congrArg Finset.card (posDiff_image_comp (T.image integerToReal) c)
      _ ≤
          (posDiff (T.image integerToReal)).card := Finset.card_image_le
      _ ≤ (posDiff (F.image integerToReal)).card :=
        Finset.card_le_card (posDiff_mono (Finset.image_subset_image hTF))
      _ = (integerPositiveDifferences F).card :=
        realPositiveDifferences_integerToReal_image_card F


theorem reduction (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (hN : 2 ≤ A.card) :
    let K : ℝ := ((cofactors A).card : ℝ)^2 / A.card
    ∃ d : ℕ, (d : ℝ) ≤ (40 / Real.log 2) * Real.log K ∧
      ∃ B : Finset (Fin d → ℝ), B.Nonempty ∧
        K ^ (-17 : ℝ) * A.card ≤ B.card ∧ B.card ≤ A.card ∧
        (posDiff B).card ≤ (cofactors A).card := by
  classical
  let K : ℝ := ((cofactors A).card : ℝ)^2 / A.card
  let F := integerExponentSet A
  have hFcard : F.card = A.card := integerExponentSet_card hA
  have hF : F.Nonempty := Finset.card_pos.mp (by rw [hFcard]; omega)
  have hDiff : ((integerDifferences F).card : ℝ) ≤ K * F.card := by
    have h := integerDifferences_integerExponentSet_card_le hA
    have h' : ((integerDifferences F).card : ℝ) ≤ ((cofactors A).card : ℝ)^2 := by
      exact_mod_cast h
    have hn : (A.card : ℝ) ≠ 0 := by exact_mod_cast (show A.card ≠ 0 by omega)
    simpa only [hFcard, K, div_mul_cancel₀ _ hn] using h'
  obtain ⟨m,hm,B,hB,hBcard,hBupper,hBdiff⟩ := small_dimension_exact F hF K hDiff
  refine ⟨m,hm,B,hB,?_,?_,?_⟩
  · simpa only [hFcard, K] using hBcard
  · simpa only [hFcard] using hBupper
  · exact hBdiff.trans_eq (integerPositiveDifferences_integerExponentSet_card hA)

#print axioms reduction
end
end CofactorBridge
