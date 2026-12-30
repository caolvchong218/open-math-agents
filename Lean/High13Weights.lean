import High13MinCore
import High13Triangles
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

namespace E151Next.Dense
open SimpleGraph Finset E151Bounded OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (E : SimpleGraph (Fin n))

/-- Extend edge weights by zero to all ordered pairs. -/
noncomputable def val (w : ↥E.edgeFinset → ℚ) (a b : Fin n) : ℚ :=
  if h : E.Adj a b then w ⟨s(a,b), by simpa using h⟩ else 0

lemma rev (w : ↥E.edgeFinset → ℚ) (a b : Fin n) : val E w a b = val E w b a := by
  by_cases h : E.Adj a b
  · rw [val, val, dif_pos h, dif_pos h.symm]
    apply congrArg w
    exact Subtype.ext Sym2.eq_swap
  simp [val,h,show ¬ E.Adj b a from fun e => h e.symm]

/-- Each triangle imposes one linear equation, written symmetrically
as a sum over its ordered pairs. -/
noncomputable def triMap : (↥E.edgeFinset → ℚ) →ₗ[ℚ] (↥(E.cliqueFinset 3) → ℚ) where
  toFun w t := ∑ a ∈ t.val, ∑ b ∈ t.val, val E w a b
  map_add' w z := by
    ext t
    simp only [Pi.add_apply,← sum_add_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    unfold val
    split <;> simp
  map_smul' r w := by
    ext t
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    unfold val
    split <;> simp

lemma triangle_sum (w : ↥E.edgeFinset → ℚ) (zero : triMap E w = 0)
    {a b c : Fin n} (ab : E.Adj a b) (ac : E.Adj a c) (bc : E.Adj b c) :
    val E w a b + val E w a c + val E w b c = 0 := by
  let t : ↥(E.cliqueFinset 3) := ⟨{a,b,c},mem_cliqueFinset_iff.mpr
    (is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩)⟩
  have h : (∑ x ∈ ({a,b,c} : Finset (Fin n)), ∑ y ∈ ({a,b,c} : Finset (Fin n)),
      val E w x y) = 0 := congrFun zero t
  have diag (x : Fin n) : val E w x x = 0 := by simp [val]
  simp [ab.ne,ac.ne,bc.ne,diag] at h
  rw [rev E w b a,rev E w c a,rev E w c b] at h
  linarith

end E151Next.Dense
#print axioms E151Next.Dense.triangle_sum
