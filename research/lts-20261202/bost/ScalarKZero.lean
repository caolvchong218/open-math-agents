import KZero
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace BostKZero

/-- Integral rank of a complex idempotent. -/
def intRank {n : ℕ} (p : Idem ℂ n) : ℤ := Module.finrank ℂ (LinearMap.range p.val.toLin')

theorem cast_intRank {n : ℕ} (p : Idem ℂ n) : (intRank p : ℂ) = p.val.trace := by
  have he : IsIdempotentElem p.val.toLin' := by
    change p.val.toLin'.comp p.val.toLin' = p.val.toLin'
    rw [← Matrix.toLin'_mul, p.property]
  simpa [intRank] using ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr he).trace.symm

theorem continuous_intRank (n : ℕ) : Continuous (intRank : Idem ℂ n → ℤ) := by
  apply Complex.isClosedEmbedding_intCast.isInducing.continuous_iff.mpr
  change Continuous fun p : Idem ℂ n => (intRank p : ℂ)
  simp only [cast_intRank, Matrix.trace]
  fun_prop

theorem intRank_path {n : ℕ} {p q : Idem ℂ n} (h : Path p q) : intRank p = intRank q := by
  have he := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
    ((continuous_intRank n).comp h.continuous) (x := 0) (y := 1)
  simpa using he

theorem intRank_zero (n : ℕ) : intRank (zeroIdem ℂ n) = 0 := by
  apply Int.cast_injective (α := ℂ)
  rw [cast_intRank]; simp [zeroIdem]

theorem intRank_block {m n : ℕ} (p : Idem ℂ m) (q : Idem ℂ n) :
    intRank (block p q) = intRank p + intRank q := by
  apply Int.cast_injective (α := ℂ)
  simp only [Int.cast_add, cast_intRank]
  change (∑ i : Fin (m+n), Matrix.fromBlocks p.val 0 0 q.val (finSumFinEquiv.symm i) (finSumFinEquiv.symm i)) = _
  rw [Equiv.sum_comp finSumFinEquiv.symm (fun i => Matrix.fromBlocks p.val 0 0 q.val i i)]
  simp [Fintype.sum_sum_type, Matrix.trace]

/-- The integral rank homomorphism on topological K₀ of the complex numbers. -/
def rankHom : K0 ℂ →+ ℤ := Classical.choose (existsUnique_lift
  (fun _ p => intRank p) intRank_zero (fun _ _ h => intRank_path h) (fun p q => intRank_block p q)).exists

@[simp] theorem rankHom_ofIdem {n : ℕ} (p : Idem ℂ n) : rankHom (ofIdem p) = intRank p :=
  Classical.choose_spec (existsUnique_lift (fun _ q => intRank q) intRank_zero
    (fun _ _ h => intRank_path h) (fun q r => intRank_block q r)).exists n p

def unitClass (A : Type*) [NormedRing A] : K0 A := ofIdem (n := 1) ⟨1,one_mul _⟩

theorem rankHom_unit : rankHom (unitClass ℂ) = 1 := by
  rw [unitClass, rankHom_ofIdem]
  apply Int.cast_injective (α := ℂ)
  rw [cast_intRank]; simp

end BostKZero
#print axioms BostKZero.rankHom_unit
