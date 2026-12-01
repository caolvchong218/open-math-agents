import CommonStage
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section
namespace BostStableK1

variable {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A]

/-- Left multiplication detects the spectrum in any finite-dimensional complex algebra. -/
theorem finite_algebra_spectrum (a : A) : (spectrum ℂ a).Finite := by
  apply (Module.End.finite_spectrum (Algebra.lmul ℂ A a)).subset
  intro z hz
  rw [spectrum.mem_iff] at hz ⊢
  rwa [← (Algebra.lmul ℂ A).commutes z, ← map_sub, Algebra.lmul_isUnit_iff]

variable [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul ℂ A]

/-- In a finite-dimensional complex algebra an invertible point can be joined to the identity
along its complex affine line, which has at most finitely many singular points. -/
theorem joined_one_unit (a : {a : A // IsUnit a}) : Joined (⟨1,isUnit_one⟩ : {a : A // IsUnit a}) a := by
  let b := 1-a.val
  let f (z : ℂ) : A := 1-z • b
  let bad := {z : ℂ | ¬IsUnit (f z)}
  have hf0 : f 0 = 1 := by simp [f]
  have hf1 : f 1 = a.val := by simp [f,b]
  have hfin : bad.Finite := by
    apply ((finite_algebra_spectrum b).preimage (f := fun z : ℂ => z⁻¹) inv_injective.injOn).subset
    intro z hz
    change z⁻¹ ∈ spectrum ℂ b
    by_contra hn
    have hunit := spectrum.notMem_iff.mp hn
    have hz0 : z ≠ 0 := by intro e; subst z; exact hz (hf0 ▸ isUnit_one)
    apply hz
    have eq : f z = (algebraMap ℂ A z) * (algebraMap ℂ A z⁻¹ - b) := by
      rw [mul_sub, ← map_mul, mul_inv_cancel₀ hz0, map_one, ← Algebra.smul_def]
    rw [eq]
    exact ((isUnit_iff_ne_zero.mpr hz0).map (algebraMap ℂ A)).mul hunit
  obtain ⟨p,hp⟩ := (hfin.countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)).joinedIn (x := 0) (y := 1)
    (by change ¬¬IsUnit (f 0); rw [hf0]; simp) (by change ¬¬IsUnit (f 1); rw [hf1]; exact not_not_intro a.property)
  refine ⟨{ toFun := fun t => ⟨f (p t),not_not.mp (hp t)⟩
            continuous_toFun := Continuous.subtype_mk (continuous_const.sub (p.continuous.smul continuous_const)) _
            source' := Subtype.ext ((congrArg f p.source).trans hf0)
            target' := Subtype.ext ((congrArg f p.target).trans hf1) }⟩

/-- Every stable class of invertible matrices over a finite-dimensional complex algebra agrees. -/
theorem subsingleton_finite_K1 : Subsingleton (K1 A) := by
  constructor
  intro x y
  refine Quot.inductionOn x ?_
  intro u
  refine Quot.inductionOn y ?_
  intro v
  apply (class_eq_iff_common u v).mpr
  let k := max u.1 v.1
  let hu : u.1 ≤ k := le_max_left _ _
  let hv : v.1 ≤ k := le_max_right _ _
  exact ⟨k, hu, hv, (joined_one_unit (padTo hu u.2)).symm.trans (joined_one_unit (padTo hv v.2))⟩

end BostStableK1

#print axioms BostStableK1.joined_one_unit
#print axioms BostStableK1.subsingleton_finite_K1
