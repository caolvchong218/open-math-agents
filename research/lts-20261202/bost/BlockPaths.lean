import CommonStage
import Mathlib.Analysis.Normed.Ring.Basic

import Mathlib

/-! Elementary block paths underlying the commutative stable K₁ product. -/
noncomputable section
namespace BostStableK1
open Matrix
variable {A : Type*} [Ring A] [TopologicalSpace A]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev GLAt (A : Type*) [Ring A] (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  {x : Matrix ι ι A // IsUnit x}

def idGL : GLAt A ι := ⟨1,isUnit_one⟩
def timesGL (x y : GLAt A ι) : GLAt A ι := ⟨x.val*y.val,x.property.mul y.property⟩
def inverseGL (x : GLAt A ι) : GLAt A ι := ⟨↑x.property.unit⁻¹,x.property.unit⁻¹.isUnit⟩

omit [TopologicalSpace A] in
@[simp] theorem id_timesGL (x : GLAt A ι) : timesGL idGL x=x := Subtype.ext (one_mul _)
omit [TopologicalSpace A] in
@[simp] theorem timesGL_id (x : GLAt A ι) : timesGL x idGL=x := Subtype.ext (mul_one _)
omit [TopologicalSpace A] in
theorem timesGL_assoc (x y z : GLAt A ι) :
    timesGL (timesGL x y) z=timesGL x (timesGL y z) := Subtype.ext (mul_assoc _ _ _)
omit [TopologicalSpace A] in
@[simp] theorem timesGL_inverse (x : GLAt A ι) : timesGL x (inverseGL x)=idGL := by
  apply Subtype.ext
  change x.val * (↑(x.property.unit⁻¹) : Matrix ι ι A) = 1
  exact x.property.unit.mul_inv

theorem continuous_timesGL [IsTopologicalRing A] :
    Continuous (fun z : GLAt A ι × GLAt A ι => timesGL z.1 z.2) :=
  (continuous_subtype_val.comp continuous_fst |>.mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

theorem joined_timesGL [IsTopologicalRing A] {a b c d : GLAt A ι}
    (h : Joined a b) (j : Joined c d) : Joined (timesGL a c) (timesGL b d) :=
  by
  obtain ⟨h⟩ := h
  obtain ⟨j⟩ := j
  exact ⟨(h.prod j).map continuous_timesGL⟩

def blockGL {κ : Type*} [Fintype κ] [DecidableEq κ]
    (x : GLAt A ι) (y : GLAt A κ) : GLAt A (ι ⊕ κ) :=
  let m := Matrix.fromBlocks x.val 0 0 y.val
  let w := Matrix.fromBlocks (inverseGL x).val 0 0 (inverseGL y).val
  ⟨m,⟨⟨m,w,by
    simp [m,w,inverseGL,Matrix.fromBlocks_multiply,Matrix.fromBlocks_one],
    by simp [m,w,inverseGL,Matrix.fromBlocks_multiply,Matrix.fromBlocks_one]⟩,rfl⟩⟩

/-- The matrices I + e₁₂ X and I + e₂₁ X are invertible for every square X. -/
def upperGL (x : Matrix ι ι A) : GLAt A (ι ⊕ ι) :=
  let u := fun (t : Matrix ι ι A) => Matrix.fromBlocks 1 t 0 1
  ⟨u x,⟨⟨u x,u (-x),by simp [u,Matrix.fromBlocks_multiply,Matrix.fromBlocks_one],
                       by simp [u,Matrix.fromBlocks_multiply,Matrix.fromBlocks_one]⟩,rfl⟩⟩

def lowerGL (x : Matrix ι ι A) : GLAt A (ι ⊕ ι) :=
  let u := fun (t : Matrix ι ι A) => Matrix.fromBlocks 1 0 t 1
  ⟨u x,⟨⟨u x,u (-x),by simp [u,Matrix.fromBlocks_multiply,Matrix.fromBlocks_one],
                       by simp [u,Matrix.fromBlocks_multiply,Matrix.fromBlocks_one]⟩,rfl⟩⟩

omit [TopologicalSpace A] in
@[simp] theorem upperGL_zero : upperGL (0 : Matrix ι ι A) = idGL := Subtype.ext Matrix.fromBlocks_one
omit [TopologicalSpace A] in
@[simp] theorem lowerGL_zero : lowerGL (0 : Matrix ι ι A) = idGL := Subtype.ext Matrix.fromBlocks_one

theorem continuous_upperGL : Continuous (upperGL : Matrix ι ι A → GLAt A (ι ⊕ ι)) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  cases i <;> cases j <;> first | exact continuous_const | exact continuous_apply_apply _ _

theorem continuous_lowerGL : Continuous (lowerGL : Matrix ι ι A → GLAt A (ι ⊕ ι)) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  cases i <;> cases j <;> first | exact continuous_const | exact continuous_apply_apply _ _

theorem joined_upperGL [PathConnectedSpace A] (x : Matrix ι ι A) : Joined idGL (upperGL x) := by
  let _ : PathConnectedSpace (Matrix ι ι A) := inferInstanceAs (PathConnectedSpace (ι → ι → A))
  simpa using (PathConnectedSpace.joined (0 : Matrix ι ι A) x).map continuous_upperGL

theorem joined_lowerGL [PathConnectedSpace A] (x : Matrix ι ι A) : Joined idGL (lowerGL x) := by
  let _ : PathConnectedSpace (Matrix ι ι A) := inferInstanceAs (PathConnectedSpace (ι → ι → A))
  simpa using (PathConnectedSpace.joined (0 : Matrix ι ι A) x).map continuous_lowerGL

def quarterGL : GLAt A (ι ⊕ ι) :=
  timesGL (timesGL (upperGL (1 : Matrix ι ι A)) (lowerGL (-1))) (upperGL 1)

def reverseQuarterGL : GLAt A (ι ⊕ ι) :=
  timesGL (timesGL (upperGL (-1 : Matrix ι ι A)) (lowerGL 1)) (upperGL (-1))

theorem joined_quarterGL [IsTopologicalRing A] [PathConnectedSpace A] :
    Joined idGL (quarterGL : GLAt A (ι ⊕ ι)) := by
  simpa [quarterGL] using joined_timesGL (joined_timesGL (joined_upperGL (1 : Matrix ι ι A))
    (joined_lowerGL (-1))) (joined_upperGL 1)

theorem joined_reverseQuarterGL [IsTopologicalRing A] [PathConnectedSpace A] :
    Joined idGL (reverseQuarterGL : GLAt A (ι ⊕ ι)) := by
  simpa [reverseQuarterGL] using joined_timesGL (joined_timesGL (joined_upperGL (-1 : Matrix ι ι A))
    (joined_lowerGL 1)) (joined_upperGL (-1))

theorem swap_blocks_joined [IsTopologicalRing A] [PathConnectedSpace A] (x y : GLAt A ι) :
    Joined (blockGL x y) (blockGL y x) := by
  have h := joined_timesGL (joined_timesGL joined_quarterGL (Joined.refl (blockGL x y))) joined_reverseQuarterGL
  simp only [id_timesGL,timesGL_id] at h
  convert h using 1
  apply Subtype.ext
  simp [blockGL,quarterGL,reverseQuarterGL,upperGL,lowerGL,timesGL,Matrix.fromBlocks_multiply]

#print axioms swap_blocks_joined
end BostStableK1

