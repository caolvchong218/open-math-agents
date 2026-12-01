import BlockPaths
noncomputable section
namespace BostStableK1
open Matrix
variable {A : Type*} [Ring A] [TopologicalSpace A]

def reindexGL {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (x : GLAt A ι) : GLAt A κ :=
  ⟨Matrix.reindexRingEquiv A e x.val,x.property.map (Matrix.reindexRingEquiv A e)⟩

theorem continuous_reindexGL {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) : Continuous (reindexGL (A:=A) e) := by
  apply Continuous.subtype_mk
  exact continuous_matrix fun i j => (continuous_apply_apply (e.symm i) (e.symm j)).comp continuous_subtype_val

omit [TopologicalSpace A] in
theorem reindexGL_times {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (x y : GLAt A ι) :
    reindexGL e (timesGL x y) = timesGL (reindexGL e x) (reindexGL e y) :=
  Subtype.ext (map_mul (Matrix.reindexRingEquiv A e) _ _)

omit [TopologicalSpace A] in
theorem blockGL_times {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (a b : GLAt A ι) (c d : GLAt A κ) :
    timesGL (blockGL a c) (blockGL b d) = blockGL (timesGL a b) (timesGL c d) := by
  apply Subtype.ext
  simp [timesGL,blockGL,Matrix.fromBlocks_multiply]

/-- Entrywise form of appending identity blocks, independent of parenthesization. -/
def paddedMatrix {n : ℕ} (x : Mat A n) (m : ℕ) : Mat A m := fun i j =>
  if hi : i.val < n then
    if hj : j.val < n then x ⟨i.val,hi⟩ ⟨j.val,hj⟩ else 0
  else if i=j then 1 else 0

omit [TopologicalSpace A] in
theorem padTo_matrix {n k : ℕ} (h : n ≤ k) (x : BostStableK1.GL A (n+1)) :
    (padTo h x).val = paddedMatrix x.val (k+1) := by
  induction h with
  | refl =>
    rw [padTo_refl]
    ext i j
    simp [paddedMatrix,i.isLt,j.isLt]
  | @step k h ih =>
    rw [padTo_succ h]
    ext i j
    change Matrix.fromBlocks (padTo h x).val 0 0 (1 : Mat A 1)
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) = _
    rw [ih]
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [paddedMatrix,Nat.not_lt_of_ge h,Fin.ext_iff] <;> (intros; exfalso; omega)

omit [TopologicalSpace A] in
theorem padTo_double {n : ℕ} (x : BostStableK1.GL A (n+1)) :
    padTo (by omega : n ≤ n+1+n) x =
      reindexGL finSumFinEquiv (blockGL x (idGL : BostStableK1.GL A (n+1))) := by
  apply Subtype.ext
  rw [padTo_matrix]
  ext i j
  let e := (finSumFinEquiv : Fin (n+1) ⊕ Fin (n+1) ≃ Fin ((n+1)+(n+1)))
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  change paddedMatrix x.val _ (e i) (e j) = Matrix.fromBlocks x.val 0 0 (1 : Mat A (n+1)) (e.symm (e i)) (e.symm (e j))
  rw [e.symm_apply_apply,e.symm_apply_apply]
  cases i with
  | inl i =>
    cases j with
    | inl j => simp [e,paddedMatrix,i.isLt,j.isLt]
    | inr j => simp [e,paddedMatrix,i.isLt]; intros; exfalso; omega
  | inr i =>
    cases j with
    | inl j =>
      have h₁ : ¬(i.val+(n+1) ≤ n) := by omega
      have h₃ : i.val+(n+1) ≠ j.val := by omega
      simp [e,paddedMatrix,Fin.ext_iff,h₁,h₃]
    | inr j => simp [e,paddedMatrix,Matrix.one_apply,Fin.ext_iff]; intros; exfalso; omega

#print axioms padTo_double
end BostStableK1

