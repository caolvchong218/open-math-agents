import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Data.Matrix.Block
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Algebra.Algebra.Equiv

/-!
# Stable topological K₁ classes

For a unital Banach algebra the underlying set of topological K₁ is the
direct limit of the path components of GLₙ under x ↦ diag(x,1).
Here the colimit is the disjoint union modulo the equivalence generated
by finite-stage paths and these specific stabilization maps.

References: B. Blackadar, K-Theory for Operator Algebras, §8.1,
https://bruceblackadar.com/Mathematics/book6.pdf#page=73 and
S. Sundar, Notes on C*-algebras, Proposition 12.1,
https://www.imsc.res.in/~ssundar/homepage/Notes_operator_algebras.pdf#page=96.
-/

noncomputable section
open Matrix

namespace BostStableK1

variable {A B C : Type*} [Ring A] [Ring B] [Ring C]
variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]

abbrev Mat (A : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) A

/-- The invertible locus, carrying the subspace topology from the entries. -/
abbrev GL (A : Type*) [Ring A] (n : ℕ) := {x : Mat A n // IsUnit x}

private def block {n : ℕ} (x : Mat A n) : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) A :=
  Matrix.fromBlocks x 0 0 1

omit [TopologicalSpace A] in
private theorem block_unit {n : ℕ} (x : GL A n) : IsUnit (block x.val) := by
  rcases x.property with ⟨u,hu⟩
  rw [← hu]
  exact ⟨⟨block (u : Mat A n),block (↑u⁻¹ : Mat A n),
    by simp [block,Matrix.fromBlocks_multiply,Matrix.fromBlocks_one],
    by simp [block,Matrix.fromBlocks_multiply,Matrix.fromBlocks_one]⟩,rfl⟩

/-- Append a 1×1 identity block, and number the resulting rows and columns in order. -/
def stabilize {n : ℕ} (x : GL A n) : GL A (n+1) :=
  let e : (Fin n ⊕ Fin 1) ≃ Fin (n+1) := finSumFinEquiv
  ⟨Matrix.reindexRingEquiv A e (block x.val), (block_unit x).map (Matrix.reindexRingEquiv A e)⟩

theorem continuous_stabilize (n : ℕ) : Continuous (stabilize : GL A n → GL A (n+1)) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  let e : (Fin n ⊕ Fin 1) ≃ Fin (n+1) := finSumFinEquiv
  change Continuous (fun x : GL A n => block x.val (e.symm i) (e.symm j))
  cases e.symm i with
  | inl i =>
    cases e.symm j with
    | inl j => exact (continuous_apply_apply i j).comp continuous_subtype_val
    | inr j => exact continuous_const
  | inr i =>
    cases e.symm j <;> exact continuous_const

abbrev Rep (A : Type*) [Ring A] := Σ n : ℕ, GL A (n+1)

/-- Exactly the two identifications defining the colimit of path components. -/
inductive Step (A : Type*) [Ring A] [TopologicalSpace A] : Rep A → Rep A → Prop
  | path {n : ℕ} {x y : GL A (n+1)} (h : Joined x y) : Step A ⟨n,x⟩ ⟨n,y⟩
  | pad {n : ℕ} (x : GL A (n+1)) : Step A ⟨n,x⟩ ⟨n+1,stabilize x⟩

/-- Underlying set of stable topological K₁ classes of a unital Banach algebra. -/
def K1 (A : Type*) [Ring A] [TopologicalSpace A] := Quot (Step A)

def classOf {n : ℕ} (x : GL A (n+1)) : K1 A := Quot.mk _ ⟨n,x⟩

theorem path_eq {n : ℕ} {x y : GL A (n+1)} (h : Joined x y) : classOf x = classOf y :=
  Quot.sound (.path h)

theorem stabilize_eq {n : ℕ} (x : GL A (n+1)) : classOf x = classOf (stabilize x) :=
  Quot.sound (.pad x)

def mapGL (f : A →+* B) {n : ℕ} (x : GL A n) : GL B n :=
  ⟨f.mapMatrix x.val,x.property.map f.mapMatrix⟩

theorem continuous_mapGL (f : A →+* B) (hf : Continuous f) (n : ℕ) :
    Continuous (mapGL f : GL A n → GL B n) := by
  apply Continuous.subtype_mk
  exact continuous_matrix fun i j => hf.comp ((continuous_apply_apply i j).comp continuous_subtype_val)

omit [TopologicalSpace A] [TopologicalSpace B] in
theorem mapGL_stabilize (f : A →+* B) {n : ℕ} (x : GL A n) :
    mapGL f (stabilize x) = stabilize (mapGL f x) := by
  apply Subtype.ext
  ext i j
  let e : (Fin n ⊕ Fin 1) ≃ Fin (n+1) := finSumFinEquiv
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  change f (block x.val (e.symm (e i)) (e.symm (e j))) =
    block ((mapGL f x).val) (e.symm (e i)) (e.symm (e j))
  cases i <;> cases j <;>
    simp [block,Matrix.one_apply,mapGL,apply_ite f]

/-- The map on stable classes induced by a continuous unital ring homomorphism. -/
def map (f : A →+* B) (hf : Continuous f) : K1 A → K1 B :=
  Quot.map (fun v : Rep A => (⟨v.1,mapGL f v.2⟩ : Rep B)) (by
    intro x y h
    cases h with
    | path h => exact .path (h.map (continuous_mapGL f hf _))
    | pad x =>
      dsimp
      rw [mapGL_stabilize]
      exact .pad _)

@[simp] theorem map_classOf (f : A →+* B) (hf : Continuous f) {n : ℕ} (x : GL A (n+1)) :
    map f hf (classOf x) = classOf (mapGL f x) := rfl

@[simp] theorem map_id (x : K1 A) : map (RingHom.id A) continuous_id x = x := by
  induction x using Quot.inductionOn with | _ v => rfl

theorem map_comp (f : A →+* B) (hf : Continuous f) (g : B →+* C) (hg : Continuous g)
    (x : K1 A) : map (g.comp f) (hg.comp hf) x = map g hg (map f hf x) := by
  induction x using Quot.inductionOn with | _ v => rfl

/-- An entrywise continuous homotopy through unital ring homomorphisms
induces equal endpoint maps on stable K₁ classes. -/
theorem map_homotopy (f g : A →+* B) (hf : Continuous f) (hg : Continuous g)
    (F : unitInterval → (A →+* B)) (hF : ∀ a, Continuous fun t => F t a)
    (h0 : F 0 = f) (h1 : F 1 = g) : map f hf = map g hg := by
  funext u
  induction u using Quot.inductionOn with
  | _ v =>
    obtain ⟨n,x⟩ := v
    apply path_eq
    refine ⟨{ toFun := fun t => mapGL (F t) x
              continuous_toFun := ?_
              source' := by rw [h0]
              target' := by rw [h1] }⟩
    apply Continuous.subtype_mk
    exact continuous_matrix fun i j => hF (x.val i j)

variable {𝕜 : Type*} [CommSemiring 𝕜] [Algebra 𝕜 A] [Algebra 𝕜 B]

/-- A continuous algebra isomorphism induces a bijection on stable K₁ classes. -/
def congr (e : A ≃A[𝕜] B) : K1 A ≃ K1 B where
  toFun := map e.toAlgEquiv.toRingEquiv.toRingHom e.continuous
  invFun := map e.symm.toAlgEquiv.toRingEquiv.toRingHom e.symm.continuous
  left_inv x := by
    induction x using Quot.inductionOn with
    | _ v =>
      rcases v with ⟨n,v⟩
      apply congrArg (classOf (A := A) (n := n))
      apply Subtype.ext
      ext i j
      exact e.symm_apply_apply _
  right_inv x := by
    induction x using Quot.inductionOn with
    | _ v =>
      rcases v with ⟨n,v⟩
      apply congrArg (classOf (A := B) (n := n))
      apply Subtype.ext
      ext i j
      exact e.apply_symm_apply _

end BostStableK1

#print axioms BostStableK1.stabilize_eq
#print axioms BostStableK1.map_comp
#print axioms BostStableK1.map_homotopy
#print axioms BostStableK1.congr
