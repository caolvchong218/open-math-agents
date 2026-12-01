import StableK1
import Mathlib.Data.Quot

/-! The common-stage path criterion for the stable K₁ quotient. -/
noncomputable section
namespace BostStableK1

variable {A : Type*} [Ring A] [TopologicalSpace A]

/-- Iteration of the identity-block stabilization to any larger rank. -/
def padTo {n m : ℕ} (h : n ≤ m) : GL A (n+1) → GL A (m+1) :=
  Nat.leRecOn (C := fun k => GL A (k+1)) h (fun {_} => stabilize)

omit [TopologicalSpace A] in
@[simp] theorem padTo_refl {n : ℕ} (x : GL A (n+1)) : padTo (le_refl n) x = x :=
  Nat.leRecOn_self (C := fun k => GL A (k+1)) (next := fun {_} => stabilize) x

omit [TopologicalSpace A] in
theorem padTo_trans {n m k : ℕ} (h : n ≤ m) (j : m ≤ k) (x : GL A (n+1)) :
    padTo (h.trans j) x = padTo j (padTo h x) :=
  Nat.leRecOn_trans (C := fun k => GL A (k+1)) (next := fun {_} => stabilize) h j x

omit [TopologicalSpace A] in
theorem padTo_succ {n m : ℕ} (h : n ≤ m) (x : GL A (n+1)) :
    padTo (Nat.le_succ_of_le h) x = stabilize (padTo h x) :=
  Nat.leRecOn_succ (C := fun k => GL A (k+1)) (next := fun {_} => stabilize) h x

theorem continuous_padTo {n m : ℕ} (h : n ≤ m) :
    Continuous (padTo (A := A) h) := by
  induction h with
  | refl => simpa only [show padTo (A := A) (le_refl n) = id from funext padTo_refl] using
      (continuous_id : Continuous (id : GL A (n+1) → _))
  | step h ih =>
    exact (continuous_stabilize _).comp ih |>.congr fun x => (padTo_succ h x).symm

theorem classOf_padTo {n m : ℕ} (h : n ≤ m) (x : GL A (n+1)) :
    classOf (padTo h x) = classOf x := by
  induction h with
  | refl => rw [padTo_refl]
  | step h ih =>
    exact (congrArg classOf (padTo_succ h x)).trans ((stabilize_eq _).symm.trans ih)

/-- The representatives become path connected in one finite matrix algebra. -/
def CommonStage (u v : Rep A) : Prop :=
  ∃ k, ∃ hu : u.1 ≤ k, ∃ hv : v.1 ≤ k, Joined (padTo hu u.2) (padTo hv v.2)

private theorem common_refl (u : Rep A) : CommonStage u u :=
  ⟨u.1,le_rfl,le_rfl,Joined.refl _⟩

private theorem common_symm {u v : Rep A} (h : CommonStage u v) : CommonStage v u := by
  obtain ⟨k,a,b,h⟩ := h
  exact ⟨k,b,a,h.symm⟩

private theorem common_trans {u v w : Rep A} (h : CommonStage u v) (h' : CommonStage v w) :
    CommonStage u w := by
  obtain ⟨k,a,b,h⟩ := h
  obtain ⟨l,c,d,h'⟩ := h'
  let p := max k l
  have e : k ≤ p := le_max_left _ _
  have f : l ≤ p := le_max_right _ _
  refine ⟨p,a.trans e,d.trans f,?_⟩
  have left := h.map (continuous_padTo e)
  have right := h'.map (continuous_padTo f)
  rw [← padTo_trans,← padTo_trans] at left right
  exact left.trans right

private theorem common_step {u v : Rep A} (h : Step A u v) : CommonStage u v := by
  cases h with
  | @path n x y h => exact ⟨n,le_rfl,le_rfl,by simpa using h⟩
  | @pad n x =>
    refine ⟨n+1,Nat.le_succ _,le_rfl,?_⟩
    change Joined (padTo _ x) (padTo (le_refl _) (stabilize x))
    rw [padTo_refl]
    have hp : padTo (Nat.le_succ n) x = stabilize x := by
      rw [padTo_succ (le_refl n),padTo_refl]
    rw [hp]

/-- Equality holds precisely when a single finite common stabilization admits
a path of invertibles between the two stabilized matrices. -/
theorem class_eq_iff_common (u v : Rep A) :
    (Quot.mk (Step A) u : K1 A) = Quot.mk (Step A) v ↔ CommonStage u v := by
  constructor
  · intro eqn
    have hg := Quot.eqvGen_exact eqn
    clear eqn
    induction hg with
    | rel _ _ h => exact common_step h
    | refl x => exact common_refl x
    | symm _ _ _ ih => exact common_symm ih
    | trans _ _ _ _ _ h j => exact common_trans h j
  · rintro ⟨k,a,b,h⟩
    exact (classOf_padTo a u.2).symm.trans ((path_eq h).trans (classOf_padTo b v.2))

end BostStableK1
#print axioms BostStableK1.class_eq_iff_common
