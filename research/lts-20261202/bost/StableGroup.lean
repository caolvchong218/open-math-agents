import GroupLaw
import PaddingBlocks
import Mathlib.Algebra.Group.MinimalAxioms

/-! The abelian group structure on stable topological K₁, computed by block sum. -/
noncomputable section
namespace BostStableK1
variable {A B : Type*} [Ring A] [Ring B] [TopologicalSpace A] [TopologicalSpace B]
variable [IsTopologicalRing A] [IsTopologicalRing B] [PathConnectedSpace A] [PathConnectedSpace B]

/-- At a common matrix size, the product of stable classes is represented by the block sum. -/
theorem product_block {n : ℕ} (x y : BostStableK1.GL A (n+1)) :
    product (classOf x) (classOf y) =
      classOf (n:=n+1+n) (reindexGL (finSumFinEquiv : Fin (n+1) ⊕ Fin (n+1) ≃ Fin ((n+1)+(n+1))) (blockGL x y)) := by
  let e := (finSumFinEquiv : Fin (n+1) ⊕ Fin (n+1) ≃ Fin ((n+1)+(n+1)))
  have hx : classOf x = classOf (n:=n+1+n) (reindexGL e (blockGL x (idGL : BostStableK1.GL A (n+1)))) := by
    rw [← padTo_double, classOf_padTo]
  have hy : classOf y = classOf (n:=n+1+n) (reindexGL e (blockGL (idGL : BostStableK1.GL A (n+1)) y)) := by
    rw [← classOf_padTo (by omega : n ≤ n+1+n) y,padTo_double]
    exact path_eq ((swap_blocks_joined y idGL).map (continuous_reindexGL e))
  rw [hx,hy,product_class,← reindexGL_times,blockGL_times,timesGL_id,id_timesGL]

theorem product_comm (x y : K1 A) : product x y = product y x := by
  apply stage_three (P := fun a b _ => product a b = product b a) ?_ x y x
  intro n a b _
  rw [product_block,product_block]
  exact path_eq ((swap_blocks_joined a b).map (continuous_reindexGL finSumFinEquiv))

/-- The conventional additive notation for the abelian topological K₁ group. -/
noncomputable instance instAddCommGroup : AddCommGroup (K1 A) := by
  letI : Add (K1 A) := ⟨product⟩
  letI : Zero (K1 A) := ⟨identity A⟩
  letI : Neg (K1 A) := ⟨fun x => (product_exists_inverse x).choose⟩
  letI : AddGroup (K1 A) := AddGroup.ofRightAxioms product_assoc product_identity
    (fun x => (product_exists_inverse x).choose_spec)
  exact { add_comm := product_comm }

theorem add_eq_product (x y : K1 A) : x+y = product x y := rfl
theorem zero_eq_identity : (0 : K1 A) = identity A := rfl

theorem class_inverse {n : ℕ} (x : BostStableK1.GL A (n+1)) :
    classOf (inverseGL x) = -classOf x := by
  apply eq_neg_of_add_eq_zero_right
  rw [add_eq_product,product_class,timesGL_inverse,zero_eq_identity,← identity_stage]


theorem add_block {n : ℕ} (x y : BostStableK1.GL A (n+1)) :
    classOf x + classOf y =
      classOf (n:=n+1+n) (reindexGL (finSumFinEquiv : Fin (n+1) ⊕ Fin (n+1) ≃ Fin ((n+1)+(n+1))) (blockGL x y)) := product_block x y

omit [IsTopologicalRing A] [IsTopologicalRing B] [PathConnectedSpace A] [PathConnectedSpace B] in
theorem map_identity (f : A →+* B) (hf : Continuous f) : map f hf (identity A) = identity B := by
  change classOf (n:=0) (mapGL f idGL) = classOf (n:=0) idGL
  apply congrArg classOf
  exact Subtype.ext (map_one f.mapMatrix)

def mapAddHom (f : A →+* B) (hf : Continuous f) : K1 A →+ K1 B where
  toFun := map f hf
  map_zero' := map_identity f hf
  map_add' := map_product f hf

@[simp] theorem mapAddHom_apply (f : A →+* B) (hf : Continuous f) (x : K1 A) :
    mapAddHom f hf x = map f hf x := rfl

variable {𝕜 : Type*} [CommSemiring 𝕜] [Algebra 𝕜 A] [Algebra 𝕜 B]

def congrAddEquiv (e : A ≃A[𝕜] B) : K1 A ≃+ K1 B where
  toEquiv := congr e
  map_add' := map_product e.toAlgEquiv.toRingEquiv.toRingHom e.continuous

#print axioms instAddCommGroup
#print axioms add_block
#print axioms mapAddHom
#print axioms congrAddEquiv
end BostStableK1

