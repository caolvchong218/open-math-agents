import BlockPaths

/-! Multiplication on the direct limit of path components of the finite general
linear groups. All products may be computed after padding to any common stage. -/
noncomputable section
namespace BostStableK1
open Matrix
variable {A B : Type*} [Ring A] [Ring B] [TopologicalSpace A] [TopologicalSpace B]

omit [TopologicalSpace A] in
theorem stabilize_times {n : ℕ} (x y : BostStableK1.GL A n) :
    stabilize (timesGL x y) = timesGL (stabilize x) (stabilize y) := by
  apply Subtype.ext
  let e := Matrix.reindexRingEquiv A (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n+1))
  change e (Matrix.fromBlocks (x.val*y.val) 0 0 1) =
    e (Matrix.fromBlocks x.val 0 0 1) * e (Matrix.fromBlocks y.val 0 0 1)
  rw [← map_mul]
  simp [Matrix.fromBlocks_multiply]

omit [TopologicalSpace A] in
theorem stabilize_identity (n : ℕ) : stabilize (idGL : BostStableK1.GL A n) = idGL := by
  apply Subtype.ext
  change Matrix.reindexRingEquiv A finSumFinEquiv (Matrix.fromBlocks (1 : Mat A n) 0 0 (1 : Mat A 1)) = 1
  rw [Matrix.fromBlocks_one,map_one]

omit [TopologicalSpace A] in
theorem padTo_times {n m : ℕ} (h : n ≤ m) (x y : BostStableK1.GL A (n+1)) :
    padTo h (timesGL x y) = timesGL (padTo h x) (padTo h y) := by
  induction h with
  | refl => simp
  | step h ih => rw [padTo_succ h,padTo_succ h,padTo_succ h,ih,stabilize_times]

omit [TopologicalSpace A] in
theorem padTo_identity {n m : ℕ} (h : n ≤ m) : padTo (A:=A) h idGL = idGL := by
  induction h with
  | refl => simp
  | step h ih => rw [padTo_succ h,ih,stabilize_identity]

def productRep (u v : Rep A) : K1 A :=
  classOf (timesGL (padTo (le_max_left u.1 v.1) u.2) (padTo (le_max_right u.1 v.1) v.2))

theorem productRep_at (u v : Rep A) {k : ℕ} (h : u.1 ≤ k) (j : v.1 ≤ k) :
    productRep u v = classOf (timesGL (padTo h u.2) (padTo j v.2)) := by
  unfold productRep
  rw [← classOf_padTo (max_le h j) (timesGL _ _), padTo_times, ← padTo_trans, ← padTo_trans]

variable [IsTopologicalRing A]

theorem productRep_congr_left {u v : Rep A} (h : CommonStage u v) (w : Rep A) :
    productRep u w = productRep v w := by
  obtain ⟨k,hu,hv,h⟩ := h
  have H := h.map (continuous_padTo (A:=A) (le_max_left k w.1))
  rw [← padTo_trans,← padTo_trans] at H
  rw [productRep_at u w (hu.trans (le_max_left k w.1)) (le_max_right k w.1),
      productRep_at v w (hv.trans (le_max_left k w.1)) (le_max_right k w.1)]
  exact path_eq (joined_timesGL H (Joined.refl _))

theorem productRep_congr_right {u v : Rep A} (h : CommonStage u v) (w : Rep A) :
    productRep w u = productRep w v := by
  obtain ⟨k,hu,hv,h⟩ := h
  have H := h.map (continuous_padTo (A:=A) (le_max_left k w.1))
  rw [← padTo_trans,← padTo_trans] at H
  rw [productRep_at w u (le_max_right k w.1) (hu.trans (le_max_left k w.1)),
      productRep_at w v (le_max_right k w.1) (hv.trans (le_max_left k w.1))]
  exact path_eq (joined_timesGL (Joined.refl _) H)

def product (x y : K1 A) : K1 A := productRep x.out y.out

theorem product_mk (u v : Rep A) :
    product (Quot.mk _ u) (Quot.mk _ v) = productRep u v :=
  (productRep_congr_left ((class_eq_iff_common _ _).1 (Quot.out_eq (Quot.mk _ u))) _).trans
    (productRep_congr_right ((class_eq_iff_common _ _).1 (Quot.out_eq (Quot.mk _ v))) _)

theorem product_class {n : ℕ} (x y : BostStableK1.GL A (n+1)) :
    product (classOf x) (classOf y) = classOf (timesGL x y) := by
  rw [show product (classOf x) (classOf y) = productRep ⟨n,x⟩ ⟨n,y⟩ from product_mk _ _,
    productRep_at ⟨n,x⟩ ⟨n,y⟩ (le_refl n) (le_refl n),padTo_refl,padTo_refl]

def identity (A : Type*) [Ring A] [TopologicalSpace A] : K1 A := classOf (idGL : BostStableK1.GL A 1)

omit [IsTopologicalRing A] in
theorem identity_stage (n : ℕ) : identity A = classOf (idGL : BostStableK1.GL A (n+1)) := by
  change classOf (idGL : BostStableK1.GL A 1) = _
  rw [← classOf_padTo (Nat.zero_le n),padTo_identity]

theorem product_identity (x : K1 A) : product x (identity A) = x := by
  induction x using Quot.inductionOn with | _ u =>
    obtain ⟨n,x⟩ := u
    change product (classOf x) (identity A) = classOf x
    rw [identity_stage n,product_class,timesGL_id]

theorem identity_product (x : K1 A) : product (identity A) x = x := by
  induction x using Quot.inductionOn with | _ u =>
    obtain ⟨n,x⟩ := u
    change product (identity A) (classOf x) = classOf x
    rw [identity_stage n,product_class,id_timesGL]

theorem product_exists_inverse (x : K1 A) : ∃ y, product x y = identity A := by
  induction x using Quot.inductionOn with | _ u =>
    obtain ⟨n,x⟩ := u
    exact ⟨classOf (inverseGL x),by change product (classOf x) _ = _; rw [product_class,timesGL_inverse,← identity_stage]⟩

omit [IsTopologicalRing A] in
theorem stage_three {P : K1 A → K1 A → K1 A → Prop}
    (h : ∀ n (x y z : BostStableK1.GL A (n+1)), P (classOf x) (classOf y) (classOf z)) (x y z : K1 A) :
    P x y z := by
  induction x using Quot.inductionOn with | _ x =>
    induction y using Quot.inductionOn with | _ y =>
      induction z using Quot.inductionOn with | _ z =>
        let k := max (max x.1 y.1) z.1
        have a : x.1 ≤ k := (le_max_left _ _).trans (le_max_left _ _)
        have b : y.1 ≤ k := (le_max_right _ _).trans (le_max_left _ _)
        have c : z.1 ≤ k := le_max_right _ _
        have repr (u : Rep A) : Quot.mk (Step A) u = classOf u.2 := by cases u; rfl
        rw [repr x, repr y, repr z]
        simpa only [classOf_padTo] using h k (padTo a x.2) (padTo b y.2) (padTo c z.2)

theorem product_assoc (x y z : K1 A) : product (product x y) z = product x (product y z) :=
  stage_three (P:=fun a b c => product (product a b) c = product a (product b c))
   (fun _ _ _ _ => by simp only [product_class,timesGL_assoc]) x y z

theorem map_product [IsTopologicalRing B] (f : A →+* B) (hf : Continuous f) (x y : K1 A) :
    map f hf (product x y) = product (map f hf x) (map f hf y) := by
  apply stage_three (P:=fun a b _ => map f hf (product a b) = product (map f hf a) (map f hf b)) ?_ x y x
  intro n a b _
  rw [product_class,map_classOf,map_classOf,map_classOf,product_class]
  apply congrArg classOf
  exact Subtype.ext (map_mul f.mapMatrix _ _)

#print axioms product_assoc
#print axioms map_product
end BostStableK1

