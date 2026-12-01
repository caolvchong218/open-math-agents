import Mathlib

/-! Topological K₀ for unital Banach algebras, via finite idempotents and stable
homotopy (Blackadar, K-Theory for Operator Algebras, §§4.3–4.4, 5.1–5.3, Proposition 5.5.5).
The same presentation makes sense for normed rings; in particular it specializes
to all unital complex Banach algebras and their continuous unital algebra maps. -/
namespace BostKZero
noncomputable section

abbrev Mat (A : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) A
abbrev Idem (A : Type*) [NormedRing A] (n : ℕ) := {p : Mat A n // p*p=p}
abbrev Generator (A : Type*) [NormedRing A] := Σ n : ℕ, Idem A n
abbrev Words (A : Type*) [NormedRing A] := FreeAbelianGroup (Generator A)
variable {A B C : Type*} [NormedRing A] [NormedRing B] [NormedRing C]

def zeroIdem (A : Type*) [NormedRing A] (n : ℕ) : Idem A n := ⟨0, by simp⟩

def word {n : ℕ} (p : Idem A n) : Words A := FreeAbelianGroup.of ⟨n,p⟩

def block {m n : ℕ} (p : Idem A m) (q : Idem A n) : Idem A (m+n) :=
  let e := Matrix.reindexRingEquiv A (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m+n))
  let d := Matrix.fromBlocks p.val 0 0 q.val
  ⟨e d, by
    rw [← map_mul]
    congr 1
    simp [d, Matrix.fromBlocks_multiply, p.property, q.property]⟩

/-- Zero blocks, homotopies of idempotents, and direct sums generate all relations.
    In particular adding a zero block preserves the class. -/
inductive Relation (A : Type*) [NormedRing A] : Words A → Prop where
  | zero (n : ℕ) : Relation A (word (zeroIdem A n))
  | path {n : ℕ} (p q : Idem A n) (H : Path p q) : Relation A (word p - word q)
  | sum {m n : ℕ} (p : Idem A m) (q : Idem A n) :
      Relation A (word (block p q) - (word p + word q))

def relations (A : Type*) [NormedRing A] : AddSubgroup (Words A) :=
  AddSubgroup.closure {x | Relation A x}

abbrev K0 (A : Type*) [NormedRing A] := Words A ⧸ relations A

def ofIdem {n : ℕ} (p : Idem A n) : K0 A := QuotientAddGroup.mk' (relations A) (word p)

private theorem kill {w : Words A} (h : Relation A w) :
    QuotientAddGroup.mk' (relations A) w = 0 :=
  (QuotientAddGroup.eq_zero_iff w).2 (AddSubgroup.subset_closure h)

theorem ofIdem_zero (n : ℕ) : ofIdem (zeroIdem A n) = 0 := kill (.zero n)

theorem ofIdem_path {n : ℕ} {p q : Idem A n} (H : Path p q) : ofIdem p = ofIdem q := by
  apply sub_eq_zero.mp
  change QuotientAddGroup.mk' (relations A) _ - QuotientAddGroup.mk' (relations A) _ = 0
  rw [← map_sub]
  exact kill (.path p q H)

theorem ofIdem_block {m n : ℕ} (p : Idem A m) (q : Idem A n) :
    ofIdem (block p q) = ofIdem p + ofIdem q := by
  apply sub_eq_zero.mp
  change QuotientAddGroup.mk' (relations A) _ - (QuotientAddGroup.mk' (relations A) _ + QuotientAddGroup.mk' (relations A) _) = 0
  rw [← map_add, ← map_sub]
  exact kill (.sum p q)

theorem ofIdem_stabilize {n : ℕ} (p : Idem A n) (m : ℕ) :
    ofIdem (block p (zeroIdem A m)) = ofIdem p := by rw [ofIdem_block, ofIdem_zero, add_zero]

def mapIdem (f : A →+* B) {n : ℕ} (p : Idem A n) : Idem B n :=
  ⟨f.mapMatrix p.val, by rw [← map_mul, p.property]⟩

theorem continuous_mapIdem (f : A →+* B) (hf : Continuous f) (n : ℕ) :
    Continuous (mapIdem f : Idem A n → Idem B n) := by
  apply Continuous.subtype_mk
  apply continuous_pi fun i => continuous_pi fun j => ?_
  exact hf.comp ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))

theorem mapIdem_zero (f : A →+* B) (n : ℕ) : mapIdem f (zeroIdem A n) = zeroIdem B n :=
  Subtype.ext (map_zero _)

theorem mapIdem_block (f : A →+* B) {m n : ℕ} (p : Idem A m) (q : Idem A n) :
    mapIdem f (block p q) = block (mapIdem f p) (mapIdem f q) := by
  apply Subtype.ext
  ext i j
  change f (Matrix.fromBlocks p.val 0 0 q.val (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)) =
    Matrix.fromBlocks (f.mapMatrix p.val) 0 0 (f.mapMatrix q.val) (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp [Matrix.fromBlocks]

private def onWords (f : A →+* B) : Words A →+ K0 B :=
  FreeAbelianGroup.lift (fun x : Generator A => ofIdem (mapIdem f x.2))

@[simp] private theorem onWords_word (f : A →+* B) {n : ℕ} (p : Idem A n) :
    onWords f (word p) = ofIdem (mapIdem f p) := FreeAbelianGroup.lift_apply_of _ _

/-- A continuous unital ring map induces a homomorphism of the presented K₀ groups. -/
def map (f : A →+* B) (hf : Continuous f) : K0 A →+ K0 B :=
  QuotientAddGroup.lift (relations A) (onWords f) (by
    rw [relations, AddSubgroup.closure_le]
    intro x hx
    change onWords f x = 0
    cases hx with
    | zero n => simp [mapIdem_zero,ofIdem_zero]
    | path p q H =>
      simp only [map_sub,onWords_word,sub_eq_zero]
      exact ofIdem_path (H.map (continuous_mapIdem f hf _))
    | sum p q => simp [mapIdem_block,ofIdem_block])

@[simp] theorem map_ofIdem (f : A →+* B) (hf : Continuous f) {n : ℕ} (p : Idem A n) :
    map f hf (ofIdem p) = ofIdem (mapIdem f p) := by
  exact onWords_word f p

/-- The classes of idempotents determine a homomorphism out of K₀. -/
theorem ext {D : Type*} [AddCommGroup D] {u v : K0 A →+ D}
    (h : ∀ n (p : Idem A n), u (ofIdem p) = v (ofIdem p)) : u = v := by
  apply QuotientAddGroup.addMonoidHom_ext
  apply FreeAbelianGroup.lift_ext
  intro ⟨n,p⟩
  exact h n p

theorem map_id : map (RingHom.id A) continuous_id = AddMonoidHom.id (K0 A) := by
  apply ext
  intro n p
  rw [map_ofIdem]
  rfl

theorem map_comp (g : B →+* C) (hg : Continuous g) (f : A →+* B) (hf : Continuous f) :
    map (g.comp f) (hg.comp hf) = (map g hg).comp (map f hf) := by
  apply ext
  intro n p
  simp only [AddMonoidHom.comp_apply, map_ofIdem]
  rfl

/-- A pointwise continuous homotopy of unital ring maps induces one map on K₀. -/
theorem map_homotopy (f g : A →+* B) (hf : Continuous f) (hg : Continuous g)
    (H : unitInterval → A →+* B) (h0 : H 0=f) (h1 : H 1=g)
    (hc : ∀ a, Continuous (fun t => H t a)) : map f hf = map g hg := by
  apply ext
  intro n p
  rw [map_ofIdem,map_ofIdem]
  apply ofIdem_path
  exact { toFun := fun t => mapIdem (H t) p
          continuous_toFun := Continuous.subtype_mk
            (continuous_pi fun i => continuous_pi fun j => hc (p.val i j)) _
          source' := by rw [h0]
          target' := by rw [h1] }

/-- Universal property of the Grothendieck presentation. A homotopy invariant,
block-additive assignment on idempotents that vanishes on zero extends uniquely
to an additive homomorphism out of K₀. -/
theorem existsUnique_lift {D : Type*} [AddCommGroup D]
    (k : ∀ n, Idem A n → D) (k0 : ∀ n, k n (zeroIdem A n) = 0)
    (kh : ∀ {n} (p q : Idem A n), Path p q → k n p = k n q)
    (ks : ∀ {m n} (p : Idem A m) (q : Idem A n), k _ (block p q)=k _ p+k _ q) :
    ∃! l : K0 A →+ D, ∀ n (p : Idem A n), l (ofIdem p) = k n p := by
  let L : Words A →+ D := FreeAbelianGroup.lift (fun x : Generator A => k x.1 x.2)
  have hL (n : ℕ) (p : Idem A n) : L (word p) = k n p := FreeAbelianGroup.lift_apply_of _ _
  have hz : relations A ≤ L.ker := by
    rw [relations, AddSubgroup.closure_le]
    intro x hx
    change L x = 0
    cases hx with
    | zero n => rw [hL,k0]
    | path p q H => rw [map_sub,hL,hL,kh p q H,sub_self]
    | sum p q => rw [map_sub,map_add,hL,hL,hL,ks,sub_self]
  let l := QuotientAddGroup.lift (relations A) L hz
  have hl (n : ℕ) (p : Idem A n) : l (ofIdem p) = k n p := hL n p
  exact ⟨l,hl,fun m hm => ext (fun n p => (hm n p).trans (hl n p).symm)⟩

/-- A bicontinuous unital ring isomorphism induces an isomorphism of K₀ groups. -/
def congr (e : A ≃+* B) (he : Continuous e.toRingHom) (hi : Continuous e.symm.toRingHom) : K0 A ≃+ K0 B := by
  let f := map e.toRingHom he
  let g := map e.symm.toRingHom hi
  have hgf : g.comp f = AddMonoidHom.id (K0 A) := by
    apply ext
    intro n p
    change map e.symm.toRingHom hi (map e.toRingHom he (ofIdem p)) = ofIdem p
    rw [map_ofIdem,map_ofIdem]
    congr 1
    apply Subtype.ext
    ext i j
    exact e.symm_apply_apply (p.val i j)
  have hfg : f.comp g = AddMonoidHom.id (K0 B) := by
    apply ext
    intro n p
    change map e.toRingHom he (map e.symm.toRingHom hi (ofIdem p)) = ofIdem p
    rw [map_ofIdem,map_ofIdem]
    congr 1
    apply Subtype.ext
    ext i j
    exact e.apply_symm_apply (p.val i j)
  exact { toFun := f
          invFun := g
          map_add' := f.map_add
          left_inv := fun x => DFunLike.congr_fun hgf x
          right_inv := fun x => DFunLike.congr_fun hfg x }

@[simp] theorem congr_apply (e : A ≃+* B) (he : Continuous e.toRingHom) (hi : Continuous e.symm.toRingHom) (x : K0 A) :
    congr e he hi x = map e.toRingHom he x := rfl

#print axioms congr

#print axioms existsUnique_lift

#print axioms map_homotopy
#print axioms map_comp

#print axioms ofIdem_stabilize
#print axioms map_ofIdem
end
end BostKZero

