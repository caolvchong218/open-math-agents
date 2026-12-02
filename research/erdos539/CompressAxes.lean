import AnchorComb

/-!
Coordinatewise compression of two integer vector sets. Sums and every
projection can only shrink. Starting with opposite sets produces one downset.
-/
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
namespace Sparse539
open Finset
open scoped Pointwise
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev IV (ι : Type) := ι → ℤ

def put (i : ι) (x : IV ι) (a : ℤ) : IV ι := fun j => if j=i then a else x j
def base (i : ι) (x : IV ι) := put i x 0
@[simp] lemma put_same (i : ι) (x : IV ι) (a : ℤ) : put i x a i = a := by simp [put]
@[simp] lemma put_self (i : ι) (x : IV ι) : put i x (x i) = x := by
  funext j; by_cases h : j=i <;> simp [put,h]
@[simp] lemma put_put (i : ι) (x : IV ι) (a b : ℤ) :
    put i (put i x a) b = put i x b := by
  funext j; by_cases h : j=i <;> simp [put,h]
@[simp] lemma base_put (i : ι) (x : IV ι) (a : ℤ) : base i (put i x a) = base i x := put_put _ _ _ _
lemma put_congr {i : ι} {x y : IV ι} (h : base i x = base i y) (a : ℤ) :
    put i x a = put i y a := by simpa only [base,put_put] using congrArg (fun z => put i z a) h
lemma put_add (i : ι) (x y : IV ι) (a b : ℤ) :
    put i (x+y) (a+b) = put i x a + put i y b := by
  funext j; by_cases h : j=i <;> simp [put,h]

def row (i : ι) (X : Finset (IV ι)) (x : IV ι) :=
  (AnchorComb.fib X (base i) (base i x)).image (fun y => y i)
@[simp] lemma mem_row {i : ι} {X : Finset (IV ι)} {x : IV ι} {a : ℤ} :
    a ∈ row i X x ↔ put i x a ∈ X := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨hy,he⟩ := AnchorComb.mfib.mp hy
    rw [← put_congr he,put_self]; exact hy
  · intro h
    exact mem_image.mpr ⟨put i x a,AnchorComb.mfib.mpr ⟨h,base_put _ _ _⟩,put_same _ _ _⟩
lemma card_row (i : ι) (X : Finset (IV ι)) (x : IV ι) :
    (row i X x).card = (AnchorComb.fib X (base i) (base i x)).card := by
  apply card_image_of_injOn
  intro y hy z hz he
  have eq := (AnchorComb.mfib.mp hy).2.trans (AnchorComb.mfib.mp hz).2.symm
  change y i = z i at he
  simpa only [put_self] using (put_congr eq (y i)).trans (congrArg (put i z) he)
@[simp] lemma row_put (i : ι) (X : Finset (IV ι)) (x : IV ι) (a : ℤ) :
    row i X (put i x a) = row i X x := by simp [row]

def comp (i : ι) (X : Finset (IV ι)) :=
  X.biUnion (fun x => (Ico 0 ((row i X x).card:ℤ)).image (put i x))
@[simp] lemma mem_comp {i : ι} {X : Finset (IV ι)} {x : IV ι} :
    x ∈ comp i X ↔ 0 ≤ x i ∧ x i < (row i X x).card := by
  constructor
  · intro hx
    obtain ⟨y,_,h⟩ := mem_biUnion.mp hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    simpa using ha
  · rintro ⟨h₁,h₂⟩
    obtain ⟨a,ha⟩ := (card_pos.mp (by omega) : (row i X x).Nonempty)
    refine mem_biUnion.mpr ⟨put i x a,mem_row.mp ha,mem_image.mpr ⟨x i,?_,by simp⟩⟩
    simpa only [mem_Ico,row_put] using And.intro h₁ h₂

lemma comp_row (i : ι) (X : Finset (IV ι)) (x : IV ι) :
    row i (comp i X) x = Ico 0 ((row i X x).card:ℤ) := by ext a; simp
lemma comp_card (i : ι) (X : Finset (IV ι)) : (comp i X).card = X.card := by
  let T := X.image (base i)
  have sub : ∀ x ∈ comp i X, base i x ∈ T := by
    intro x hx
    obtain ⟨y,hy,h⟩ := mem_biUnion.mp hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    rw [base_put]; exact mem_image_of_mem _ hy
  rw [AnchorComb.sumfib _ _ T sub,
    AnchorComb.sumfib X (base i) T (fun _ h => mem_image_of_mem _ h)]
  apply sum_congr rfl
  intro y hy
  obtain ⟨x,_,rfl⟩ := mem_image.mp hy
  rw [← card_row,← card_row,comp_row]
  simp

lemma comp_sum (i : ι) (X Y : Finset (IV ι)) :
    (comp i X + comp i Y).card ≤ (X+Y).card := by
  rw [← comp_card i (X+Y)]
  apply card_le_card
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
  obtain ⟨hx,hx'⟩ := mem_comp.mp hx
  obtain ⟨hy,hy'⟩ := mem_comp.mp hy
  have sub : row i X x + row i Y y ⊆ row i (X+Y) (x+y) := by
    intro a ha
    obtain ⟨b,hb,c,hc,rfl⟩ := mem_add.mp ha
    rw [mem_row,put_add]
    exact add_mem_add (mem_row.mp hb) (mem_row.mp hc)
  have h := cauchy_davenport_of_isAddTorsionFree
    (show (row i X x).Nonempty from card_pos.mp (by omega))
    (show (row i Y y).Nonempty from card_pos.mp (by omega))
  have hh := h.trans (card_le_card sub)
  rw [mem_comp,Pi.add_apply]; omega

def pr (S : Finset ι) (x : IV ι) : IV ↥S := fun j => x j.val
lemma pr_put (S : Finset ι) (i : ↥S) (x : IV ι) (a : ℤ) :
    pr S (put i.val x a) = put i (pr S x) a := by
  funext j
  simp only [pr,put,Subtype.ext_iff]

lemma comp_proj (S : Finset ι) (i : ι) (X : Finset (IV ι)) :
    ((comp i X).image (pr S)).card ≤ (X.image (pr S)).card := by
  by_cases h : i ∈ S
  · let j : ↥S := ⟨i,h⟩
    rw [← comp_card j (X.image (pr S))]
    apply card_le_card
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have sub : row i X x ⊆ row j (X.image (pr S)) (pr S x) := by
      intro a ha
      rw [mem_row,← pr_put]
      exact mem_image_of_mem _ (mem_row.mp ha)
    have hh := card_le_card sub
    obtain ⟨h₁,h₂⟩ := mem_comp.mp hx
    exact mem_comp.mpr ⟨h₁,h₂.trans_le (by exact_mod_cast hh)⟩
  · apply card_le_card
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,h'⟩ := mem_biUnion.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp h'
    refine mem_image.mpr ⟨y,hy,?_⟩
    funext l
    have hn : l.val ≠ i := by rintro rfl; exact h l.property
    simp [pr,put,hn]
def Down (S : Finset ι) (X : Finset (IV ι)) :=
  ∀ x ∈ X, (∀ j ∈ S, 0 ≤ x j) ∧ ∀ y : IV ι, (∀ j ∈ S, 0 ≤ y j ∧ y j ≤ x j) →
     (∀ j ∉ S, y j = x j) → y ∈ X

lemma down_comp {S : Finset ι} {X : Finset (IV ι)} {i : ι} (hi : i ∉ S) (h : Down S X) :
    Down (insert i S) (comp i X) := by
  intro x hx
  obtain ⟨hx₁,hx₂⟩ := mem_comp.mp hx
  have ne {j} (hj : j ∈ S) : j ≠ i := by rintro rfl; contradiction
  constructor
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact hx₁
    obtain ⟨a,ha⟩ := (card_pos.mp (by omega) : (row i X x).Nonempty)
    simpa [put,ne hj] using (h _ (mem_row.mp ha)).1 j hj
  intro y hy hy'
  have sub : row i X x ⊆ row i X y := by
    intro a ha
    rw [mem_row]
    apply (h _ (mem_row.mp ha)).2
    · intro j hj
      simpa [put,ne hj] using hy j (mem_insert_of_mem hj)
    · intro j hj
      by_cases he : j=i
      · simp [put,he]
      · simpa [put,he] using hy' j (by simp [he,hj])
  have hh := card_le_card sub
  obtain ⟨h₁,h₂⟩ := hy i (mem_insert_self _ _)
  rw [mem_comp]
  omega

def flip (S : Finset ι) (x : IV ι) : IV ι := fun j => if j ∈ S then x j else -(x j)
lemma flip_put {S : Finset ι} {i : ι} (hi : i ∉ S) (x : IV ι) (a : ℤ) :
    flip S (put i x a) = put i (flip (insert i S) x) (-a) := by
  funext j
  by_cases hj : j=i <;> simp [flip,put,hj,hi]

lemma flip_comp {S : Finset ι} {i : ι} (hi : i ∉ S) (X Y : Finset (IV ι))
    (h : ∀ x, x ∈ Y ↔ flip S x ∈ X) (x : IV ι) :
    x ∈ comp i Y ↔ flip (insert i S) x ∈ comp i X := by
  have hc : (row i Y x).card = (row i X (flip (insert i S) x)).card := by
    have eq : row i Y x = -(row i X (flip (insert i S) x)) := by
      ext a
      simp only [mem_row,h,flip_put hi,mem_neg']
    simp [eq]
  have he : flip (insert i S) x i = x i := by simp [flip]
  simp only [mem_comp,hc,he]

lemma partial_axes (F : Finset (IV ι)) (S : Finset ι) :
    ∃ X Y : Finset (IV ι), X.card = F.card ∧ (X+Y).card ≤ (F-F).card ∧
      (∀ T : Finset ι, (X.image (pr T)).card ≤ (F.image (pr T)).card) ∧
      Down S X ∧ ∀ x, x ∈ Y ↔ flip S x ∈ X := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨F,-F,rfl,by rw [sub_eq_add_neg],fun _ => le_rfl,?_,?_⟩
    · intro x hx
      refine ⟨by simp,?_⟩
      intro y _ hy
      have he : y=x := funext (fun j => hy j (by simp))
      rw [he]; exact hx
    · intro x
      have he : flip ∅ x = -x := by ext; simp [flip]
      rw [he,mem_neg']
  | @insert i S hi ih =>
    obtain ⟨X,Y,hc,hs,hp,hd,hf⟩ := ih
    exact ⟨comp i X,comp i Y,(comp_card i X).trans hc,(comp_sum i X Y).trans hs,
      fun T => (comp_proj T i X).trans (hp T),down_comp hi hd,flip_comp hi X Y hf⟩

theorem axes (F : Finset (IV ι)) :
    ∃ X : Finset (IV ι), X.card = F.card ∧ (X+X).card ≤ (F-F).card ∧
      (∀ T : Finset ι, (X.image (pr T)).card ≤ (F.image (pr T)).card) ∧ Down univ X := by
  obtain ⟨X,Y,hc,hs,hp,hd,hf⟩ := partial_axes F univ
  have he : Y = X := by
    ext x
    have he' : flip univ x = x := by ext; simp [flip]
    simpa only [he'] using hf x
  rw [he] at hs
  exact ⟨X,hc,hs,hp,hd⟩
end
end Sparse539
#print axioms Sparse539.axes

