import Mathlib
import Erdos539Factorization

/-! Integer-coordinate translated products for fixed-dimensional upper bounds. -/
namespace FixedJoin
open Erdos539Geometry Finset
noncomputable section
abbrev Vec (d : ℕ) := Fin d → ℤ
local instance (priority := high) {d : ℕ} : DecidableEq (Fin d → ℤ) := Classical.decEq _
def D {d : ℕ} (U : Finset (Fin d → ℤ)) := (integerPositiveDifferences U).card
def diff {d : ℕ} (U : Finset (Fin d → ℤ)) := (integerDifferences U).card
private def cut {d} (x : Vec d) : Vec d := fun i => max (x i) 0

lemma D_le_diff {d} (U : Finset (Fin d → ℤ)) : D U ≤ diff U := by
  classical
  have h : integerPositiveDifferences U ⊆ (integerDifferences U).image cut := by
    intro z hz
    rcases mem_image.mp hz with ⟨⟨x,y⟩,hxy,rfl⟩
    exact mem_image.mpr ⟨x-y, mem_image.mpr ⟨(x,y),hxy,rfl⟩,rfl⟩
  exact (card_le_card h).trans card_image_le

private lemma bound {d} (U : Finset (Fin d → ℤ)) :
    ∃ M : ℤ, ∀ x ∈ U, ∀ y ∈ U, ∀ i, x i - y i < M := by
  let f := fun t : U × U × Fin d => t.1.val t.2.2 - t.2.1.val t.2.2
  obtain ⟨m,hm⟩ := (Set.finite_range f).bddAbove
  exact ⟨m+1,fun x hx y hy i => lt_of_le_of_lt
    (hm ⟨(⟨x,hx⟩,⟨y,hy⟩,i),rfl⟩) (by omega)⟩

private def levels (n : ℕ) : Finset ℤ := Ico 0 n
private def gaps (n : ℕ) : Finset ℤ := Ico (-(n:ℤ)) n
@[simp] private lemma levels_card (n : ℕ) : (levels n).card = n := by
  rw [levels,Int.card_Ico]; omega
@[simp] private lemma gaps_card (n : ℕ) : (gaps n).card = 2*n := by
  rw [gaps,Int.card_Ico]; omega
private lemma mem_gaps {n : ℕ} {i j : ℤ} (hi : i ∈ levels n) (hj : j ∈ levels n) :
    i-j ∈ gaps n := by
  simp only [levels,gaps,mem_Ico] at *
  omega

theorem one_dim (N : ℕ) (_hN : 0 < N) :
    ∃ A : Finset (Fin 1 → ℤ), A.card = N ∧ D A ≤ 2*N ∧ diff A ≤ 2*N := by
  classical
  let f : ℤ → Vec 1 := fun n _ => n
  let A := (levels N).image f
  have hc : A.card = N := by
    have hinj : Function.Injective f := fun _ _ h => congrFun h 0
    rw [show A = _ from rfl, card_image_of_injective _ hinj, levels_card]
  have h : integerDifferences A ⊆ (gaps N).image f := by
    intro z hz
    rcases mem_image.mp hz with ⟨⟨x,y⟩,hxy,rfl⟩
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨i-j,mem_gaps hi hj,rfl⟩
  have ht : diff A ≤ 2*N := ((card_le_card h).trans card_image_le).trans_eq (gaps_card _)
  exact ⟨A,hc,(D_le_diff A).trans ht,ht⟩

variable {a b : ℕ}
private def join (t : ℤ) (x : Vec a) (y : Vec b) : Vec (a+b) :=
  Fin.append (fun i => x i + t) (fun i => y i - t)
private lemma subtract (M i j : ℤ) (x x' : Vec a) (y y' : Vec b) :
    join (i*M) x y - join (j*M) x' y' = join ((i-j)*M) (x-x') (y-y') := by
  funext k
  refine Fin.addCases ?_ ?_ k <;> intro l <;>
    simp only [join,Fin.append_left,Fin.append_right,Pi.sub_apply] <;> ring
private lemma cut_join (t : ℤ) (x : Vec a) (y : Vec b) :
    cut (join t x y) = Fin.append (fun i => max (x i + t) 0)
      (fun i => max (y i - t) 0) := by
  funext k
  refine Fin.addCases ?_ ?_ k <;> intro l <;>
    simp only [join,cut,Fin.append_left,Fin.append_right]

theorem suspend {a b J : ℕ} (ha : 0 < a) (_hb : 0 < b) (_hJ : 0 < J)
    (U : Finset (Fin a → ℤ)) (V : Finset (Fin b → ℤ)) :
    ∃ A : Finset (Fin (a+b) → ℤ), A.card = J*U.card*V.card ∧
      D A ≤ D U * D V + J * (diff U + diff V) ∧ diff A ≤ 2*J*diff U*diff V := by
  classical
  obtain ⟨m,hmu⟩ := bound U
  obtain ⟨n,hnv⟩ := bound V
  let M := max 1 (max m n)
  have hm : 0 < M := by dsimp [M]; omega
  have mu : m ≤ M := by dsimp [M]; omega
  have nv : n ≤ M := by dsimp [M]; omega
  have hgap {i j : ℤ} (h : j < i) : M ≤ (i-j)*M := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (show 1 ≤ i-j by omega) hm.le
  let f (t : ℤ × Vec a × Vec b) := join (t.1*M) t.2.1 t.2.2
  let A := ((levels J) ×ˢ (U ×ˢ V)).image f
  have hc : A.card = J*U.card*V.card := by
    have hinj : Set.InjOn f (↑(levels J ×ˢ (U ×ˢ V))) := by
      rintro ⟨i,x,y⟩ h ⟨j,x',y'⟩ h' he
      simp only [mem_coe,mem_product] at h h'
      have h1 (l : Fin a) : x l+i*M = x' l+j*M := by
        simpa only [f,join,Fin.append_left] using congrFun he (Fin.castAdd b l)
      have h2 (l : Fin b) : y l-i*M = y' l-j*M := by
        simpa only [f,join,Fin.append_right] using congrFun he (Fin.natAdd a l)
      let l : Fin a := ⟨0,ha⟩
      have hij : i = j := by
        rcases lt_trichotomy i j with hij|hij|hij
        · nlinarith only [h1 l,hgap hij,hmu x h.2.1 x' h'.2.1 l,mu]
        · exact hij
        · nlinarith only [h1 l,hgap hij,hmu x' h'.2.1 x h.2.1 l,mu]
      subst j
      have hx : x = x' := funext fun k => add_right_cancel (h1 k)
      have hy : y = y' := funext fun k => sub_left_inj.mp (h2 k)
      rw [hx,hy]
    dsimp only [A]
    rw [card_image_of_injOn hinj,card_product,card_product,levels_card,mul_assoc]
  let full := (gaps J ×ˢ (integerDifferences U ×ˢ integerDifferences V)).image f
  let same := (integerPositiveDifferences U ×ˢ integerPositiveDifferences V).image
    (fun t => Fin.append t.1 t.2)
  let left := (levels J ×ˢ integerDifferences U).image
    (fun t => Fin.append (fun i => max (t.2 i+t.1*M) 0) (0 : Vec b))
  let right := (levels J ×ˢ integerDifferences V).image
    (fun t => Fin.append (0 : Vec a) (fun i => max (t.2 i+t.1*M) 0))
  have hcover (x y : Vec (a+b)) (hx : x ∈ A) (hy : y ∈ A) :
      x-y ∈ full ∧ cut (x-y) ∈ same ∪ left ∪ right := by
    rcases mem_image.mp hx with ⟨⟨i,u,v⟩,hi,rfl⟩
    rcases mem_image.mp hy with ⟨⟨j,u',v'⟩,hj,rfl⟩
    simp only [mem_product] at hi hj
    have hu : u-u' ∈ integerDifferences U :=
      mem_image.mpr ⟨(u,u'),mem_product.mpr ⟨hi.2.1,hj.2.1⟩,rfl⟩
    have hv : v-v' ∈ integerDifferences V :=
      mem_image.mpr ⟨(v,v'),mem_product.mpr ⟨hi.2.2,hj.2.2⟩,rfl⟩
    dsimp only [f]
    rw [subtract]
    refine ⟨mem_image.mpr ⟨(i-j,u-u',v-v'),
      mem_product.mpr ⟨mem_gaps hi.1 hj.1,mem_product.mpr ⟨hu,hv⟩⟩,rfl⟩,?_⟩
    rw [cut_join,mem_union,mem_union]
    have il := mem_Ico.mp hi.1
    have jl := mem_Ico.mp hj.1
    rcases lt_trichotomy i j with hij|hij|hij
    · right
      refine mem_image.mpr ⟨(j-i,v-v'),mem_product.mpr ⟨mem_Ico.mpr (by omega),hv⟩,?_⟩
      have h0 : (fun k => max ((u-u') k + (i-j)*M) 0) = (0 : Vec a) := by
        funext k
        simp only [Pi.sub_apply,Pi.zero_apply,max_eq_right_iff]
        nlinarith only [hmu u hi.2.1 u' hj.2.1 k,mu,hgap hij]
      rw [h0,show (i-j)*M = -((j-i)*M) by ring]
      simp only [sub_neg_eq_add]
    · left; left
      have hu' : cut (u-u') ∈ integerPositiveDifferences U :=
        mem_image.mpr ⟨(u,u'),mem_product.mpr ⟨hi.2.1,hj.2.1⟩,rfl⟩
      have hv' : cut (v-v') ∈ integerPositiveDifferences V :=
        mem_image.mpr ⟨(v,v'),mem_product.mpr ⟨hi.2.2,hj.2.2⟩,rfl⟩
      refine mem_image.mpr ⟨(cut (u-u'),cut (v-v')),mem_product.mpr ⟨hu',hv'⟩,?_⟩
      simp only [hij,sub_self,zero_mul,sub_zero,add_zero]
      rfl
    · left; right
      refine mem_image.mpr ⟨(i-j,u-u'),mem_product.mpr ⟨mem_Ico.mpr (by omega),hu⟩,?_⟩
      have h0 : (fun k => max ((v-v') k - (i-j)*M) 0) = (0 : Vec b) := by
        funext k
        simp only [Pi.sub_apply,Pi.zero_apply,max_eq_right_iff]
        nlinarith only [hnv v hi.2.2 v' hj.2.2 k,nv,hgap hij]
      rw [h0]
  have hp : integerPositiveDifferences A ⊆ same ∪ left ∪ right := by
    intro z hz
    rcases mem_image.mp hz with ⟨⟨x,y⟩,h,rfl⟩
    exact (hcover x y (mem_product.mp h).1 (mem_product.mp h).2).2
  have hd : integerDifferences A ⊆ full := by
    intro z hz
    rcases mem_image.mp hz with ⟨⟨x,y⟩,h,rfl⟩
    exact (hcover x y (mem_product.mp h).1 (mem_product.mp h).2).1
  have hsame : same.card ≤ D U * D V := by
    dsimp only [same,D]
    rw [← card_product]
    exact card_image_le
  have hleft : left.card ≤ J * diff U := by
    apply le_trans card_image_le
    simp [diff]
  have hright : right.card ≤ J * diff V := by
    apply le_trans card_image_le
    simp [diff]
  refine ⟨A,hc,?_,?_⟩
  · rw [mul_add]
    have h1 := card_union_le same left
    have h2 := card_union_le (same ∪ left) right
    have h3 : D A ≤ (same ∪ left ∪ right).card := card_le_card hp
    omega
  · apply le_trans (card_le_card hd)
    apply le_trans card_image_le
    simp [diff,mul_assoc]

#print axioms one_dim
#print axioms suspend
end
end FixedJoin
