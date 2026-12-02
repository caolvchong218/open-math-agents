import CompressAxes

/-!
The coordinate projection principle for finite integer sets with small
difference sets. The proof only uses compression and elementary counting.
-/
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
namespace Sparse539
open Finset AnchorComb
open scoped Pointwise
noncomputable section
variable {ι : Type} [Fintype ι]

def supp (x : IV ι) := univ.filter (fun i => x i ≠ 0)
@[simp] lemma mem_supp (x : IV ι) (i : ι) : i ∈ supp x ↔ x i ≠ 0 := by simp [supp]
section
variable [DecidableEq ι]
def enc (x : IV ι) (S : Finset ι) : IV ι := fun i => 2*x i - if i ∈ S then 1 else 0
lemma enc_inj {x y : IV ι} {S T : Finset ι} (h : enc x S = enc y T) :
    x=y ∧ S=T := by
  have one (i : ι) : x i = y i ∧ (i ∈ S ↔ i ∈ T) := by
    have he := congrFun h i
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
      simp [enc,hs,ht] at he ⊢ <;> omega
  exact ⟨funext (fun i => (one i).1),Finset.ext (fun i => (one i).2)⟩

lemma support_mass (X : Finset (IV ι)) (hd : Down univ X) :
    ∑ x ∈ X, 2^(supp x).card ≤ (X+X).card := by
  let cube := fun (x : IV ι) => (supp x).powerset.image (enc x)
  have cardcube (x) : (cube x).card = 2^(supp x).card := by
    have inj : Function.Injective (enc x) := fun _ _ h => (enc_inj h).2
    unfold cube
    rw [card_image_of_injective _ inj,
      card_powerset]
  have sub : X.biUnion cube ⊆ X+X := by
    intro z hz
    obtain ⟨x,hx,h⟩ := mem_biUnion.mp hz
    obtain ⟨S,hS,rfl⟩ := mem_image.mp h
    have hsmall : enc x S - x ∈ X := by
      apply (hd x hx).2
      · intro i _
        have hxi := (hd x hx).1 i (mem_univ i)
        by_cases hi : i ∈ S
        · have hp := (mem_supp _ _).mp ((mem_powerset.mp hS) hi)
          simp only [Pi.sub_apply,enc,if_pos hi]; omega
        · simp only [Pi.sub_apply,enc,if_neg hi]; omega
      · simp
    simpa using add_mem_add hsmall hx
  have disj : (↑X : Set (IV ι)).PairwiseDisjoint cube := by
    intro x _ y _ hxy
    apply disjoint_left.mpr
    intro z hx hy
    obtain ⟨S,_,hs⟩ := mem_image.mp hx
    obtain ⟨T,_,ht⟩ := mem_image.mp hy
    exact hxy (enc_inj (hs.trans ht.symm)).1
  have h := card_le_card sub
  rw [card_biUnion disj] at h
  simpa only [cardcube] using h

lemma small (X : Finset (IV ι)) (hd : Down univ X) (k : ℕ) (hk : 0 < k)
    (hK : (X+X).card ≤ k*X.card) :
    X.card ≤ 2*(X.filter (fun x => 2^(supp x).card ≤ 2*k)).card := by
  let p := fun x : IV ι => 2^(supp x).card ≤ 2*k
  let E := X.filter (fun x => ¬p x)
  have h1 : E.card*(2*k) ≤ k*X.card := calc
    _ = ∑ _ ∈ E, 2*k := by simp
    _ ≤ ∑ x ∈ E, 2^(supp x).card := sum_le_sum (by
      intro x hx
      exact le_of_not_ge (mem_filter.mp hx).2)
    _ ≤ ∑ x ∈ X, 2^(supp x).card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; exact Nat.zero_le _)
    _ ≤ _ := (support_mass X hd).trans hK
  have h2 : 2*E.card ≤ X.card := Nat.le_of_mul_le_mul_left
    (show k*(2*E.card) ≤ k*X.card by simpa [mul_assoc,mul_comm,mul_left_comm] using h1) hk
  have h3 := card_filter_add_card_filter_not (s:=X) p
  change (X.filter p).card + E.card = X.card at h3
  change X.card ≤ 2*(X.filter p).card
  omega

lemma supp_add {X : Finset (IV ι)} (h : Down univ X) {x y : IV ι} (hx : x ∈ X) (hy : y ∈ X) :
    supp (x+y) = supp x ∪ supp y := by
  ext i
  have h₁ := (h _ hx).1 i (mem_univ i)
  have h₂ := (h _ hy).1 i (mem_univ i)
  simp only [mem_supp,mem_union,Pi.add_apply]; omega

lemma frequent (X : Finset (IV ι)) (hd : Down univ X) (hn : X.Nonempty)
    (k : ℕ) (hk : 0 < k) (hK : (X+X).card ≤ k*X.card) :
    ∃ (T : Finset ι) (Z : Finset (IV ι)), Z ⊆ X ∧ X.card ≤ 4*k*Z.card ∧
      2^T.card ≤ 4*k^2 ∧ ∀ y ∈ Z, supp y ⊆ T ∧ 2^(supp y).card ≤ 2*k := by
  let Y := X.filter (fun x => 2^(supp x).card ≤ 2*k)
  have hy : X.card ≤ 2*Y.card := small X hd k hk hK
  have hpos := hn.card_pos
  let add := fun (p : IV ι × IV ι) => p.1+p.2
  have sub : ∀ p ∈ Y ×ˢ Y, add p ∈ X+X := by
    intro p hp
    exact add_mem_add (mem_filter.mp (mem_product.mp hp).1).1 (mem_filter.mp (mem_product.mp hp).2).1
  obtain ⟨z,hz,hm⟩ := bucket (Y ×ˢ Y) add (X+X) sub (hn.add hn)
  let B := fib (Y ×ˢ Y) add z
  let Z := B.image Prod.fst
  have he : Z.card = B.card := card_image_of_injOn (by
    intro p hp q hq he
    have hh := (mfib.mp hp).2.trans (mfib.mp hq).2.symm
    change p.1+p.2=q.1+q.2 at hh
    rw [he] at hh
    exact Prod.ext he (add_left_cancel hh))
  have count : X.card ≤ 4*k*Z.card := by
    rw [card_product] at hm
    change Y.card*Y.card ≤ (X+X).card*B.card at hm
    rw [← he] at hm
    apply Nat.le_of_mul_le_mul_left _ hpos
    calc
      _ ≤ (2*Y.card)*(2*Y.card) := Nat.mul_le_mul hy hy
      _ = 4*(Y.card*Y.card) := by ring
      _ ≤ 4*((k*X.card)*Z.card) := Nat.mul_le_mul_left _ (hm.trans (Nat.mul_le_mul_right _ hK))
      _ = _ := by ring
  have hnz : Z.Nonempty := by
    by_contra h; simp [not_nonempty_iff_eq_empty.mp h] at count
    exact hn.ne_empty count
  have prop (x) (hx : x ∈ Z) : x ∈ Y ∧ ∃ y ∈ Y, supp z = supp x ∪ supp y := by
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨hp,heq⟩ := mfib.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    exact ⟨ha,b,hb,heq ▸ supp_add hd (mem_filter.mp ha).1 (mem_filter.mp hb).1⟩
  refine ⟨supp z,Z,fun _ hx => (mem_filter.mp (prop _ hx).1).1,count,?_,?_⟩
  · obtain ⟨x,hx⟩ := hnz
    obtain ⟨ha,y,hb,heq⟩ := prop x hx
    rw [heq]
    calc
      _ ≤ 2^((supp x).card+(supp y).card) := Nat.pow_le_pow_right (by decide) (card_union_le _ _)
      _ = _ * _ := pow_add _ _ _
      _ ≤ (2*k)*(2*k) := Nat.mul_le_mul (mem_filter.mp ha).2 (mem_filter.mp hb).2
      _ = _ := by ring
  · intro x hx
    obtain ⟨ha,y,_,heq⟩ := prop x hx
    rw [heq]
    exact ⟨subset_union_left,(mem_filter.mp ha).2⟩
end

theorem project (F : Finset (ι→ℤ)) (hn : F.Nonempty) (k : ℕ)
    (hk : 0 < k) (hK : (F-F).card ≤ k * F.card) :
    ∃ S : Finset ι, 2^S.card ≤ 2*k ∧
       F.card ≤ 16*k^3*(F.image (fun (x : ι→ℤ) (i : ↥S) => x i.val)).card := by
  classical
  obtain ⟨X,he,hs,hp,hd⟩ := axes F
  have hx : X.Nonempty := card_pos.mp (he.symm ▸ hn.card_pos)
  have hxk : (X+X).card ≤ k*X.card := by rw [he]; exact hs.trans hK
  obtain ⟨T,Z,hZX,hsize,ht,h⟩ := frequent X hd hx k hk hxk
  obtain ⟨S,hS,hm⟩ := bucket Z supp T.powerset (fun x hx => mem_powerset.mpr (h x hx).1)
    ⟨T,mem_powerset.mpr Subset.rfl⟩
  let B := fib Z supp S
  have hc : F.card ≤ 16*k^3*B.card := by
    rw [card_powerset] at hm
    rw [← he]
    calc
      _ ≤ 4*k*Z.card := hsize
      _ ≤ 4*k*((4*k^2)*B.card) := Nat.mul_le_mul_left _ (hm.trans (Nat.mul_le_mul_right _ ht))
      _ = _ := by ring
  have hb : B.Nonempty := by
    by_contra h'; simp [not_nonempty_iff_eq_empty.mp h'] at hc
    exact hn.ne_empty hc
  obtain ⟨a,ha⟩ := hb
  refine ⟨S, (mfib.mp ha).2 ▸ (h _ (mfib.mp ha).1).2,?_⟩
  have inj : (B.image (pr S)).card = B.card := card_image_of_injOn (by
    intro x hx' y hy' heq
    funext j
    by_cases hj : j ∈ S
    · exact congrFun heq ⟨j,hj⟩
    · have nx : j ∉ supp x := by rw [(mfib.mp hx').2]; exact hj
      have ny : j ∉ supp y := by rw [(mfib.mp hy').2]; exact hj
      simp only [mem_supp,not_not] at nx ny
      exact nx.trans ny.symm)
  have hBX : B ⊆ X := (filter_subset _ _).trans hZX
  have hh := (card_le_card (image_subset_image (f:=pr S) hBX)).trans (hp S)
  rw [inj] at hh
  exact hc.trans (Nat.mul_le_mul_left _ hh)
end
end Sparse539
#print axioms Sparse539.project

