import AnchorComb

/-!
A dense monochromatic directed path lemma. The cost depends only on the
number of colors. Its application to coordinate signs gives the box argument.
-/
set_option maxHeartbeats 1800000
namespace Boxes
open Finset AnchorComb
noncomputable section

variable {X T : Type} [DecidableEq X] [Fintype T] [DecidableEq T]

theorem paths (A : Finset X) (hn : A.Nonempty) (c : X → X → T) :
    ∃ x ∈ A, ∃ y ∈ A, ∃ t : T, ∃ B : Finset X,
      B ⊆ A ∧ A.card ≤ (2^Fintype.card T)^4 * (Fintype.card T)^2 * B.card ∧
      ∀ z ∈ B, c x z = t ∧ c z y = t := by
  classical
  let F := fun t x y => if c x y = t then 1 else 0
  let i := fun t z => ∑ x ∈ A, F t x z
  let o := fun t z => ∑ y ∈ A, F t z y
  let profile := fun z => univ.filter (fun t => i t z ≤ o t z)
  obtain ⟨p,_,hp⟩ := bucket A profile univ (fun _ _ => mem_univ _) univ_nonempty
  let E := fib A profile p
  let k := Fintype.card T
  have hc : A.card ≤ 2^k * E.card := by simpa [E,k] using hp
  have he : E ⊆ A := filter_subset _ _
  have htne : (univ : Finset T).Nonempty := by
    obtain ⟨w,hw⟩ := hn
    exact ⟨c w w,mem_univ _⟩
  let pair := fun (u : X × X) => c u.1 u.2
  obtain ⟨t,_,ht⟩ := bucket (E ×ˢ E) pair univ (fun _ _ => mem_univ _) htne
  let count := ∑ x ∈ E, ∑ y ∈ E, F t x y
  have mass : E.card^2 ≤ k*count := by
    simpa only [fib,card_filter,card_product,card_univ,sum_product,pair,F,k,count,pow_two] using ht
  let m := fun z => min (i t z) (o t z)
  have hm : count ≤ ∑ z ∈ A, m z := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=m) he (by intros; omega))
    have hh (z) (hz : z ∈ E) : t ∈ p ↔ i t z ≤ o t z := by
      rw [← (mfib.mp hz).2]; simp [profile]
    by_cases h : t ∈ p
    · unfold count
      rw [sum_comm]
      apply sum_le_sum
      intro z hz
      unfold m
      rw [min_eq_left ((hh z hz).mp h)]
      exact sum_le_sum_of_subset_of_nonneg he (by intros; omega)
    · apply sum_le_sum
      intro z hz
      unfold m
      rw [min_eq_right (le_of_not_ge (mt (hh z hz).mpr h))]
      exact sum_le_sum_of_subset_of_nonneg he (by intros; omega)
  let mid := fun (u : X × X) => A.filter (fun z => c u.1 z = t ∧ c z u.2 = t)
  obtain ⟨xy,hxy,hmax⟩ := exists_max_image (A ×ˢ A) (fun u => (mid u).card) (hn.product hn)
  have ident (x y : X) : (mid (x,y)).card = ∑ z ∈ A, F t x z * F t z y := by
    unfold mid
    rw [card_filter]
    apply sum_congr rfl
    intro z _
    by_cases h : c x z = t <;> by_cases g : c z y = t <;> simp [h,g,F]
  have paths_eq : (∑ z ∈ A, i t z * o t z) = ∑ u ∈ A ×ˢ A, (mid u).card := by
    simp only [sum_product,ident,i,o,sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    exact sum_comm
  have paths_le : (∑ z ∈ A, i t z * o t z) ≤ A.card^2 * (mid xy).card := by
    rw [paths_eq]
    simpa [pow_two] using sum_le_sum hmax
  have hsq : count^2 ≤ A.card^3 * (mid xy).card := calc
    _ ≤ (∑ z ∈ A, m z)^2 := Nat.pow_le_pow_left hm _
    _ ≤ A.card * (∑ z ∈ A, m z ^ 2) := by
      simpa using sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℕ)) m
    _ ≤ A.card * (∑ z ∈ A, i t z * o t z) := Nat.mul_le_mul_left _ (sum_le_sum (by
      intro z _
      rw [pow_two]
      exact Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)))
    _ ≤ A.card * (A.card^2 * (mid xy).card) := Nat.mul_le_mul_left _ paths_le
    _ = _ := by ring
  refine ⟨xy.1,(mem_product.mp hxy).1,xy.2,(mem_product.mp hxy).2,t,mid xy,
    filter_subset _ _,?_,fun _ hz => (mem_filter.mp hz).2⟩
  have ppos : 0 < A.card^3 := pow_pos hn.card_pos _
  apply Nat.le_of_mul_le_mul_left _ ppos
  calc
    _ = A.card^4 := by ring
    _ ≤ (2^k*E.card)^4 := Nat.pow_le_pow_left hc _
    _ = (2^k)^4*(E.card^2)^2 := by ring
    _ ≤ (2^k)^4*(k*count)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left mass _)
    _ = (2^k)^4*k^2*count^2 := by ring
    _ ≤ (2^k)^4*k^2*(A.card^3*(mid xy).card) := Nat.mul_le_mul_left _ hsq
    _ = _ := by unfold k; ring
end
end Boxes
#print axioms Boxes.paths
