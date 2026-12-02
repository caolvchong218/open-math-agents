import FixedLower
import FixedUpper
import FixedJoin
import Erdos539PositiveDiff

/-! Matching orders for positive-difference counts in every fixed dimension. -/
namespace Fixed539
open Erdos539Geometry Finset
noncomputable section

/-- Regard a finite set of integer vectors as a set of real vectors. -/
def realize {ι : Type} (A : Finset (ι → ℤ)) : Finset (ι → ℝ) := by
  classical
  exact A.image integerToReal

theorem realize_card {ι : Type} (A : Finset (ι → ℤ)) :
    (realize A).card = A.card := integerToReal_image_card A

theorem realize_D {d : ℕ} (A : Finset (Fin d → ℤ)) :
    (posDiff (realize A)).card = FixedJoin.D A :=
  realPositiveDifferences_integerToReal_image_card A

private lemma min_le_D {ι : Type} [Fintype ι] (A : Finset (ι → ℝ)) :
    MinComb.M A ≤ (posDiff A).card := by
  classical
  unfold MinComb.M
  refine Finset.sup_le fun z hz => (MinComb.min_count true A z).trans ?_
  unfold AnchorComb.count
  apply card_le_card
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact mem_posDiff.mpr ⟨x,hx,z,hz,rfl⟩

/-- A lower bound for all real sets on any index type of size d. -/
theorem real_lower (d : ℕ) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ι : Type) [Fintype ι], Fintype.card ι = d →
    ∀ A : Finset (ι → ℝ), A.Nonempty → c * (A.card:ℝ)^beta d ≤ (posDiff A).card := by
  obtain ⟨c,hc,h⟩ := lower d hd
  refine ⟨c,hc,?_⟩
  intro ι inst hi A hn
  exact (h ι hi A hn).trans (by exact_mod_cast min_le_D A)

private lemma trim {d n : ℕ} (A : Finset (Fin d → ℤ)) (hn : n ≤ A.card) :
    ∃ B : Finset (Fin d → ℤ), B.card = n ∧ (∀ x ∈ B, ∀ i, 0 ≤ x i) ∧
      FixedJoin.D B ≤ FixedJoin.D A := by
  classical
  let : DecidableEq (Fin d → ℤ) := Classical.decEq _
  obtain ⟨U,hs,hc⟩ := exists_subset_card_eq hn
  let f := fun p : U × Fin d => p.1.val p.2
  obtain ⟨m,hm⟩ := (Set.finite_range f).bddBelow
  let g (x : Fin d → ℤ) := fun i => x i - m
  have hinj : Function.Injective g := by
    intro x y h
    funext i
    exact sub_left_inj.mp (congrFun h i)
  refine ⟨U.image g,(card_image_of_injective _ hinj).trans hc,?_,?_⟩
  · intro x hx i
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact sub_nonneg.mpr (hm ⟨(⟨y,hy⟩,i),rfl⟩)
  · apply card_le_card
    intro z hz
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (mem_product.mp hxy).1
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (mem_product.mp hxy).2
    refine mem_image.mpr ⟨(a,b),mem_product.mpr ⟨hs ha,hs hb⟩,?_⟩
    funext i
    dsimp [g]
    congr 1
    ring

/-- Two matching power bounds, with an integer example of every size.
The cardinality of the positive differences is preserved upon casting to reals. -/
theorem exists_fixed_orders (d : ℕ) (hd : 0 < d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ A : Finset (Fin d → ℝ), A.Nonempty →
        c * (A.card:ℝ)^beta d ≤ (posDiff A).card) ∧
      (∀ n : ℕ, 0 < n → ∃ B : Finset (Fin d → ℤ),
        B.card = n ∧ (∀ x ∈ B, ∀ i, 0 ≤ x i) ∧
        (realize B).card = n ∧ (posDiff (realize B)).card = FixedJoin.D B ∧
        (FixedJoin.D B : ℝ) ≤ C * (n:ℝ)^beta d) := by
  obtain ⟨c,hc,hlow⟩ := real_lower d hd
  obtain ⟨C,hC,hup⟩ := upper d hd
  refine ⟨c,C,hc,hC,hlow (Fin d) (Fintype.card_fin d),?_⟩
  intro n hn
  obtain ⟨A,hA,hD⟩ := hup n hn
  obtain ⟨B,hB,hpos,hdiff⟩ := trim A hA
  exact ⟨B,hB,hpos,(realize_card B).trans hB,realize_D B,
    le_trans (by exact_mod_cast hdiff) hD⟩

#print axioms exists_fixed_orders
#print axioms realize_card
#print axioms realize_D
#print axioms real_lower
end
end Fixed539
