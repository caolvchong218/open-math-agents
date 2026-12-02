import FineGrowth
import SparseProjection
/-! Project prime exponent vectors to obtain an unconditional cofactor lower bound. -/
namespace FineBridge
open Filter Erdos539Geometry
open scoped Pointwise
noncomputable section

lemma diff {ι : Type} [Fintype ι] (F : Finset (ι → ℤ)) :
    F-F ⊆ integerDifferences F := by
  classical
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_sub.mp hz
  simp only [integerDifferences, Finset.mem_image]
  exact ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩

lemma projected {ι : Type} [Fintype ι] (F : Finset (ι → ℤ)) (S : Finset ι) :
    let U := F.image (fun (x : ι → ℤ) (i : ↥S) => x i.val)
    AnchorComb.R2 (U.image integerToReal) ≤ (integerPositiveDifferences F).card^2 := by
  classical
  let r := fun (x : ι → ℤ) (i : ↥S) => x i.val
  let g := fun x => integerToReal (r x)
  let B := (F.image r).image integerToReal
  have hc (s : Bool) (z : ↥S → ℝ) (hz : z ∈ B) :
      AnchorComb.count s B z ≤ (integerPositiveDifferences F).card := by
    unfold AnchorComb.count
    refine le_trans (Finset.card_le_card (t := (integerPositiveDifferences F).image g) ?_) Finset.card_image_le
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    simp only [B,Finset.mem_image] at hx hz
    obtain ⟨_,⟨u,hu,rfl⟩,rfl⟩ := hx
    obtain ⟨_,⟨v,hv,rfl⟩,rfl⟩ := hz
    have hh (a b : ι → ℤ) (ha : a ∈ F) (hb : b ∈ F) :
        (fun i => max (g a i - g b i) 0) ∈ (integerPositiveDifferences F).image g := by
      simp only [integerPositiveDifferences,Finset.mem_image]
      refine ⟨_,⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩,?_⟩
      ext i
      simp [g, r, integerToReal]
    cases s
    · exact hh v u hv hu
    · exact hh u v hu hv
  change AnchorComb.R2 B ≤ _
  unfold AnchorComb.R2
  apply Finset.sup_le
  intro z hz
  rw [AnchorComb.prodAt,pow_two]
  exact Nat.mul_le_mul (hc true z hz) (hc false z hz)

theorem bridge : FineGrowth.Bridge := by
  classical
  intro A hA hN k hk hK
  let F := integerExponentSet A
  have hFcard : F.card = A.card := integerExponentSet_card hA
  have hF : F.Nonempty := Finset.card_pos.mp (by rw [hFcard]; omega)
  have hd : (F-F).card ≤ k*F.card := by
    rw [hFcard]
    exact (Finset.card_le_card (diff F)).trans
      ((integerDifferences_integerExponentSet_card_le hA).trans hK)
  obtain ⟨S,hS,hU⟩ := Sparse539.project F hF k hk hd
  let U := F.image (fun x (i : ↥S) => x i.val)
  let B := U.image integerToReal
  have he : B.card = U.card := by
    apply Finset.card_image_of_injective
    intro x y h
    funext i
    have h' := congrFun h i
    simpa [integerToReal] using h'
  refine ⟨↥S, inferInstance, B, (hF.image _).image _, by simpa using hS, ?_, ?_, ?_⟩
  · rw [he,← hFcard]
    exact hU
  · rw [he,← hFcard]
    exact Finset.card_image_le
  · rw [← integerPositiveDifferences_integerExponentSet_card hA]
    exact projected F S

theorem lower : ∀ᶠ n : ℕ in atTop,
    Real.sqrt (n:ℝ) * Real.exp (Real.sqrt (Real.log n)/9) ≤
        (Erdos539.cofactorThreshold n : ℝ) := FineGrowth.eventual_exp bridge
#print axioms lower
end
end FineBridge
