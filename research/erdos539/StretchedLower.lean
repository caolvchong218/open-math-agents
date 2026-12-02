import AnchorInduction
import CofactorBridge
import CofactorGrowth

/-! Stretched-exponential lower bound for the zero-inclusive Formal Conjectures threshold. -/
namespace Erdos539
open Filter

private theorem geometry : CofactorGrowth.Geometry := by
  intro d A hn hd
  have h := AnchorInduction.bound A hn (by simpa only [Fintype.card_fin] using hd)
  simpa only [Fintype.card_fin, AnchorScalar.E] using h

theorem stretched_log_lower :
    ∀ᶠ n : ℕ in atTop, Real.log (n:ℝ)/2 + Real.sqrt (Real.log n)/10000 ≤
      Real.log (cofactorThreshold n) :=
  CofactorGrowth.eventual_lower CofactorBridge.reduction geometry

theorem stretched_lower :
    ∀ᶠ n : ℕ in atTop, Real.sqrt (n:ℝ) * Real.exp (Real.sqrt (Real.log n)/10000) ≤
      (cofactorThreshold n : ℝ) :=
  CofactorGrowth.eventual_exp CofactorBridge.reduction geometry

#print axioms stretched_log_lower
#print axioms stretched_lower
end Erdos539
