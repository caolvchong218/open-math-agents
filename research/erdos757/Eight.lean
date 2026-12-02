import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith

/-! An eight-point witness for the integer diameter problem associated with
Erdős 757. No asymptotic or universal diameter theorem is assumed. -/
namespace IntegerModel
def x (i : Fin 8) : ℤ :=
  match i.val with
  | 0 => 0
  | 1 => 21
  | 2 => 22
  | 3 => 26
  | 4 => 31
  | 5 => 42
  | 6 => 44
  | _ => 62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem distances : ∀ i j k l : Fin 8, i < j → j < k → k < l →
    5 ≤ ({x j - x i, x k - x i, x l - x i, x k - x j, x l - x j, x l - x k} :
      Finset ℤ).card := by
  decide +kernel

theorem increasing : StrictMono x := by
  change ∀ i j : Fin 8, i < j → x i < x j
  decide +kernel

theorem width (f : Fin 8 → ℤ) (hi : Function.Injective f)
    (pres : ∀ i j k, x i + x k = 2*x j → f i + f k = 2*f j) :
    62 ≤ |f 7 - f 0| := by
  have a := pres 0 1 5 (by decide)
  have b := pres 0 2 6 (by decide)
  have c := pres 0 4 7 (by decide)
  have d := pres 1 3 4 (by decide)
  have e := pres 2 5 7 (by decide)
  have h := pres 3 6 7 (by decide)
  have z : f 7 - f 0 = 62*(f 2 - f 1) := by linarith
  have ne : f 2 ≠ f 1 := by intro he; exact (by decide : (2 : Fin 8) ≠ 1) (hi he)
  have hu := le_abs_self (f 7 - f 0)
  have hv := neg_le_abs (f 7 - f 0)
  omega
#print axioms width
#print axioms distances
end IntegerModel
