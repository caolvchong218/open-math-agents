import Witness

namespace Erdos68Compute

/-- Sequential factorial and floor-sum accumulator. -/
def accumulate (D : Nat) : Nat → Nat × Nat
  | 0 => (1, 0)
  | n + 1 =>
    let previous := accumulate D n
    let factorial := (n + 2) * previous.1
    (factorial, previous.2 + D / (factorial - 1))

theorem small_check : (accumulate 16 5).2 = 19 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem computed_lower :
    (accumulate Erdos68Witness.scale 17397).2 = Erdos68Witness.lower := by decide

end Erdos68Compute

#print axioms Erdos68Compute.computed_lower

