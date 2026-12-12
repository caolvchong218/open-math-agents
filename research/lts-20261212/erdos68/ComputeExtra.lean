import Compute

namespace Erdos68Compute

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tail_quotient_zero :
    (2 * Erdos68Witness.scale) /
      (17399 * (accumulate Erdos68Witness.scale 17397).1 - 1) = 0 := by decide

end Erdos68Compute

#print axioms Erdos68Compute.tail_quotient_zero
