import Witness

namespace Erdos68Witness

set_option maxRecDepth 200000 in
set_option exponentiation.threshold 200000 in
set_option maxHeartbeats 0 in
theorem binary_value : binaryBound = 2 ^ 109993 := by decide

theorem upper_width : upper = lower + 17398 := by decide

theorem scale_pos : 0 < scale := by decide

theorem left_den_pos : 0 < b := by decide

theorem right_den_pos : 0 < d := by decide

end Erdos68Witness

#print axioms Erdos68Witness.binary_value

