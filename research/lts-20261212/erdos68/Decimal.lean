namespace Erdos68Certificate

set_option maxRecDepth 200000 in
set_option exponentiation.threshold 200000 in
set_option maxHeartbeats 0 in
theorem decimal_comparison : (10 : Nat) ^ 33110 < 2 ^ 109993 := by decide

theorem decimal_bound {q : Nat} (h : 2 ^ 109993 ≤ q) : 10 ^ 33110 < q :=
  Nat.lt_of_lt_of_le decimal_comparison h

end Erdos68Certificate

#print axioms Erdos68Certificate.decimal_comparison
