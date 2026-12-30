import Odd9Even
import Odd9B343
import Odd9B677
import Odd9B1001
import Odd9B1293
import Odd9B1605

namespace Odd9
/-- Every index in this closed interval is excluded. -/
theorem through2003 (n : ℕ) (lo : 342 ≤ n) (hi : n ≤ 2003) :
    ¬ OMA.S_oeis_a124247.InSeq n := by
  by_cases e : n % 2 = 0
  · exact exclude_even (by omega) e
  have odd : n % 2 = 1 := by omega
  by_cases h343 : n < 677
  · exact block343 n (by omega) (by omega) odd
  by_cases h677 : n < 1001
  · exact block677 n (by omega) (by omega) odd
  by_cases h1001 : n < 1293
  · exact block1001 n (by omega) (by omega) odd
  by_cases h1293 : n < 1605
  · exact block1293 n (by omega) (by omega) odd
  exact block1605 n (by omega) hi odd
end Odd9
#print axioms Odd9.through2003
