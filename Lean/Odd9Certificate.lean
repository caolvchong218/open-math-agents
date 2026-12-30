import Odd9Final
import Odd9Part2005
import Odd9RadixPart2085
import Odd9Part2165
import Odd9RadixPart2245
import Odd9RadixPart2325

namespace Odd9
/-- All indices in the indicated interval are excluded. -/
theorem through2399 (n : ℕ) (lo : 342 ≤ n) (hi : n ≤ 2399) :
    ¬ OMA.S_oeis_a124247.InSeq n := by
  by_cases e : n % 2 = 0
  · exact exclude_even (by omega) e
  have odd : n % 2 = 1 := by omega
  by_cases small : n ≤ 2003
  · exact through2003 n lo small
  by_cases h2005 : n ≤ 2083
  · exact part2005 n (by omega) (by omega) odd
  by_cases h2085 : n ≤ 2163
  · exact Radix.part2085 n (by omega) (by omega) odd
  by_cases h2165 : n ≤ 2243
  · exact part2165 n (by omega) (by omega) odd
  by_cases h2245 : n ≤ 2323
  · exact Radix.part2245 n (by omega) (by omega) odd
  exact Radix.part2325 n (by omega) (by omega) odd

end Odd9
#print axioms Odd9.through2399
