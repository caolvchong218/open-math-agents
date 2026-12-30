import Odd9Radix
namespace Odd9.Radix
set_option maxRecDepth 85000
set_option maxHeartbeats 80000000
private def c2085 : List (Bool × ℕ) := [
  (false,0), (true,7079), (true,3709), (false,28201),
  (false,0), (false,4649), (false,0), (true,2917),
  (false,0), (false,3011)]
private theorem score2085 : stream 2085 (dfDown (2085/2) (2085/2) 1) c2085 = true := by
  decide +kernel

private def c2105 : List (Bool × ℕ) := [
  (false,0), (true,5507), (false,0), (false,0),
  (false,169607), (true,246049), (false,6287), (false,4441),
  (true,2843), (true,12647)]
private theorem score2105 : stream 2105 (dfDown (2105/2) (2105/2) 1) c2105 = true := by
  decide +kernel

private def c2125 : List (Bool × ℕ) := [
  (false,2663), (true,12613), (false,0), (false,3643),
  (true,2473), (false,242659), (false,92863), (false,0),
  (false,0), (false,4111)]
private theorem score2125 : stream 2125 (dfDown (2125/2) (2125/2) 1) c2125 = true := by
  decide +kernel

private def c2145 : List (Bool × ℕ) := [
  (false,0), (false,0), (false,56197), (true,3797),
  (true,7177), (false,28789), (true,699073), (false,6229),
  (false,0), (false,0)]
private theorem score2145 : stream 2145 (dfDown (2145/2) (2145/2) 1) c2145 = true := by
  decide +kernel

theorem part2085 (n : ℕ) (lo : 2085 ≤ n) (hi : n ≤ 2163) (odd : n % 2 = 1) :
    ¬ OMA.S_oeis_a124247.InSeq n := by
  by_cases h2085 : n < 2105
  · exact interval 2085 2103 c2085 (by decide) (by decide +kernel) score2085 n (by omega) (by omega) odd
  by_cases h2105 : n < 2125
  · exact interval 2105 2123 c2105 (by decide) (by decide +kernel) score2105 n (by omega) (by omega) odd
  by_cases h2125 : n < 2145
  · exact interval 2125 2143 c2125 (by decide) (by decide +kernel) score2125 n (by omega) (by omega) odd
  exact interval 2145 2163 c2145 (by decide) (by decide +kernel) score2145 n (by omega) (by omega) odd
end Odd9.Radix
#print axioms Odd9.Radix.part2085
