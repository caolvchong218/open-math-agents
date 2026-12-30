import Odd9Lite
namespace Odd9
set_option maxRecDepth 85000
set_option maxHeartbeats 80000000
private def c2165 : List (Bool × ℕ) := [
  (false,154423), (false,0), (false,118687), (false,0),
  (false,0), (false,0), (false,0), (false,236783),
  (false,306377), (false,31249)]
private theorem score2165 : stream 2165 (dfDown (2165/2) (2165/2) 1) c2165 = true := by
  decide +kernel

private def c2185 : List (Bool × ℕ) := [
  (false,21107), (false,154927), (false,36131), (false,214853),
  (false,0), (true,2707), (true,17417), (false,32159),
  (true,719351), (true,4211)]
private theorem score2185 : stream 2185 (dfDown (2185/2) (2185/2) 1) c2185 = true := by
  decide +kernel

private def c2205 : List (Bool × ℕ) := [
  (false,7789), (false,2609), (true,100863449), (false,0),
  (false,1317461), (true,3557), (false,0), (false,5189),
  (false,0), (true,15329)]
private theorem score2205 : stream 2205 (dfDown (2205/2) (2205/2) 1) c2205 = true := by
  decide +kernel

private def c2225 : List (Bool × ℕ) := [
  (true,21773), (false,201007), (true,4999), (false,0),
  (false,3203), (false,1830341), (true,226669), (false,3323),
  (false,0), (true,9311)]
private theorem score2225 : stream 2225 (dfDown (2225/2) (2225/2) 1) c2225 = true := by
  decide +kernel

theorem part2165 (n : ℕ) (lo : 2165 ≤ n) (hi : n ≤ 2243) (odd : n % 2 = 1) :
    ¬ OMA.S_oeis_a124247.InSeq n := by
  by_cases h2165 : n < 2185
  · exact interval 2165 2183 c2165 (by decide) (by decide +kernel) score2165 n (by omega) (by omega) odd
  by_cases h2185 : n < 2205
  · exact interval 2185 2203 c2185 (by decide) (by decide +kernel) score2185 n (by omega) (by omega) odd
  by_cases h2205 : n < 2225
  · exact interval 2205 2223 c2205 (by decide) (by decide +kernel) score2205 n (by omega) (by omega) odd
  exact interval 2225 2243 c2225 (by decide) (by decide +kernel) score2225 n (by omega) (by omega) odd
end Odd9
#print axioms Odd9.part2165
