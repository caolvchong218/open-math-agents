import Odd9Lite
namespace Odd9
set_option maxRecDepth 85000
set_option maxHeartbeats 80000000
private def c2005 : List (Bool × ℕ) := [
  (false,0), (true,5849), (false,0), (false,0),
  (false,36083), (true,15461), (false,0), (false,184259),
  (false,2843), (true,4049)]
private theorem score2005 : stream 2005 (dfDown (2005/2) (2005/2) 1) c2005 = true := by
  decide +kernel

private def c2025 : List (Bool × ℕ) := [
  (false,27143), (false,15601), (true,194003), (true,435569),
  (true,64373), (false,5857), (false,0), (false,0),
  (true,7499), (true,0)]
private theorem score2025 : stream 2025 (dfDown (2025/2) (2025/2) 1) c2025 = true := by
  decide +kernel

private def c2045 : List (Bool × ℕ) := [
  (false,0), (false,5009), (false,3623), (false,0),
  (false,19571), (false,13171), (false,0), (false,3187),
  (false,0), (false,0)]
private theorem score2045 : stream 2045 (dfDown (2045/2) (2045/2) 1) c2045 = true := by
  decide +kernel

private def c2065 : List (Bool × ℕ) := [
  (false,1932869), (false,4951), (false,20563), (false,5927),
  (false,0), (false,0), (false,1111067), (true,113749),
  (false,0), (false,2713)]
private theorem score2065 : stream 2065 (dfDown (2065/2) (2065/2) 1) c2065 = true := by
  decide +kernel

theorem part2005 (n : ℕ) (lo : 2005 ≤ n) (hi : n ≤ 2083) (odd : n % 2 = 1) :
    ¬ OMA.S_oeis_a124247.InSeq n := by
  by_cases h2005 : n < 2025
  · exact interval 2005 2023 c2005 (by decide) (by decide +kernel) score2005 n (by omega) (by omega) odd
  by_cases h2025 : n < 2045
  · exact interval 2025 2043 c2025 (by decide) (by decide +kernel) score2025 n (by omega) (by omega) odd
  by_cases h2045 : n < 2065
  · exact interval 2045 2063 c2045 (by decide) (by decide +kernel) score2045 n (by omega) (by omega) odd
  exact interval 2065 2083 c2065 (by decide) (by decide +kernel) score2065 n (by omega) (by omega) odd
end Odd9
#print axioms Odd9.part2005
