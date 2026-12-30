import Odd9Radix
namespace Odd9.Radix
set_option maxRecDepth 85000
set_option maxHeartbeats 80000000
private def c2245 : List (Bool × ℕ) := [
  (false,0), (false,0), (false,5437), (false,0),
  (false,265451), (false,0), (false,8311), (false,5023),
  (false,284803), (true,39667)]
private theorem score2245 : stream 2245 (dfDown (2245/2) (2245/2) 1) c2245 = true := by
  decide +kernel

private def c2265 : List (Bool × ℕ) := [
  (false,0), (false,0), (false,0), (true,13417),
  (false,0), (false,5351), (false,270619), (false,5813),
  (false,537497), (false,0)]
private theorem score2265 : stream 2265 (dfDown (2265/2) (2265/2) 1) c2265 = true := by
  decide +kernel

private def c2285 : List (Bool × ℕ) := [
  (false,26647), (true,2423), (false,0), (true,12727357),
  (false,10151), (false,0), (false,2927), (false,0),
  (false,0), (false,12437)]
private theorem score2285 : stream 2285 (dfDown (2285/2) (2285/2) 1) c2285 = true := by
  decide +kernel

private def c2305 : List (Bool × ℕ) := [
  (true,45191), (false,34123), (false,12491), (true,19406969),
  (false,21839), (true,5861), (true,4211), (false,3203),
  (true,2659), (false,232079)]
private theorem score2305 : stream 2305 (dfDown (2305/2) (2305/2) 1) c2305 = true := by
  decide +kernel

theorem part2245 (n : ℕ) (lo : 2245 ≤ n) (hi : n ≤ 2323) (odd : n % 2 = 1) :
    ¬ OMA.S_oeis_a124247.InSeq n := by
  by_cases h2245 : n < 2265
  · exact interval 2245 2263 c2245 (by decide) (by decide +kernel) score2245 n (by omega) (by omega) odd
  by_cases h2265 : n < 2285
  · exact interval 2265 2283 c2265 (by decide) (by decide +kernel) score2265 n (by omega) (by omega) odd
  by_cases h2285 : n < 2305
  · exact interval 2285 2303 c2285 (by decide) (by decide +kernel) score2285 n (by omega) (by omega) odd
  exact interval 2305 2323 c2305 (by decide) (by decide +kernel) score2305 n (by omega) (by omega) odd
end Odd9.Radix
#print axioms Odd9.Radix.part2245
