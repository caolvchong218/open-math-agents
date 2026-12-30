import Odd9Radix
namespace Odd9.Radix
set_option maxRecDepth 85000
set_option maxHeartbeats 80000000
private def c2325 : List (Bool × ℕ) := [
  (true,5659), (false,0), (false,0), (false,0),
  (false,0), (true,14447), (false,71419), (false,734497),
  (true,50723), (false,23671)]
private theorem score2325 : stream 2325 (dfDown (2325/2) (2325/2) 1) c2325 = true := by
  decide +kernel

private def c2345 : List (Bool × ℕ) := [
  (false,0), (false,498227), (false,0), (false,0),
  (false,0), (true,16007), (false,357083), (false,0),
  (false,0), (false,3499)]
private theorem score2345 : stream 2345 (dfDown (2345/2) (2345/2) 1) c2345 = true := by
  decide +kernel

private def c2365 : List (Bool × ℕ) := [
  (false,0), (true,3533), (true,3191), (true,4457),
  (false,0), (false,455941), (false,0), (false,4289),
  (false,0), (true,3581)]
private theorem score2365 : stream 2365 (dfDown (2365/2) (2365/2) 1) c2365 = true := by
  decide +kernel

private def c2385 : List (Bool × ℕ) := [
  (true,1009621), (true,9613), (true,1153099), (false,3677),
  (false,4973), (false,0), (false,1488871), (false,0)]
private theorem score2385 : stream 2385 (dfDown (2385/2) (2385/2) 1) c2385 = true := by
  decide +kernel

theorem part2325 (n : ℕ) (lo : 2325 ≤ n) (hi : n ≤ 2399) (odd : n % 2 = 1) :
    ¬ OMA.S_oeis_a124247.InSeq n := by
  by_cases h2325 : n < 2345
  · exact interval 2325 2343 c2325 (by decide) (by decide +kernel) score2325 n (by omega) (by omega) odd
  by_cases h2345 : n < 2365
  · exact interval 2345 2363 c2345 (by decide) (by decide +kernel) score2345 n (by omega) (by omega) odd
  by_cases h2365 : n < 2385
  · exact interval 2365 2383 c2365 (by decide) (by decide +kernel) score2365 n (by omega) (by omega) odd
  exact interval 2385 2399 c2385 (by decide) (by decide +kernel) score2385 n (by omega) (by omega) odd
end Odd9.Radix
#print axioms Odd9.Radix.part2325
