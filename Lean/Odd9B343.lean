import Odd9Lite
namespace Odd9
set_option maxRecDepth 85000
set_option maxHeartbeats 80000000
private def c343 : List (Bool × ℕ) := [
  (false,6367), (true,4937), (true,3539), (false,2609),
  (false,641), (false,1019), (false,0), (false,11393),
  (false,0), (false,6122113), (true,3181), (true,130517),
  (false,1847), (true,2927), (true,354743), (false,1117),
  (true,383), (false,0), (false,3049847), (true,0),
  (true,607), (false,2713), (true,14207), (true,43331)]
private theorem score343 : stream 343 (dfDown (343/2) (343/2) 1) c343 = true := by
  decide +kernel

private def c391 : List (Bool × ℕ) := [
  (true,1439), (true,34687), (true,2333), (false,472193),
  (false,1747), (false,3323), (false,123941), (false,4729),
  (false,0), (true,70489), (true,2957), (true,7017397),
  (true,839), (false,23119021), (false,1559), (true,242713),
  (false,5261), (true,22409), (false,0), (false,439),
  (false,0), (false,30047), (false,0), (false,0)]
private theorem score391 : stream 391 (dfDown (391/2) (391/2) 1) c391 = true := by
  decide +kernel

private def c439 : List (Bool × ℕ) := [
  (false,3331), (false,0), (true,653), (false,0),
  (false,51719), (false,3191), (true,1933), (true,2243),
  (false,3411631), (false,0), (false,4957), (true,15439),
  (false,18541), (false,523), (false,1452047), (true,607),
  (false,0), (false,1104811), (false,0), (true,853),
  (true,13457), (true,1979), (false,11171), (false,0)]
private theorem score439 : stream 439 (dfDown (439/2) (439/2) 1) c439 = true := by
  decide +kernel

private def c487 : List (Bool × ℕ) := [
  (true,5279), (false,30853), (false,1873681), (true,757),
  (true,727), (false,3347), (false,0), (true,280613),
  (true,3083), (true,18587), (false,30941), (false,1259),
  (false,8311), (true,3011), (false,1033), (false,28663),
  (false,659), (false,45869), (false,1163329), (false,0),
  (true,661), (false,0), (false,2517661), (true,47387)]
private theorem score487 : stream 487 (dfDown (487/2) (487/2) 1) c487 = true := by
  decide +kernel

private def c535 : List (Bool × ℕ) := [
  (false,1889), (true,577), (false,919), (false,0),
  (false,1063), (false,719), (true,84061), (false,5128001),
  (true,1013), (false,100403), (true,617), (false,45127),
  (false,4423), (false,719), (true,464413), (false,7193),
  (false,2237), (false,0), (false,4129), (false,4003),
  (true,308509), (true,1213), (true,23833), (true,8017)]
private theorem score535 : stream 535 (dfDown (535/2) (535/2) 1) c535 = true := by
  decide +kernel

private def c583 : List (Bool × ℕ) := [
  (true,719), (true,0), (false,1759), (false,4723),
  (true,4093), (true,617), (true,8387), (true,6269),
  (false,1327), (false,2089), (true,3931), (false,28723),
  (false,0), (false,15161), (false,256489), (false,2699),
  (false,1499), (false,1504171), (false,6871), (false,5749),
  (true,4997249), (true,4547), (false,1391057), (true,15271)]
private theorem score583 : stream 583 (dfDown (583/2) (583/2) 1) c583 = true := by
  decide +kernel

private def c631 : List (Bool × ℕ) := [
  (true,1091), (false,0), (false,2357), (true,2111),
  (false,26863), (true,37217), (false,0), (false,3697),
  (true,3769), (true,35327), (true,289063), (true,38371),
  (false,0), (false,2143), (false,1021), (false,2922851),
  (true,92212613), (false,3573991), (false,0), (true,17597),
  (false,326539), (true,5657), (true,24623)]
private theorem score631 : stream 631 (dfDown (631/2) (631/2) 1) c631 = true := by
  decide +kernel

theorem block343 (n : ℕ) (lo : 343 ≤ n) (hi : n ≤ 675) (odd : n % 2 = 1) :
    ¬ OMA.S_oeis_a124247.InSeq n := by
  by_cases h0 : n < 391
  · exact interval 343 389 c343 (by decide) (by decide +kernel) score343 n (by omega) (by omega) odd
  by_cases h1 : n < 439
  · exact interval 391 437 c391 (by decide) (by decide +kernel) score391 n (by omega) (by omega) odd
  by_cases h2 : n < 487
  · exact interval 439 485 c439 (by decide) (by decide +kernel) score439 n (by omega) (by omega) odd
  by_cases h3 : n < 535
  · exact interval 487 533 c487 (by decide) (by decide +kernel) score487 n (by omega) (by omega) odd
  by_cases h4 : n < 583
  · exact interval 535 581 c535 (by decide) (by decide +kernel) score535 n (by omega) (by omega) odd
  by_cases h5 : n < 631
  · exact interval 583 629 c583 (by decide) (by decide +kernel) score583 n (by omega) (by omega) odd
  exact interval 631 675 c631 (by decide) (by decide +kernel) score631 n (by omega) (by omega) odd
end Odd9
#print axioms Odd9.block343
