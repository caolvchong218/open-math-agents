import Odd9Lite
namespace Odd9
set_option maxRecDepth 85000
set_option maxHeartbeats 80000000
private def c677 : List (Bool × ℕ) := [
  (true,69439), (false,43889), (false,11411), (false,1907),
  (false,10631), (false,3359), (true,7937), (false,971),
  (false,0), (true,15173), (false,393539), (true,2473),
  (true,3847), (true,757), (false,727), (false,1777),
  (true,4013), (false,174431), (false,0), (true,1070309),
  (true,4651), (false,13523), (true,3221), (false,0)]
private theorem score677 : stream 677 (dfDown (677/2) (677/2) 1) c677 = true := by
  decide +kernel

private def c725 : List (Bool × ℕ) := [
  (true,970111), (false,0), (true,40063), (false,0),
  (false,0), (false,0), (false,1129979), (true,2711),
  (true,4793), (false,75479), (true,2647), (true,2819),
  (true,57555221), (false,929), (true,32381), (false,678883),
  (true,1063), (true,305441), (false,229011499), (true,445339),
  (false,1787), (false,0), (true,25601), (false,0)]
private theorem score725 : stream 725 (dfDown (725/2) (725/2) 1) c725 = true := by
  decide +kernel

private def c773 : List (Bool × ℕ) := [
  (true,1056371), (false,5659), (true,7866601), (false,1427),
  (false,0), (false,3368371), (false,321467), (true,1109),
  (true,23563), (false,1399), (false,2087), (false,0),
  (false,2909), (true,971), (false,0), (false,0),
  (false,1014763), (false,2143), (false,0), (false,78179),
  (false,247769), (false,368153), (false,0), (false,199403)]
private theorem score773 : stream 773 (dfDown (773/2) (773/2) 1) c773 = true := by
  decide +kernel

private def c821 : List (Bool × ℕ) := [
  (false,3067), (true,1559), (true,20921), (false,3700211),
  (false,1051), (false,0), (false,8148409), (false,19759),
  (false,2609), (false,53917), (true,33037), (false,0),
  (true,4439779), (true,1531), (true,6763), (true,5857),
  (false,18679), (false,35863), (true,48593), (false,0),
  (false,0), (false,2237), (true,3541), (true,1217)]
private theorem score821 : stream 821 (dfDown (821/2) (821/2) 1) c821 = true := by
  decide +kernel

private def c869 : List (Bool × ℕ) := [
  (false,57899), (true,27779), (true,1109), (true,1753),
  (true,835643), (true,65203), (false,1597), (false,0),
  (false,0), (false,0), (false,5441), (true,5501),
  (true,698779), (false,3461), (false,1579), (false,16339),
  (false,0), (true,42703), (false,4327), (false,8063207),
  (true,1109), (true,9871), (true,2113), (true,285599)]
private theorem score869 : stream 869 (dfDown (869/2) (869/2) 1) c869 = true := by
  decide +kernel

private def c917 : List (Bool × ℕ) := [
  (true,24049), (false,0), (false,1999), (true,765767),
  (true,23159), (true,726599), (false,0), (false,46447),
  (true,224831), (false,0), (false,1487), (false,2999),
  (true,19391), (false,0), (false,15227), (false,1069),
  (true,14557), (false,0), (false,66643), (false,1231),
  (true,4211), (true,5569), (false,0), (false,1287197)]
private theorem score917 : stream 917 (dfDown (917/2) (917/2) 1) c917 = true := by
  decide +kernel

private def c965 : List (Bool × ℕ) := [
  (false,1097), (false,1433), (false,15233), (false,0),
  (false,1171789), (false,13635211), (false,3037), (false,991),
  (false,0), (false,1777), (true,1931), (false,8377),
  (false,0), (false,0), (false,0), (true,0),
  (false,0), (false,181039)]
private theorem score965 : stream 965 (dfDown (965/2) (965/2) 1) c965 = true := by
  decide +kernel

theorem block677 (n : ℕ) (lo : 677 ≤ n) (hi : n ≤ 999) (odd : n % 2 = 1) :
    ¬ OMA.S_oeis_a124247.InSeq n := by
  by_cases h0 : n < 725
  · exact interval 677 723 c677 (by decide) (by decide +kernel) score677 n (by omega) (by omega) odd
  by_cases h1 : n < 773
  · exact interval 725 771 c725 (by decide) (by decide +kernel) score725 n (by omega) (by omega) odd
  by_cases h2 : n < 821
  · exact interval 773 819 c773 (by decide) (by decide +kernel) score773 n (by omega) (by omega) odd
  by_cases h3 : n < 869
  · exact interval 821 867 c821 (by decide) (by decide +kernel) score821 n (by omega) (by omega) odd
  by_cases h4 : n < 917
  · exact interval 869 915 c869 (by decide) (by decide +kernel) score869 n (by omega) (by omega) odd
  by_cases h5 : n < 965
  · exact interval 917 963 c917 (by decide) (by decide +kernel) score917 n (by omega) (by omega) odd
  exact interval 965 999 c965 (by decide) (by decide +kernel) score965 n (by omega) (by omega) odd
end Odd9
#print axioms Odd9.block677
