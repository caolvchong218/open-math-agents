import Odd9Lite
namespace Odd9
set_option maxRecDepth 85000
set_option maxHeartbeats 80000000
private def c1001 : List (Bool × ℕ) := [
  (false,90247), (true,34483), (true,11047), (true,21977),
  (false,10289), (true,10521853), (false,39079), (true,3997219),
  (false,8737), (true,0), (false,18749), (false,213029),
  (true,2447), (true,0), (false,0), (false,4349),
  (true,10861), (false,44497)]
private theorem score1001 : stream 1001 (dfDown (1001/2) (1001/2) 1) c1001 = true := by
  decide +kernel

private def c1037 : List (Bool × ℕ) := [
  (true,7297), (false,8069), (true,7643), (false,0),
  (false,464213), (false,5077), (false,44101), (false,0),
  (false,4966937803), (false,4937), (false,325027), (false,307543),
  (false,0), (false,0), (false,20879), (false,0),
  (false,4363), (false,0)]
private theorem score1037 : stream 1037 (dfDown (1037/2) (1037/2) 1) c1037 = true := by
  decide +kernel

private def c1073 : List (Bool × ℕ) := [
  (false,546709), (false,0), (false,0), (false,3943),
  (false,7187), (true,2347), (false,438899), (true,1451),
  (false,1193), (true,441913), (true,95419), (false,2131),
  (true,45641), (false,162209), (false,13679), (false,5147),
  (false,0), (true,11933)]
private theorem score1073 : stream 1073 (dfDown (1073/2) (1073/2) 1) c1073 = true := by
  decide +kernel

private def c1109 : List (Bool × ℕ) := [
  (false,0), (true,249737), (false,1823), (false,0),
  (false,0), (true,1429), (false,1867), (false,23879),
  (false,9767), (true,306781), (false,0), (true,50587),
  (true,8819), (false,3767), (false,29573), (true,91583),
  (true,52387), (false,66587)]
private theorem score1109 : stream 1109 (dfDown (1109/2) (1109/2) 1) c1109 = true := by
  decide +kernel

private def c1145 : List (Bool × ℕ) := [
  (false,0), (false,0), (true,5119), (false,3559),
  (true,1777), (false,0), (false,11022157), (false,0),
  (false,0), (true,65381), (true,2707), (false,366907),
  (false,1931), (false,0), (false,4603019), (false,0),
  (false,55001), (true,134401)]
private theorem score1145 : stream 1145 (dfDown (1145/2) (1145/2) 1) c1145 = true := by
  decide +kernel

private def c1181 : List (Bool × ℕ) := [
  (true,273283), (false,2707), (false,6263), (false,764051),
  (false,3623), (true,18041), (true,2251), (false,0),
  (false,2741), (true,2017), (false,49363), (true,29297),
  (false,13997), (true,1854791), (false,10301), (true,3989),
  (true,9787), (false,1987)]
private theorem score1181 : stream 1181 (dfDown (1181/2) (1181/2) 1) c1181 = true := by
  decide +kernel

private def c1217 : List (Bool × ℕ) := [
  (true,369959), (false,30517), (false,0), (false,0),
  (false,18773), (false,0), (false,0), (false,2357),
  (true,5701), (false,6317), (false,1619), (false,0),
  (false,282349), (false,854257), (false,7673), (true,5413),
  (false,295333), (false,0)]
private theorem score1217 : stream 1217 (dfDown (1217/2) (1217/2) 1) c1217 = true := by
  decide +kernel

private def c1253 : List (Bool × ℕ) := [
  (false,3089), (false,0), (false,0), (false,0),
  (true,19913), (false,6418589), (false,2657), (true,13591),
  (true,165437), (false,0), (false,0), (false,5791),
  (false,2311), (true,4157), (false,0), (false,1429),
  (true,222799), (false,0)]
private theorem score1253 : stream 1253 (dfDown (1253/2) (1253/2) 1) c1253 = true := by
  decide +kernel

private def c1289 : List (Bool × ℕ) := [
  (false,919631), (true,51427)]
private theorem score1289 : stream 1289 (dfDown (1289/2) (1289/2) 1) c1289 = true := by
  decide +kernel

theorem block1001 (n : ℕ) (lo : 1001 ≤ n) (hi : n ≤ 1291) (odd : n % 2 = 1) :
    ¬ OMA.S_oeis_a124247.InSeq n := by
  by_cases h0 : n < 1037
  · exact interval 1001 1035 c1001 (by decide) (by decide +kernel) score1001 n (by omega) (by omega) odd
  by_cases h1 : n < 1073
  · exact interval 1037 1071 c1037 (by decide) (by decide +kernel) score1037 n (by omega) (by omega) odd
  by_cases h2 : n < 1109
  · exact interval 1073 1107 c1073 (by decide) (by decide +kernel) score1073 n (by omega) (by omega) odd
  by_cases h3 : n < 1145
  · exact interval 1109 1143 c1109 (by decide) (by decide +kernel) score1109 n (by omega) (by omega) odd
  by_cases h4 : n < 1181
  · exact interval 1145 1179 c1145 (by decide) (by decide +kernel) score1145 n (by omega) (by omega) odd
  by_cases h5 : n < 1217
  · exact interval 1181 1215 c1181 (by decide) (by decide +kernel) score1181 n (by omega) (by omega) odd
  by_cases h6 : n < 1253
  · exact interval 1217 1251 c1217 (by decide) (by decide +kernel) score1217 n (by omega) (by omega) odd
  by_cases h7 : n < 1289
  · exact interval 1253 1287 c1253 (by decide) (by decide +kernel) score1253 n (by omega) (by omega) odd
  exact interval 1289 1291 c1289 (by decide) (by decide +kernel) score1289 n (by omega) (by omega) odd
end Odd9
#print axioms Odd9.block1001
