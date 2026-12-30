import Odd9Lite
namespace Odd9
set_option maxRecDepth 85000
set_option maxHeartbeats 80000000
private def c1293 : List (Bool × ℕ) := [
  (true,37201), (false,0), (false,5503), (true,67139),
  (true,1663), (false,0), (false,0), (false,9127),
  (false,0), (false,0), (true,4943), (true,8011),
  (false,2473), (false,9311391211)]
private theorem score1293 : stream 1293 (dfDown (1293/2) (1293/2) 1) c1293 = true := by
  decide +kernel

private def c1321 : List (Bool × ℕ) := [
  (false,1669), (false,109441), (false,4969), (true,39367),
  (true,585517), (false,25189), (true,90529), (true,4643),
  (false,0), (false,0), (true,4933), (false,222269),
  (false,0), (false,16883)]
private theorem score1321 : stream 1321 (dfDown (1321/2) (1321/2) 1) c1321 = true := by
  decide +kernel

private def c1349 : List (Bool × ℕ) := [
  (true,2081), (false,81299), (false,82361), (true,9857),
  (false,0), (false,0), (true,5711), (true,46757),
  (false,0), (false,3067), (false,0), (false,0),
  (false,5323), (false,1609)]
private theorem score1349 : stream 1349 (dfDown (1349/2) (1349/2) 1) c1349 = true := by
  decide +kernel

private def c1377 : List (Bool × ℕ) := [
  (false,0), (false,10273), (false,83605349), (true,2887),
  (false,3181), (false,61751), (false,538157), (false,253601),
  (false,9147851), (true,24223), (false,8837), (false,0),
  (true,12301), (false,0)]
private theorem score1377 : stream 1377 (dfDown (1377/2) (1377/2) 1) c1377 = true := by
  decide +kernel

private def c1405 : List (Bool × ℕ) := [
  (false,15137), (true,97003), (false,2797), (true,4657),
  (false,0), (true,1216591), (false,2731), (false,12049),
  (true,19819), (true,7229), (true,4789), (false,74159),
  (false,208129), (false,4297)]
private theorem score1405 : stream 1405 (dfDown (1405/2) (1405/2) 1) c1405 = true := by
  decide +kernel

private def c1433 : List (Bool × ℕ) := [
  (false,0), (true,220301), (false,2861), (false,0),
  (false,0), (false,0), (true,9929), (true,944803),
  (true,1559), (true,3461), (false,0), (false,1951),
  (false,102769), (true,8707)]
private theorem score1433 : stream 1433 (dfDown (1433/2) (1433/2) 1) c1433 = true := by
  decide +kernel

private def c1461 : List (Bool × ℕ) := [
  (false,0), (false,5843), (false,798929), (true,549751),
  (true,97187), (true,6607), (false,5939), (false,0),
  (false,3919), (false,0), (false,3469), (false,0),
  (true,9778193), (true,449333)]
private theorem score1461 : stream 1461 (dfDown (1461/2) (1461/2) 1) c1461 = true := by
  decide +kernel

private def c1489 : List (Bool × ℕ) := [
  (false,0), (false,2423), (false,0), (false,0),
  (false,0), (true,823717), (true,31607), (true,570949),
  (true,4177), (true,67211), (false,1759), (false,6701),
  (true,3217), (false,83773)]
private theorem score1489 : stream 1489 (dfDown (1489/2) (1489/2) 1) c1489 = true := by
  decide +kernel

private def c1517 : List (Bool × ℕ) := [
  (false,2441), (false,7417), (false,0), (false,3049),
  (true,2341), (false,0), (true,32009), (true,202621),
  (true,2113), (true,20101), (false,0), (true,84871),
  (true,375223), (true,14243)]
private theorem score1517 : stream 1517 (dfDown (1517/2) (1517/2) 1) c1517 = true := by
  decide +kernel

private def c1545 : List (Bool × ℕ) := [
  (false,0), (false,3733), (true,30553), (false,79829),
  (true,2617843), (false,0), (false,0), (false,0),
  (false,0), (false,1128931), (false,3797), (true,114613),
  (true,5791), (true,3491)]
private theorem score1545 : stream 1545 (dfDown (1545/2) (1545/2) 1) c1545 = true := by
  decide +kernel

private def c1573 : List (Bool × ℕ) := [
  (false,0), (true,362333), (true,272917), (false,0),
  (true,4009111), (true,89041), (true,68437), (true,3257),
  (false,0), (true,1951), (true,1547261), (false,0),
  (false,0), (true,1627)]
private theorem score1573 : stream 1573 (dfDown (1573/2) (1573/2) 1) c1573 = true := by
  decide +kernel

private def c1601 : List (Bool × ℕ) := [
  (true,8231), (false,245029)]
private theorem score1601 : stream 1601 (dfDown (1601/2) (1601/2) 1) c1601 = true := by
  decide +kernel

theorem block1293 (n : ℕ) (lo : 1293 ≤ n) (hi : n ≤ 1603) (odd : n % 2 = 1) :
    ¬ OMA.S_oeis_a124247.InSeq n := by
  by_cases h0 : n < 1321
  · exact interval 1293 1319 c1293 (by decide) (by decide +kernel) score1293 n (by omega) (by omega) odd
  by_cases h1 : n < 1349
  · exact interval 1321 1347 c1321 (by decide) (by decide +kernel) score1321 n (by omega) (by omega) odd
  by_cases h2 : n < 1377
  · exact interval 1349 1375 c1349 (by decide) (by decide +kernel) score1349 n (by omega) (by omega) odd
  by_cases h3 : n < 1405
  · exact interval 1377 1403 c1377 (by decide) (by decide +kernel) score1377 n (by omega) (by omega) odd
  by_cases h4 : n < 1433
  · exact interval 1405 1431 c1405 (by decide) (by decide +kernel) score1405 n (by omega) (by omega) odd
  by_cases h5 : n < 1461
  · exact interval 1433 1459 c1433 (by decide) (by decide +kernel) score1433 n (by omega) (by omega) odd
  by_cases h6 : n < 1489
  · exact interval 1461 1487 c1461 (by decide) (by decide +kernel) score1461 n (by omega) (by omega) odd
  by_cases h7 : n < 1517
  · exact interval 1489 1515 c1489 (by decide) (by decide +kernel) score1489 n (by omega) (by omega) odd
  by_cases h8 : n < 1545
  · exact interval 1517 1543 c1517 (by decide) (by decide +kernel) score1517 n (by omega) (by omega) odd
  by_cases h9 : n < 1573
  · exact interval 1545 1571 c1545 (by decide) (by decide +kernel) score1545 n (by omega) (by omega) odd
  by_cases h10 : n < 1601
  · exact interval 1573 1599 c1573 (by decide) (by decide +kernel) score1573 n (by omega) (by omega) odd
  exact interval 1601 1603 c1601 (by decide) (by decide +kernel) score1601 n (by omega) (by omega) odd
end Odd9
#print axioms Odd9.block1293
