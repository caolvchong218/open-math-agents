import Erdos151Through46

/- The graph is 3-15-73-1 in the Ramsey Graph Repository.
https://www.ramseygraphs.org/graph/3-15-73-1
Attributed there to M. Kolodyazhny (2016). Vertex order (zero-based):
[6, 42, 19, 3, 48, 13, 70, 62, 14, 21, 0, 69, 27, 29, 5, 34, 23, 63, 68, 49, 39, 64, 55, 57, 61, 4, 25, 32, 1, 72, 30, 54, 59, 51, 28, 31, 43, 2, 44, 18, 50, 35, 38, 16, 17, 36, 67, 15, 10, 9, 66, 8, 41, 71, 37, 11, 52, 53, 24, 40, 60, 20, 33, 26, 58, 45, 22, 47, 12, 46, 7, 56, 65].
Bit j of row i is the entry in column j, numbering from zero.
Proof adapted from the 46-vertex certificate, including the checker by
https://github.com/lefttosolve2/open-math-agents/blob/70febc63acb9d6fec0bc945b71cd77940e29acf2/proofs/Erdos151.erdos_151.R3.H4.R1.H3.lean
-/
namespace E151Witness73
open SimpleGraph E151Witness46

def adNeighbors : Array Nat := #[
  338563767221914566656, 8977963152597514715136, 4834423922971170045952, 7378783846880927285248,
  1280967852650971267072, 4727373430192871645184, 297494157621372944384, 5991156688986944308224,
  14990833788996812800, 1755719342717654794240, 38273291677545414784, 2658642924813202489344,
  2372806099695798583296, 3274441340283567734816, 2730120377307555169280, 2367546868957171417152,
  481380942243455565856, 4964486755411231245313, 2953813464590724366720, 6014791788621501308928,
  5793187647813224239376, 5318436193480065683968, 168412685311271780481, 4722484359725626460160,
  448234369824393266182, 3836922774255879454756, 479942455332995858576, 4291192277857170621445,
  6395148441978169352, 4879171222602627940369, 623032480448117276736, 2960864765072961569296,
  1185519196426498957316, 6033382349070601033792, 618146211329326237704, 4723028591179806556480,
  1189815612878827700260, 2545943420563202507216, 2901743135795208456, 1275203241691645575425,
  332474864791315448080, 184809714308811352472, 73825397840724134920, 78704907122836055048,
  608895677163880585408, 5312671581971654218497, 58798996776313421992, 4904424411723280450,
  18662952315211483200, 664659247479478289736, 166020698037775768679, 1181168085868365369700,
  1180627790425332287532, 83010401146921813032, 295147916457266155554, 2361187751649061438017,
  590296092417810503228, 147574252785341834247, 1153074479615705632, 2815059291112065,
  288300753756980503, 71193516710482, 149539237429681, 9007289046413698,
  1495912417468944, 73813376697863, 9583901694116502, 145243425205322240,
  18015498139691593, 72673341088210946, 6756030969545362, 36028936773498890,
  35227870822574 ]

def ad (a b : Fin 73) : Bool := (adNeighbors[a.val]!).testBit b.val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ad_symm : ∀ a b : Fin 73, ad a b = ad b a := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ad_loopless : ∀ a : Fin 73, ad a a = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ad_no_triangle :
    ∀ a b : Fin 73, ad a b = true → ∀ c : Fin 73, ad a c = true → ad b c = false := by
  decide +kernel

/-- The 52-vertex graph whose edges are the `true` entries of the adjacency matrix. -/
def G73 : SimpleGraph (Fin 73) where
  Adj a b := ad a b = true
  symm := ⟨by intro a b h; rwa [ad_symm]⟩
  loopless := ⟨by intro a h; exact Bool.noConfusion ((ad_loopless a).symm.trans h)⟩

theorem G73_triFree : G73.CliqueFree 3 := by
  intro t ht
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp ht
  exact Bool.noConfusion ((ad_no_triangle a b hab c hac).symm.trans hbc)


/-- The candidates in each row have been reordered for pruning.
The coverage of every such list is checked below. -/
def rowTable : Array (List (Fin 73)) := #[
  [37,3,54,13,66,70,35,47,11,69,5,38,12,58,36,4,23,7,6,24,8,64,53,14,42,2,19,67,71,21,63,61,15,56,49,72,25,16,46,48,52,28,26,10,31,18,32,44,51,1,40,34,20,33,41,43,30,9],
  [64,28,56,52,41,53,42,68,49,38,43,51,67,36,7,48,40,32,34,8,6,31,23,5,12,9,16,35,4,58,15,29,19,21,10,33,2,26,20,22,11,17,62,3,44,13,25,46,18,45,27,14,39,30,55,37,59],
  [13,31,7,53,6,8,28,34,43,38,9,12,30,4,11,15,18,16,49,41,64,20,21,46,42,26,14,17,37,47,29,19,40,5,22,68,45,70,71,61,69,59,55,23,48,3,63,67,33,62,58,54,35,39,44,10],
  [4,9,6,7,8,12,17,16,24,27,30,18,13,21,31,58,15,44,33,14,20,70,67,5,26,48,40,23,10,39,19,29,32,45,64,59,61,62,35,11,63,37,66,36,55,50,65,47,54,25,69,51,57,60,22],
  [6,45,13,10,18,16,11,5,14,23,12,59,42,54,24,34,17,21,35,44,27,22,30,8,9,33,32,25,63,19,15,55,67,49,47,38,46,7,39,58,48,36,53,43,65,72,68,52,28,57,50,69,51,71],
  [8,6,9,14,7,33,11,19,27,67,69,39,55,12,42,49,40,48,17,37,59,43,34,31,26,18,60,30,44,24,65,15,22,38,21,57,70,20,45,47,29,64,10,63,28,71,68,23,41,35,32,61,66],
  [7,17,21,28,13,10,20,31,45,67,32,43,34,8,65,22,70,29,58,38,66,71,23,24,54,36,56,27,64,11,16,63,19,18,25,57,60,41,59,53,40,9,69,72,52,46,26,39,14,62,12,42],
  [20,11,45,13,40,39,9,54,23,17,14,16,34,12,42,48,60,29,30,35,24,31,38,27,49,58,71,21,33,52,50,28,32,51,65,67,25,69,8,43,55,61,47,53,56,19,68,36,64,57,15],
  [9,11,17,19,42,12,27,57,64,23,16,14,24,54,52,69,43,25,53,26,13,46,33,22,71,29,47,36,10,58,28,48,15,34,70,50,72,67,31,44,21,65,61,55,59,66,56,32,30,68],
  [10,11,13,15,30,18,14,29,12,32,25,23,27,28,22,44,34,35,17,33,20,16,38,24,42,19,49,54,40,47,37,63,60,62,26,48,39,69,52,43,57,41,53,46,50,71,51,36,72],
  [11,12,13,15,30,31,28,18,38,20,21,70,16,29,34,26,64,37,41,35,45,47,19,32,22,23,68,39,55,33,36,58,69,46,59,25,48,67,44,63,52,62,61,40,51,72,71,66,54],
  [32,67,21,31,35,16,58,69,19,36,29,15,22,12,26,17,13,24,27,20,30,66,38,51,18,65,39,43,46,45,47,59,53,70,40,37,55,56,57,72,25,54,60,62,49,63,14,64],
  [32,19,23,25,67,52,28,64,43,14,40,69,24,16,42,26,49,31,15,35,57,58,18,17,13,46,70,55,48,65,53,72,62,59,39,34,22,66,29,68,38,27,41,30,37,36,60],
  [15,17,22,35,24,36,29,21,16,23,20,26,66,18,70,37,27,30,46,39,33,34,51,40,45,42,56,53,59,55,67,60,31,62,14,61,52,65,25,58,48,50,44,72,54,49],
  [30,29,15,24,20,47,21,23,16,27,17,19,18,64,57,26,37,69,33,31,39,53,46,40,43,42,45,70,50,59,58,52,56,25,60,48,65,72,54,62,55,44,61,49,63,67],
  [67,58,48,33,17,69,29,53,19,46,16,26,36,25,22,20,27,55,38,35,18,37,30,31,66,70,44,41,24,21,50,49,65,72,43,56,63,61,32,28,64,57,51,68,47],
  [25,18,17,22,21,38,19,27,46,37,29,33,53,69,36,58,57,64,35,23,28,51,31,66,48,41,50,49,63,70,72,62,61,42,71,44,20,56,34,54,26,24,52,40],
  [24,69,23,48,26,53,54,28,58,33,19,29,37,47,55,35,21,22,30,20,27,38,65,18,57,39,34,49,43,60,46,56,70,45,59,44,50,71,63,41,68,42,62],
  [19,58,55,22,35,39,37,25,30,46,26,40,59,23,62,67,70,20,63,44,21,42,45,57,66,24,34,49,28,65,27,52,72,32,38,56,68,51,64,43,41,60,31],
  [22,23,26,28,27,20,21,29,32,35,38,42,58,67,64,40,71,54,36,69,52,39,62,41,53,59,61,57,25,43,49,51,63,47,45,46,50,37,55,68,33,56],
  [39,25,46,22,54,23,62,33,29,42,27,52,57,26,28,21,34,64,31,38,43,49,70,71,40,35,63,24,51,60,47,45,41,32,50,37,66,44,30,61,56],
  [26,22,46,25,30,55,33,47,29,54,59,27,32,38,24,57,43,64,35,63,42,23,70,28,67,71,49,31,58,65,45,50,68,52,61,56,51,66,44,34],
  [24,38,28,27,26,30,25,34,33,46,58,45,29,70,23,44,54,62,35,37,41,39,36,48,59,71,66,63,32,65,72,69,50,60,55,68,47,57,51],
  [27,25,24,28,26,57,64,70,31,29,41,36,40,32,33,69,42,59,39,58,67,35,34,54,45,61,48,52,66,65,51,60,50,68,44,62,71,63],
  [25,27,30,29,44,34,31,42,35,38,49,28,70,65,48,53,54,50,37,66,47,26,69,40,36,60,61,51,72,43,63,71,41,52,56,32,64,57],
  [27,30,31,58,33,49,45,46,44,39,67,53,40,26,62,48,52,43,37,59,56,63,64,54,66,50,69,47,72,57,60,32,36,51,61,55,65],
  [27,31,30,28,64,32,29,33,34,66,36,47,56,37,57,46,44,39,43,63,40,70,54,50,60,62,61,59,71,53,72,69,41,48,42,52],
  [29,35,42,64,28,33,58,53,57,46,49,38,37,39,62,55,45,65,51,36,66,52,59,41,31,32,44,34,43,68,60,72,30,50,56],
  [29,64,57,42,69,35,70,58,63,38,46,66,47,53,67,65,49,30,56,31,44,72,51,48,68,36,41,32,61,50,43,34,71,52,33],
  [58,33,42,31,34,39,38,30,48,32,40,35,45,41,37,53,47,69,64,36,71,68,59,54,70,62,65,57,60,66,61,50,55,56],
  [38,46,53,39,33,37,36,35,55,49,40,48,67,31,70,45,34,65,51,43,72,68,66,61,60,41,56,50,32,59,44,47,71],
  [33,32,37,35,38,36,41,66,64,40,45,51,55,43,48,44,49,52,58,67,70,72,60,50,56,59,68,53,61,65,34,42,62],
  [34,33,48,44,35,50,39,37,45,41,40,59,55,38,52,43,36,69,57,71,64,67,66,47,61,60,56,72,65,51,63,68],
  [35,37,55,69,47,36,54,40,53,56,41,43,61,59,34,45,50,42,67,39,62,48,52,44,63,51,71,58,46,49,68],
  [35,38,66,36,41,40,70,45,43,46,56,59,58,39,67,53,54,42,51,71,65,62,50,60,49,48,52,44,68,61,72],
  [36,38,41,42,40,64,37,69,39,57,47,71,54,58,66,67,51,45,48,68,62,61,63,60,70,55,49,50,44,65],
  [58,38,40,41,39,46,37,43,48,55,50,47,66,54,67,51,69,52,53,60,62,68,57,64,59,72,65,71,61,56],
  [38,64,53,39,69,54,40,48,62,46,59,66,51,45,41,57,56,68,50,49,70,63,72,44,47,60,61,43,55],
  [58,66,55,69,47,46,40,39,45,51,67,43,63,41,52,72,57,71,68,60,62,42,65,53,70,49,56,64],
  [41,40,47,45,57,55,43,59,46,69,53,67,58,54,51,65,71,52,68,49,60,50,48,42,62,44,63,72],
  [55,66,69,64,51,53,47,45,41,46,43,59,70,56,48,71,61,54,72,67,62,49,42,60,44,63,52],
  [64,45,66,69,51,47,44,46,48,70,62,49,63,42,52,68,71,53,59,60,61,57,43,56,50,72],
  [44,48,46,43,45,49,67,53,54,70,58,64,56,68,52,63,65,60,50,71,57,59,72,62,69,61],
  [64,69,48,46,53,52,67,51,71,59,45,57,56,60,61,50,49,68,44,47,72,70,55,63,65],
  [46,47,51,55,49,45,48,67,52,58,68,70,63,56,62,54,66,60,65,59,61,50,71,72],
  [46,47,67,49,70,55,58,68,50,59,54,64,63,71,60,56,51,52,61,65,57,66,62],
  [49,47,52,48,67,51,53,56,54,71,68,50,70,62,55,69,57,59,63,72,58,66],
  [48,49,50,51,53,54,55,56,57,59,60,61,63,64,65,66,67,68,69,70,71,72],
  [49,70,55,53,50,54,60,59,52,69,63,61,51,62,65,72,71,58,67,68,66],
  [55,50,70,58,63,67,68,57,54,52,56,72,60,51,65,53,62,61,71,64],
  [51,55,53,69,68,58,70,65,61,52,60,54,56,66,59,72,63,62,71,57],
  [53,55,54,67,56,58,60,62,71,61,72,57,52,63,68,64,65,69,66],
  [53,54,56,57,58,59,60,61,62,63,64,65,66,67,68,69,71,72],
  [54,55,56,57,58,59,60,61,62,64,65,67,68,69,70,71,72],
  [55,56,57,58,59,60,61,62,63,64,65,66,67,69,70,71,72],
  [56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,72],
  [57,58,59,60,61,62,63,64,65,66,67,68,70,71,72],
  [58,59,60,61,62,63,64,65,66,68,69,70,71,72],
  [59,61,62,63,64,65,66,67,68,69,70,71,72],
  [60,61,62,63,64,65,66,67,68,69,70,71,72],
  [61,62,63,64,65,66,67,68,69,70,71,72],
  [62,63,64,65,66,67,68,69,70,71,72],
  [63,64,65,66,67,68,69,70,71,72],
  [64,65,66,67,68,69,70,71,72],
  [65,66,67,68,69,70,71,72],
  [66,67,68,69,70,71,72],
  [67,68,69,70,71,72],
  [68,69,70,71,72],
  [69,70,71,72],
  [70,71,72],
  [71,72],
  [72],
  [] ]

def adTail (i : Fin 73) : List (Fin 73) := rowTable[i.val]!

theorem combine (x : Fin 73) (xs : List (Fin 73)) (fuel k : ℕ)
    (skip : Cert.bounded ad fuel (k+1) xs = true)
    (take : Cert.bounded ad fuel k (xs.filter fun y => !ad x y) = true) :
    Cert.bounded ad (fuel+1) (k+1) (x :: xs) = true := by
  rw [Cert.bounded]
  split
  · rfl
  · simp only [skip, take, Bool.and_self]

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
theorem covers_0 : ∀ j : Fin 73, (0 : Fin 73) < j → ad 0 j = false → j ∈ adTail 0 := by decide +kernel
theorem covers_1 : ∀ j : Fin 73, (1 : Fin 73) < j → ad 1 j = false → j ∈ adTail 1 := by decide +kernel
theorem covers_2 : ∀ j : Fin 73, (2 : Fin 73) < j → ad 2 j = false → j ∈ adTail 2 := by decide +kernel
theorem covers_3 : ∀ j : Fin 73, (3 : Fin 73) < j → ad 3 j = false → j ∈ adTail 3 := by decide +kernel
theorem covers_4 : ∀ j : Fin 73, (4 : Fin 73) < j → ad 4 j = false → j ∈ adTail 4 := by decide +kernel
theorem covers_5 : ∀ j : Fin 73, (5 : Fin 73) < j → ad 5 j = false → j ∈ adTail 5 := by decide +kernel
theorem covers_6 : ∀ j : Fin 73, (6 : Fin 73) < j → ad 6 j = false → j ∈ adTail 6 := by decide +kernel
theorem covers_7 : ∀ j : Fin 73, (7 : Fin 73) < j → ad 7 j = false → j ∈ adTail 7 := by decide +kernel
theorem covers_8 : ∀ j : Fin 73, (8 : Fin 73) < j → ad 8 j = false → j ∈ adTail 8 := by decide +kernel
theorem covers_9 : ∀ j : Fin 73, (9 : Fin 73) < j → ad 9 j = false → j ∈ adTail 9 := by decide +kernel
theorem covers_10 : ∀ j : Fin 73, (10 : Fin 73) < j → ad 10 j = false → j ∈ adTail 10 := by decide +kernel
theorem covers_11 : ∀ j : Fin 73, (11 : Fin 73) < j → ad 11 j = false → j ∈ adTail 11 := by decide +kernel
theorem covers_12 : ∀ j : Fin 73, (12 : Fin 73) < j → ad 12 j = false → j ∈ adTail 12 := by decide +kernel
theorem covers_13 : ∀ j : Fin 73, (13 : Fin 73) < j → ad 13 j = false → j ∈ adTail 13 := by decide +kernel
theorem covers_14 : ∀ j : Fin 73, (14 : Fin 73) < j → ad 14 j = false → j ∈ adTail 14 := by decide +kernel
theorem covers_15 : ∀ j : Fin 73, (15 : Fin 73) < j → ad 15 j = false → j ∈ adTail 15 := by decide +kernel
theorem covers_16 : ∀ j : Fin 73, (16 : Fin 73) < j → ad 16 j = false → j ∈ adTail 16 := by decide +kernel
theorem covers_17 : ∀ j : Fin 73, (17 : Fin 73) < j → ad 17 j = false → j ∈ adTail 17 := by decide +kernel
theorem covers_18 : ∀ j : Fin 73, (18 : Fin 73) < j → ad 18 j = false → j ∈ adTail 18 := by decide +kernel
theorem covers_19 : ∀ j : Fin 73, (19 : Fin 73) < j → ad 19 j = false → j ∈ adTail 19 := by decide +kernel
theorem covers_20 : ∀ j : Fin 73, (20 : Fin 73) < j → ad 20 j = false → j ∈ adTail 20 := by decide +kernel
theorem covers_21 : ∀ j : Fin 73, (21 : Fin 73) < j → ad 21 j = false → j ∈ adTail 21 := by decide +kernel
theorem covers_22 : ∀ j : Fin 73, (22 : Fin 73) < j → ad 22 j = false → j ∈ adTail 22 := by decide +kernel
theorem covers_23 : ∀ j : Fin 73, (23 : Fin 73) < j → ad 23 j = false → j ∈ adTail 23 := by decide +kernel
theorem covers_24 : ∀ j : Fin 73, (24 : Fin 73) < j → ad 24 j = false → j ∈ adTail 24 := by decide +kernel
theorem covers_25 : ∀ j : Fin 73, (25 : Fin 73) < j → ad 25 j = false → j ∈ adTail 25 := by decide +kernel
theorem covers_26 : ∀ j : Fin 73, (26 : Fin 73) < j → ad 26 j = false → j ∈ adTail 26 := by decide +kernel
theorem covers_27 : ∀ j : Fin 73, (27 : Fin 73) < j → ad 27 j = false → j ∈ adTail 27 := by decide +kernel
theorem covers_28 : ∀ j : Fin 73, (28 : Fin 73) < j → ad 28 j = false → j ∈ adTail 28 := by decide +kernel
theorem covers_29 : ∀ j : Fin 73, (29 : Fin 73) < j → ad 29 j = false → j ∈ adTail 29 := by decide +kernel
theorem covers_30 : ∀ j : Fin 73, (30 : Fin 73) < j → ad 30 j = false → j ∈ adTail 30 := by decide +kernel
theorem covers_31 : ∀ j : Fin 73, (31 : Fin 73) < j → ad 31 j = false → j ∈ adTail 31 := by decide +kernel
theorem covers_32 : ∀ j : Fin 73, (32 : Fin 73) < j → ad 32 j = false → j ∈ adTail 32 := by decide +kernel
theorem covers_33 : ∀ j : Fin 73, (33 : Fin 73) < j → ad 33 j = false → j ∈ adTail 33 := by decide +kernel
theorem covers_34 : ∀ j : Fin 73, (34 : Fin 73) < j → ad 34 j = false → j ∈ adTail 34 := by decide +kernel
theorem covers_35 : ∀ j : Fin 73, (35 : Fin 73) < j → ad 35 j = false → j ∈ adTail 35 := by decide +kernel
theorem covers_36 : ∀ j : Fin 73, (36 : Fin 73) < j → ad 36 j = false → j ∈ adTail 36 := by decide +kernel
theorem covers_37 : ∀ j : Fin 73, (37 : Fin 73) < j → ad 37 j = false → j ∈ adTail 37 := by decide +kernel
theorem covers_38 : ∀ j : Fin 73, (38 : Fin 73) < j → ad 38 j = false → j ∈ adTail 38 := by decide +kernel
theorem covers_39 : ∀ j : Fin 73, (39 : Fin 73) < j → ad 39 j = false → j ∈ adTail 39 := by decide +kernel
theorem covers_40 : ∀ j : Fin 73, (40 : Fin 73) < j → ad 40 j = false → j ∈ adTail 40 := by decide +kernel
theorem covers_41 : ∀ j : Fin 73, (41 : Fin 73) < j → ad 41 j = false → j ∈ adTail 41 := by decide +kernel
theorem covers_42 : ∀ j : Fin 73, (42 : Fin 73) < j → ad 42 j = false → j ∈ adTail 42 := by decide +kernel
theorem covers_43 : ∀ j : Fin 73, (43 : Fin 73) < j → ad 43 j = false → j ∈ adTail 43 := by decide +kernel
theorem covers_44 : ∀ j : Fin 73, (44 : Fin 73) < j → ad 44 j = false → j ∈ adTail 44 := by decide +kernel
theorem covers_45 : ∀ j : Fin 73, (45 : Fin 73) < j → ad 45 j = false → j ∈ adTail 45 := by decide +kernel
theorem covers_46 : ∀ j : Fin 73, (46 : Fin 73) < j → ad 46 j = false → j ∈ adTail 46 := by decide +kernel
theorem covers_47 : ∀ j : Fin 73, (47 : Fin 73) < j → ad 47 j = false → j ∈ adTail 47 := by decide +kernel
theorem covers_48 : ∀ j : Fin 73, (48 : Fin 73) < j → ad 48 j = false → j ∈ adTail 48 := by decide +kernel
theorem covers_49 : ∀ j : Fin 73, (49 : Fin 73) < j → ad 49 j = false → j ∈ adTail 49 := by decide +kernel
theorem covers_50 : ∀ j : Fin 73, (50 : Fin 73) < j → ad 50 j = false → j ∈ adTail 50 := by decide +kernel
theorem covers_51 : ∀ j : Fin 73, (51 : Fin 73) < j → ad 51 j = false → j ∈ adTail 51 := by decide +kernel
theorem covers_52 : ∀ j : Fin 73, (52 : Fin 73) < j → ad 52 j = false → j ∈ adTail 52 := by decide +kernel
theorem covers_53 : ∀ j : Fin 73, (53 : Fin 73) < j → ad 53 j = false → j ∈ adTail 53 := by decide +kernel
theorem covers_54 : ∀ j : Fin 73, (54 : Fin 73) < j → ad 54 j = false → j ∈ adTail 54 := by decide +kernel
theorem covers_55 : ∀ j : Fin 73, (55 : Fin 73) < j → ad 55 j = false → j ∈ adTail 55 := by decide +kernel
theorem covers_56 : ∀ j : Fin 73, (56 : Fin 73) < j → ad 56 j = false → j ∈ adTail 56 := by decide +kernel
theorem covers_57 : ∀ j : Fin 73, (57 : Fin 73) < j → ad 57 j = false → j ∈ adTail 57 := by decide +kernel
theorem covers_58 : ∀ j : Fin 73, (58 : Fin 73) < j → ad 58 j = false → j ∈ adTail 58 := by decide +kernel
theorem covers_59 : ∀ j : Fin 73, (59 : Fin 73) < j → ad 59 j = false → j ∈ adTail 59 := by decide +kernel
theorem covers_60 : ∀ j : Fin 73, (60 : Fin 73) < j → ad 60 j = false → j ∈ adTail 60 := by decide +kernel
theorem covers_61 : ∀ j : Fin 73, (61 : Fin 73) < j → ad 61 j = false → j ∈ adTail 61 := by decide +kernel
theorem covers_62 : ∀ j : Fin 73, (62 : Fin 73) < j → ad 62 j = false → j ∈ adTail 62 := by decide +kernel
theorem covers_63 : ∀ j : Fin 73, (63 : Fin 73) < j → ad 63 j = false → j ∈ adTail 63 := by decide +kernel
theorem covers_64 : ∀ j : Fin 73, (64 : Fin 73) < j → ad 64 j = false → j ∈ adTail 64 := by decide +kernel
theorem covers_65 : ∀ j : Fin 73, (65 : Fin 73) < j → ad 65 j = false → j ∈ adTail 65 := by decide +kernel
theorem covers_66 : ∀ j : Fin 73, (66 : Fin 73) < j → ad 66 j = false → j ∈ adTail 66 := by decide +kernel
theorem covers_67 : ∀ j : Fin 73, (67 : Fin 73) < j → ad 67 j = false → j ∈ adTail 67 := by decide +kernel
theorem covers_68 : ∀ j : Fin 73, (68 : Fin 73) < j → ad 68 j = false → j ∈ adTail 68 := by decide +kernel
theorem covers_69 : ∀ j : Fin 73, (69 : Fin 73) < j → ad 69 j = false → j ∈ adTail 69 := by decide +kernel
theorem covers_70 : ∀ j : Fin 73, (70 : Fin 73) < j → ad 70 j = false → j ∈ adTail 70 := by decide +kernel
theorem covers_71 : ∀ j : Fin 73, (71 : Fin 73) < j → ad 71 j = false → j ∈ adTail 71 := by decide +kernel
theorem covers_72 : ∀ j : Fin 73, (72 : Fin 73) < j → ad 72 j = false → j ∈ adTail 72 := by decide +kernel

theorem covers (i j : Fin 73) (lt : i < j) (no : ad i j = false) : j ∈ adTail i := by
  fin_cases i
  · exact covers_0 j lt no
  · exact covers_1 j lt no
  · exact covers_2 j lt no
  · exact covers_3 j lt no
  · exact covers_4 j lt no
  · exact covers_5 j lt no
  · exact covers_6 j lt no
  · exact covers_7 j lt no
  · exact covers_8 j lt no
  · exact covers_9 j lt no
  · exact covers_10 j lt no
  · exact covers_11 j lt no
  · exact covers_12 j lt no
  · exact covers_13 j lt no
  · exact covers_14 j lt no
  · exact covers_15 j lt no
  · exact covers_16 j lt no
  · exact covers_17 j lt no
  · exact covers_18 j lt no
  · exact covers_19 j lt no
  · exact covers_20 j lt no
  · exact covers_21 j lt no
  · exact covers_22 j lt no
  · exact covers_23 j lt no
  · exact covers_24 j lt no
  · exact covers_25 j lt no
  · exact covers_26 j lt no
  · exact covers_27 j lt no
  · exact covers_28 j lt no
  · exact covers_29 j lt no
  · exact covers_30 j lt no
  · exact covers_31 j lt no
  · exact covers_32 j lt no
  · exact covers_33 j lt no
  · exact covers_34 j lt no
  · exact covers_35 j lt no
  · exact covers_36 j lt no
  · exact covers_37 j lt no
  · exact covers_38 j lt no
  · exact covers_39 j lt no
  · exact covers_40 j lt no
  · exact covers_41 j lt no
  · exact covers_42 j lt no
  · exact covers_43 j lt no
  · exact covers_44 j lt no
  · exact covers_45 j lt no
  · exact covers_46 j lt no
  · exact covers_47 j lt no
  · exact covers_48 j lt no
  · exact covers_49 j lt no
  · exact covers_50 j lt no
  · exact covers_51 j lt no
  · exact covers_52 j lt no
  · exact covers_53 j lt no
  · exact covers_54 j lt no
  · exact covers_55 j lt no
  · exact covers_56 j lt no
  · exact covers_57 j lt no
  · exact covers_58 j lt no
  · exact covers_59 j lt no
  · exact covers_60 j lt no
  · exact covers_61 j lt no
  · exact covers_62 j lt no
  · exact covers_63 j lt no
  · exact covers_64 j lt no
  · exact covers_65 j lt no
  · exact covers_66 j lt no
  · exact covers_67 j lt no
  · exact covers_68 j lt no
  · exact covers_69 j lt no
  · exact covers_70 j lt no
  · exact covers_71 j lt no
  · exact covers_72 j lt no

end E151Witness73
#print axioms E151Witness73.covers
