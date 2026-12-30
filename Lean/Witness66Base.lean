import Erdos151Through46

/- The graph is 3-14-66-1 in the Ramsey Graph Repository.
https://www.ramseygraphs.org/graph/3-14-66-1
Attributed there to M. Kolodyazhny (2016). Vertex order (zero-based):
[54, 47, 7, 58, 60, 40, 22, 39, 57, 3, 62, 23, 45, 37, 2, 24, 44, 49, 31, 46, 0, 9, 1, 11, 13, 27, 56, 63, 15, 10, 53, 48, 19, 14, 55, 36, 35, 41, 33, 61, 6, 5, 38, 28, 52, 26, 32, 12, 65, 30, 25, 20, 64, 51, 4, 16, 42, 18, 43, 8, 17, 59, 50, 34, 29, 21].
Bit j of row i is the entry in column j, numbering from zero.
Proof adapted from the 46-vertex certificate, including the checker by
https://github.com/lefttosolve2/open-math-agents/blob/70febc63acb9d6fec0bc945b71cd77940e29acf2/proofs/Erdos151.erdos_151.R3.H4.R1.H3.lean
-/
namespace E151Witness66
open SimpleGraph E151Witness46

def adNeighbors : Array Nat := #[
  37046610559951183872, 46276104945613668352, 39658768845209079808, 61188763274131275776,
  36974623445829552128, 46697844155617705984, 42198735113584508928, 47271085504083787776,
  30041595566186577920, 12310200977457152, 44045257289008480256, 16615608613003591696,
  13915139064842027012, 4144090180153769985, 36898007114506567936, 39235924664835375104,
  336927755608261664, 19744740107601580096, 1190117996531023908, 19328051056243639424,
  756963728615804936, 3838263297736442401, 64587252279195738624, 5049815151323152656,
  29618919106979840, 689145335347413121, 31795483737988350465, 7298084433105911811,
  1801523826148870401, 18451837063112491200, 19602525408060244055, 9229424573487776861,
  2612369946046632025, 14555792325338316816, 614749046254470167, 5910024533448376368,
  23508792253897302704, 27706707862244836356, 2630665134774702242, 4695002617981616288,
  153474249443561632, 2306546782610718784, 27688130526565392960, 11565243844992320008,
  1442277789842540320, 869194763533158280, 4613938918125084694, 18464760716347849346,
  4683744718437942018, 18017011460909576, 576478381011703938, 144186124981048072,
  1152956691709974562, 1649284809567, 708158727128324, 9225624725824,
  282025237951576, 2253011004034055, 53124595779588, 1161110419415136,
  4521227584938120, 11274492620036, 352505288465480, 13342387214754,
  145343375868168, 4244735 ]

def ad (a b : Fin 66) : Bool := (adNeighbors[a.val]!).testBit b.val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ad_symm : ∀ a b : Fin 66, ad a b = ad b a := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ad_loopless : ∀ a : Fin 66, ad a a = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ad_no_triangle :
    ∀ a b : Fin 66, ad a b = true → ∀ c : Fin 66, ad a c = true → ad b c = false := by
  decide +kernel

/-- The 52-vertex graph whose edges are the `true` entries of the adjacency matrix. -/
def G66 : SimpleGraph (Fin 66) where
  Adj a b := ad a b = true
  symm := ⟨by intro a b h; rwa [ad_symm]⟩
  loopless := ⟨by intro a h; exact Bool.noConfusion ((ad_loopless a).symm.trans h)⟩

theorem G66_triFree : G66.CliqueFree 3 := by
  intro t ht
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp ht
  exact Bool.noConfusion ((ad_no_triangle a b hab c hac).symm.trans hbc)


/-- The candidates in each row have been reordered for pruning.
The coverage of every such list is checked below. -/
def rowTable : Array (List (Fin 66)) := #[
  [19,45,12,23,5,29,11,14,48,41,22,55,33,36,46,3,39,44,54,63,50,38,10,15,9,64,60,6,2,51,43,47,20,35,49,18,4,1,7,58,61,42,59,8,62,24,52,37,16,17,40,56],
  [36,39,61,3,42,29,55,45,19,37,60,33,56,54,41,9,59,23,12,11,35,44,16,40,32,64,31,43,24,8,49,62,18,58,25,6,22,26,28,5,17,14,15,21,2,4,10,20,51,13,7],
  [9,35,56,7,59,16,14,11,64,23,44,62,49,24,20,22,55,17,5,28,19,60,33,32,29,63,41,51,45,36,40,42,3,15,50,13,48,52,8,21,4,39,38,25,27,43,26,10,6,47],
  [40,36,33,11,23,35,16,42,38,59,44,21,22,17,55,61,7,18,54,52,41,46,63,37,48,14,47,15,34,10,58,6,26,30,50,5,8,24,27,12,29,9,28,13,19,39,25,4,57],
  [55,17,22,19,42,29,5,24,8,26,27,7,12,9,41,10,59,21,28,14,49,48,61,44,39,47,45,57,16,60,37,40,63,25,18,58,6,62,15,51,43,13,54,38,52,64,50,20],
  [17,23,10,13,11,51,6,8,9,20,54,43,64,7,41,28,48,49,12,27,33,26,55,32,24,25,34,50,19,45,14,47,62,61,30,15,22,56,37,53,29,60,42,31,58,46,57],
  [7,9,14,19,54,23,11,15,51,60,22,61,37,12,33,45,46,44,16,57,8,58,24,40,47,20,50,63,25,64,13,28,27,38,34,36,48,10,49,18,35,26,21,43,39,52],
  [61,24,16,23,9,17,54,28,55,33,20,10,14,51,13,62,64,49,58,56,32,52,34,18,8,21,57,26,27,35,31,22,30,15,42,12,46,44,11,53,48,41,59,43,37],
  [49,12,18,10,22,21,35,20,13,58,17,41,26,11,15,33,40,43,31,25,62,9,59,52,34,37,16,56,24,36,32,60,65,50,39,30,42,57,19,47,27,46,38,29],
  [10,11,27,15,12,59,18,35,52,37,16,46,39,38,57,41,13,64,34,32,14,23,60,25,33,20,31,19,24,56,30,55,65,28,29,58,63,54,62,50,40,61,17],
  [20,15,13,14,11,18,12,64,43,25,60,22,46,23,24,58,49,39,33,40,50,29,28,17,51,63,47,32,26,36,55,42,35,30,59,52,27,53,21,48,41,38],
  [14,17,20,40,18,56,51,64,59,54,60,16,15,25,22,29,37,19,31,42,32,46,33,43,41,45,12,23,36,39,48,13,30,44,53,21,26,27,35,65,34,38],
  [15,13,43,26,41,29,42,19,37,58,33,60,54,45,25,39,16,14,64,24,57,59,55,61,46,30,22,27,31,53,48,44,36,28,65,34,21,49,35,23,18],
  [16,14,19,27,29,23,39,33,40,17,35,31,37,58,41,30,32,28,26,50,25,20,51,45,48,63,54,65,62,21,15,64,43,44,18,34,52,38,53,57],
  [15,16,17,18,19,20,21,22,23,24,25,27,28,29,30,31,32,34,41,44,45,46,47,48,49,50,51,53,54,55,56,57,58,59,60,61,62,63,64],
  [17,19,29,26,27,21,25,22,18,16,31,20,30,58,34,54,37,48,46,45,64,50,60,63,51,41,44,53,57,38,59,62,42,52,32,47,43,56],
  [17,54,25,27,64,23,19,22,60,45,31,20,43,40,21,32,62,38,42,57,49,35,39,37,59,24,36,61,47,34,56,18,63,30,46,44,52,65],
  [18,19,20,21,22,23,24,25,26,28,29,30,31,32,33,35,36,37,38,40,41,42,44,47,50,51,52,53,54,55,56,58,59,61,62,63,65],
  [23,22,46,24,56,31,57,64,54,59,43,38,62,40,37,39,58,25,26,30,20,34,47,21,52,65,61,51,35,49,48,53,63,36,44,28],
  [21,22,20,54,23,41,28,44,31,62,40,26,25,37,34,38,33,61,30,39,27,36,45,63,55,42,57,32,65,46,56,47,29,24,50,60],
  [22,21,23,30,24,35,26,31,58,37,54,44,28,33,61,52,40,36,51,43,49,47,56,45,32,34,53,38,50,64,63,65,25,60,62],
  [24,22,23,25,34,31,30,62,64,57,28,39,40,63,45,41,38,43,32,27,35,26,51,44,48,49,59,42,52,53,36,55,65,47],
  [23,35,28,51,25,62,58,43,26,24,33,34,37,30,48,61,29,60,45,27,31,57,32,44,49,36,56,46,53,47,59,42,55],
  [24,25,27,28,29,30,31,32,33,34,35,36,38,39,40,41,44,45,46,48,49,51,53,54,55,56,59,60,61,63,64,65],
  [64,35,59,37,27,26,25,31,33,34,28,62,40,32,29,60,36,42,49,56,50,58,63,65,46,39,47,55,52,57,30,61],
  [27,30,31,32,26,36,37,33,29,40,38,51,43,39,54,64,45,60,48,49,47,58,65,63,34,57,53,50,61,28,62],
  [34,35,31,58,30,62,37,29,57,39,28,40,41,44,55,38,51,52,33,32,48,45,36,49,53,47,65,27,50,43,42],
  [31,29,28,30,33,35,34,36,39,59,41,60,43,42,38,48,44,45,47,46,32,50,55,65,53,49,57,52,64,63],
  [29,30,31,32,33,34,35,36,39,40,41,44,45,47,48,49,50,51,52,53,54,55,57,58,61,62,63,64,65],
  [39,33,31,32,36,40,30,38,54,48,46,37,59,41,42,51,45,53,63,65,55,50,58,61,56,57,47,60,62],
  [31,32,62,33,36,34,50,47,38,39,42,37,56,35,41,44,54,65,61,55,57,46,59,52,63,48,53,58],
  [34,36,37,35,33,40,54,58,61,51,46,64,55,60,45,49,43,56,59,44,41,57,65,32,62,42,53],
  [35,33,34,36,46,40,52,50,38,64,63,41,55,60,45,51,47,56,59,49,43,57,65,42,62,44,53],
  [34,49,36,39,40,55,35,61,64,58,52,48,51,54,65,53,37,46,45,41,38,50,60,42,43,56],
  [35,36,37,62,38,44,52,39,47,43,48,45,49,57,50,60,58,61,63,46,56,54,53,64,65],
  [38,36,37,43,40,39,42,49,58,51,41,48,44,64,55,53,52,56,63,65,46,59,61,54],
  [38,63,39,40,59,52,37,43,44,51,48,42,65,53,47,46,61,50,45,49,56,60,55],
  [39,40,44,45,61,51,54,48,50,47,60,58,62,41,46,59,57,52,43,42,65,53,56,38],
  [40,39,47,42,60,46,59,48,43,52,50,51,62,45,41,53,57,54,56,44,64,65,63],
  [41,40,42,45,44,43,54,50,60,47,52,64,46,63,57,49,55,61,48,58,65,59],
  [42,44,43,45,41,47,52,54,59,60,65,61,56,51,58,55,63,49,64,62,50],
  [42,44,45,48,43,51,50,46,52,63,57,55,53,56,58,65,64,54,60,62,59],
  [44,45,48,51,43,60,59,46,55,62,58,53,56,50,47,52,61,49,57,65],
  [44,45,54,51,48,59,60,47,46,64,58,49,57,52,50,62,56,65,53],
  [45,54,51,48,46,64,55,47,49,56,59,53,65,62,63,52,61,57],
  [47,46,48,54,57,55,53,56,65,61,50,63,51,62,64,49,60],
  [47,48,52,54,59,61,63,58,53,65,57,64,55,60,56,49,50],
  [48,50,51,60,62,55,59,63,57,53,52,58,61,56,49,65],
  [49,50,51,52,53,54,55,57,58,59,60,61,63,64,65],
  [50,51,52,53,55,56,57,58,59,60,61,62,63,64,65],
  [51,52,53,54,55,56,57,58,60,61,62,63,64,65],
  [52,53,54,55,56,58,59,60,61,62,63,64,65],
  [53,54,55,56,57,58,59,61,62,63,64,65],
  [54,55,56,57,58,59,60,61,62,63,64,65],
  [55,56,57,58,59,60,61,62,63,64,65],
  [56,57,58,59,60,61,62,63,64,65],
  [57,58,59,60,61,62,63,64,65],
  [58,59,60,61,62,63,64,65],
  [59,60,61,62,63,64,65],
  [60,61,62,63,64,65],
  [61,62,63,64,65],
  [62,63,64,65],
  [63,64,65],
  [64,65],
  [65],
  [] ]

def adTail (i : Fin 66) : List (Fin 66) := rowTable[i.val]!

theorem combine (x : Fin 66) (xs : List (Fin 66)) (fuel k : ℕ)
    (skip : Cert.bounded ad fuel (k+1) xs = true)
    (take : Cert.bounded ad fuel k (xs.filter fun y => !ad x y) = true) :
    Cert.bounded ad (fuel+1) (k+1) (x :: xs) = true := by
  rw [Cert.bounded]
  split
  · rfl
  · simp only [skip, take, Bool.and_self]

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
theorem covers_0 : ∀ j : Fin 66, (0 : Fin 66) < j → ad 0 j = false → j ∈ adTail 0 := by decide +kernel
theorem covers_1 : ∀ j : Fin 66, (1 : Fin 66) < j → ad 1 j = false → j ∈ adTail 1 := by decide +kernel
theorem covers_2 : ∀ j : Fin 66, (2 : Fin 66) < j → ad 2 j = false → j ∈ adTail 2 := by decide +kernel
theorem covers_3 : ∀ j : Fin 66, (3 : Fin 66) < j → ad 3 j = false → j ∈ adTail 3 := by decide +kernel
theorem covers_4 : ∀ j : Fin 66, (4 : Fin 66) < j → ad 4 j = false → j ∈ adTail 4 := by decide +kernel
theorem covers_5 : ∀ j : Fin 66, (5 : Fin 66) < j → ad 5 j = false → j ∈ adTail 5 := by decide +kernel
theorem covers_6 : ∀ j : Fin 66, (6 : Fin 66) < j → ad 6 j = false → j ∈ adTail 6 := by decide +kernel
theorem covers_7 : ∀ j : Fin 66, (7 : Fin 66) < j → ad 7 j = false → j ∈ adTail 7 := by decide +kernel
theorem covers_8 : ∀ j : Fin 66, (8 : Fin 66) < j → ad 8 j = false → j ∈ adTail 8 := by decide +kernel
theorem covers_9 : ∀ j : Fin 66, (9 : Fin 66) < j → ad 9 j = false → j ∈ adTail 9 := by decide +kernel
theorem covers_10 : ∀ j : Fin 66, (10 : Fin 66) < j → ad 10 j = false → j ∈ adTail 10 := by decide +kernel
theorem covers_11 : ∀ j : Fin 66, (11 : Fin 66) < j → ad 11 j = false → j ∈ adTail 11 := by decide +kernel
theorem covers_12 : ∀ j : Fin 66, (12 : Fin 66) < j → ad 12 j = false → j ∈ adTail 12 := by decide +kernel
theorem covers_13 : ∀ j : Fin 66, (13 : Fin 66) < j → ad 13 j = false → j ∈ adTail 13 := by decide +kernel
theorem covers_14 : ∀ j : Fin 66, (14 : Fin 66) < j → ad 14 j = false → j ∈ adTail 14 := by decide +kernel
theorem covers_15 : ∀ j : Fin 66, (15 : Fin 66) < j → ad 15 j = false → j ∈ adTail 15 := by decide +kernel
theorem covers_16 : ∀ j : Fin 66, (16 : Fin 66) < j → ad 16 j = false → j ∈ adTail 16 := by decide +kernel
theorem covers_17 : ∀ j : Fin 66, (17 : Fin 66) < j → ad 17 j = false → j ∈ adTail 17 := by decide +kernel
theorem covers_18 : ∀ j : Fin 66, (18 : Fin 66) < j → ad 18 j = false → j ∈ adTail 18 := by decide +kernel
theorem covers_19 : ∀ j : Fin 66, (19 : Fin 66) < j → ad 19 j = false → j ∈ adTail 19 := by decide +kernel
theorem covers_20 : ∀ j : Fin 66, (20 : Fin 66) < j → ad 20 j = false → j ∈ adTail 20 := by decide +kernel
theorem covers_21 : ∀ j : Fin 66, (21 : Fin 66) < j → ad 21 j = false → j ∈ adTail 21 := by decide +kernel
theorem covers_22 : ∀ j : Fin 66, (22 : Fin 66) < j → ad 22 j = false → j ∈ adTail 22 := by decide +kernel
theorem covers_23 : ∀ j : Fin 66, (23 : Fin 66) < j → ad 23 j = false → j ∈ adTail 23 := by decide +kernel
theorem covers_24 : ∀ j : Fin 66, (24 : Fin 66) < j → ad 24 j = false → j ∈ adTail 24 := by decide +kernel
theorem covers_25 : ∀ j : Fin 66, (25 : Fin 66) < j → ad 25 j = false → j ∈ adTail 25 := by decide +kernel
theorem covers_26 : ∀ j : Fin 66, (26 : Fin 66) < j → ad 26 j = false → j ∈ adTail 26 := by decide +kernel
theorem covers_27 : ∀ j : Fin 66, (27 : Fin 66) < j → ad 27 j = false → j ∈ adTail 27 := by decide +kernel
theorem covers_28 : ∀ j : Fin 66, (28 : Fin 66) < j → ad 28 j = false → j ∈ adTail 28 := by decide +kernel
theorem covers_29 : ∀ j : Fin 66, (29 : Fin 66) < j → ad 29 j = false → j ∈ adTail 29 := by decide +kernel
theorem covers_30 : ∀ j : Fin 66, (30 : Fin 66) < j → ad 30 j = false → j ∈ adTail 30 := by decide +kernel
theorem covers_31 : ∀ j : Fin 66, (31 : Fin 66) < j → ad 31 j = false → j ∈ adTail 31 := by decide +kernel
theorem covers_32 : ∀ j : Fin 66, (32 : Fin 66) < j → ad 32 j = false → j ∈ adTail 32 := by decide +kernel
theorem covers_33 : ∀ j : Fin 66, (33 : Fin 66) < j → ad 33 j = false → j ∈ adTail 33 := by decide +kernel
theorem covers_34 : ∀ j : Fin 66, (34 : Fin 66) < j → ad 34 j = false → j ∈ adTail 34 := by decide +kernel
theorem covers_35 : ∀ j : Fin 66, (35 : Fin 66) < j → ad 35 j = false → j ∈ adTail 35 := by decide +kernel
theorem covers_36 : ∀ j : Fin 66, (36 : Fin 66) < j → ad 36 j = false → j ∈ adTail 36 := by decide +kernel
theorem covers_37 : ∀ j : Fin 66, (37 : Fin 66) < j → ad 37 j = false → j ∈ adTail 37 := by decide +kernel
theorem covers_38 : ∀ j : Fin 66, (38 : Fin 66) < j → ad 38 j = false → j ∈ adTail 38 := by decide +kernel
theorem covers_39 : ∀ j : Fin 66, (39 : Fin 66) < j → ad 39 j = false → j ∈ adTail 39 := by decide +kernel
theorem covers_40 : ∀ j : Fin 66, (40 : Fin 66) < j → ad 40 j = false → j ∈ adTail 40 := by decide +kernel
theorem covers_41 : ∀ j : Fin 66, (41 : Fin 66) < j → ad 41 j = false → j ∈ adTail 41 := by decide +kernel
theorem covers_42 : ∀ j : Fin 66, (42 : Fin 66) < j → ad 42 j = false → j ∈ adTail 42 := by decide +kernel
theorem covers_43 : ∀ j : Fin 66, (43 : Fin 66) < j → ad 43 j = false → j ∈ adTail 43 := by decide +kernel
theorem covers_44 : ∀ j : Fin 66, (44 : Fin 66) < j → ad 44 j = false → j ∈ adTail 44 := by decide +kernel
theorem covers_45 : ∀ j : Fin 66, (45 : Fin 66) < j → ad 45 j = false → j ∈ adTail 45 := by decide +kernel
theorem covers_46 : ∀ j : Fin 66, (46 : Fin 66) < j → ad 46 j = false → j ∈ adTail 46 := by decide +kernel
theorem covers_47 : ∀ j : Fin 66, (47 : Fin 66) < j → ad 47 j = false → j ∈ adTail 47 := by decide +kernel
theorem covers_48 : ∀ j : Fin 66, (48 : Fin 66) < j → ad 48 j = false → j ∈ adTail 48 := by decide +kernel
theorem covers_49 : ∀ j : Fin 66, (49 : Fin 66) < j → ad 49 j = false → j ∈ adTail 49 := by decide +kernel
theorem covers_50 : ∀ j : Fin 66, (50 : Fin 66) < j → ad 50 j = false → j ∈ adTail 50 := by decide +kernel
theorem covers_51 : ∀ j : Fin 66, (51 : Fin 66) < j → ad 51 j = false → j ∈ adTail 51 := by decide +kernel
theorem covers_52 : ∀ j : Fin 66, (52 : Fin 66) < j → ad 52 j = false → j ∈ adTail 52 := by decide +kernel
theorem covers_53 : ∀ j : Fin 66, (53 : Fin 66) < j → ad 53 j = false → j ∈ adTail 53 := by decide +kernel
theorem covers_54 : ∀ j : Fin 66, (54 : Fin 66) < j → ad 54 j = false → j ∈ adTail 54 := by decide +kernel
theorem covers_55 : ∀ j : Fin 66, (55 : Fin 66) < j → ad 55 j = false → j ∈ adTail 55 := by decide +kernel
theorem covers_56 : ∀ j : Fin 66, (56 : Fin 66) < j → ad 56 j = false → j ∈ adTail 56 := by decide +kernel
theorem covers_57 : ∀ j : Fin 66, (57 : Fin 66) < j → ad 57 j = false → j ∈ adTail 57 := by decide +kernel
theorem covers_58 : ∀ j : Fin 66, (58 : Fin 66) < j → ad 58 j = false → j ∈ adTail 58 := by decide +kernel
theorem covers_59 : ∀ j : Fin 66, (59 : Fin 66) < j → ad 59 j = false → j ∈ adTail 59 := by decide +kernel
theorem covers_60 : ∀ j : Fin 66, (60 : Fin 66) < j → ad 60 j = false → j ∈ adTail 60 := by decide +kernel
theorem covers_61 : ∀ j : Fin 66, (61 : Fin 66) < j → ad 61 j = false → j ∈ adTail 61 := by decide +kernel
theorem covers_62 : ∀ j : Fin 66, (62 : Fin 66) < j → ad 62 j = false → j ∈ adTail 62 := by decide +kernel
theorem covers_63 : ∀ j : Fin 66, (63 : Fin 66) < j → ad 63 j = false → j ∈ adTail 63 := by decide +kernel
theorem covers_64 : ∀ j : Fin 66, (64 : Fin 66) < j → ad 64 j = false → j ∈ adTail 64 := by decide +kernel
theorem covers_65 : ∀ j : Fin 66, (65 : Fin 66) < j → ad 65 j = false → j ∈ adTail 65 := by decide +kernel

theorem covers (i j : Fin 66) (lt : i < j) (no : ad i j = false) : j ∈ adTail i := by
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

end E151Witness66
#print axioms E151Witness66.covers
