import Erdos151Through46

/- The graph is 3-12-52-1 in the Ramsey Graph Repository.
https://www.ramseygraphs.org/graph/3-12-52-1
Attributed there to M. Kolodyazhny (2015). The order of vertices is unchanged.
Bit j of row i is the entry in column j, numbering from zero.
Proof adapted from the 46-vertex certificate, including the checker by
https://github.com/lefttosolve2/open-math-agents/blob/70febc63acb9d6fec0bc945b71cd77940e29acf2/proofs/Erdos151.erdos_151.R3.H4.R1.H3.lean
-/
namespace E151Witness52
open SimpleGraph E151Witness46

private def adNeighbors : Array Nat := #[
  573397729952352, 2287001903776448, 1145434831585792, 1128116154028224,
  52871919899136, 20121991774209, 88235892834315, 915345913184266,
  140881374713856, 6635726579735, 1196339554244608, 616293522999040,
  290856394294552, 466210748695040, 422362860225547, 11125173256640,
  570646543475986, 1477812458356995, 3659178191161440, 2537673650603360,
  583920399691778, 150641704044072, 668571959312644, 8842398861320,
  847231961792576, 2269436295914504, 2256197860354292, 1271315432509440,
  137625338005, 566937965305874, 739013590028292, 4673487766913,
  80334293058336, 1197093329879056, 74766807509054, 1127136916181536,
  141428983497744, 83942719897856, 3131557426495588, 2256275723262085,
  2568498357272581, 2357353484747304, 53483282170368, 3395433651023873,
  435406639204468, 1133872444090386, 143104019662016, 2339830673465600,
  18966593302656, 1126176417450113, 606973502817292, 153656851431426 ]

private def ad (a b : Fin 52) : Bool := (adNeighbors[a.val]!).testBit b.val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ad_symm : ∀ a b : Fin 52, ad a b = ad b a := by
  decide +kernel

private theorem ad_loopless : ∀ a : Fin 52, ad a a = false := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem ad_no_triangle :
    ∀ a b : Fin 52, ad a b = true → ∀ c : Fin 52, ad a c = true → ad b c = false := by
  decide +kernel

/-- The 52-vertex graph whose edges are the `true` entries of the adjacency matrix. -/
private def G52 : SimpleGraph (Fin 52) where
  Adj a b := ad a b = true
  symm := ⟨by intro a b h; rwa [ad_symm]⟩
  loopless := ⟨by intro a h; exact Bool.noConfusion ((ad_loopless a).symm.trans h)⟩

private theorem G52_triFree : G52.CliqueFree 3 := by
  intro t ht
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp ht
  exact Bool.noConfusion ((ad_no_triangle a b hab c hac).symm.trans hbc)

/-- Candidates for the rest of an independent set containing `i` as its least element. -/
private def adTail (i : Fin 52) : List (Fin 52) :=
  (List.finRange 52).filter fun j => decide (i < j) && !ad i j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_0 : Cert.bounded ad 52 10 (adTail 0) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_1 : Cert.bounded ad 52 10 (adTail 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_2 : Cert.bounded ad 52 10 (adTail 2) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_3 : Cert.bounded ad 52 10 (adTail 3) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_4 : Cert.bounded ad 52 10 (adTail 4) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_5 : Cert.bounded ad 52 10 (adTail 5) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_6 : Cert.bounded ad 52 10 (adTail 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_7 : Cert.bounded ad 52 10 (adTail 7) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_8 : Cert.bounded ad 52 10 (adTail 8) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_9 : Cert.bounded ad 52 10 (adTail 9) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_10 : Cert.bounded ad 52 10 (adTail 10) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_11 : Cert.bounded ad 52 10 (adTail 11) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_12 : Cert.bounded ad 52 10 (adTail 12) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_13 : Cert.bounded ad 52 10 (adTail 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_14 : Cert.bounded ad 52 10 (adTail 14) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_15 : Cert.bounded ad 52 10 (adTail 15) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_16 : Cert.bounded ad 52 10 (adTail 16) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_17 : Cert.bounded ad 52 10 (adTail 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_18 : Cert.bounded ad 52 10 (adTail 18) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_19 : Cert.bounded ad 52 10 (adTail 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_20 : Cert.bounded ad 52 10 (adTail 20) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_21 : Cert.bounded ad 52 10 (adTail 21) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_22 : Cert.bounded ad 52 10 (adTail 22) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_23 : Cert.bounded ad 52 10 (adTail 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_24 : Cert.bounded ad 52 10 (adTail 24) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_25 : Cert.bounded ad 52 10 (adTail 25) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_26 : Cert.bounded ad 52 10 (adTail 26) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_27 : Cert.bounded ad 52 10 (adTail 27) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_28 : Cert.bounded ad 52 10 (adTail 28) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_29 : Cert.bounded ad 52 10 (adTail 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_30 : Cert.bounded ad 52 10 (adTail 30) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_31 : Cert.bounded ad 52 10 (adTail 31) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_32 : Cert.bounded ad 52 10 (adTail 32) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_33 : Cert.bounded ad 52 10 (adTail 33) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_34 : Cert.bounded ad 52 10 (adTail 34) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_35 : Cert.bounded ad 52 10 (adTail 35) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_36 : Cert.bounded ad 52 10 (adTail 36) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_37 : Cert.bounded ad 52 10 (adTail 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_38 : Cert.bounded ad 52 10 (adTail 38) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_39 : Cert.bounded ad 52 10 (adTail 39) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_40 : Cert.bounded ad 52 10 (adTail 40) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_41 : Cert.bounded ad 52 10 (adTail 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_42 : Cert.bounded ad 52 10 (adTail 42) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_43 : Cert.bounded ad 52 10 (adTail 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_44 : Cert.bounded ad 52 10 (adTail 44) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_45 : Cert.bounded ad 52 10 (adTail 45) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_46 : Cert.bounded ad 52 10 (adTail 46) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_47 : Cert.bounded ad 52 10 (adTail 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_48 : Cert.bounded ad 52 10 (adTail 48) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_49 : Cert.bounded ad 52 10 (adTail 49) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_50 : Cert.bounded ad 52 10 (adTail 50) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem cap_51 : Cert.bounded ad 52 10 (adTail 51) = true := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem adTail_cap (i : Fin 52) : Cert.bounded ad 52 10 (adTail i) = true := by
  fin_cases i
  · exact cap_0
  · exact cap_1
  · exact cap_2
  · exact cap_3
  · exact cap_4
  · exact cap_5
  · exact cap_6
  · exact cap_7
  · exact cap_8
  · exact cap_9
  · exact cap_10
  · exact cap_11
  · exact cap_12
  · exact cap_13
  · exact cap_14
  · exact cap_15
  · exact cap_16
  · exact cap_17
  · exact cap_18
  · exact cap_19
  · exact cap_20
  · exact cap_21
  · exact cap_22
  · exact cap_23
  · exact cap_24
  · exact cap_25
  · exact cap_26
  · exact cap_27
  · exact cap_28
  · exact cap_29
  · exact cap_30
  · exact cap_31
  · exact cap_32
  · exact cap_33
  · exact cap_34
  · exact cap_35
  · exact cap_36
  · exact cap_37
  · exact cap_38
  · exact cap_39
  · exact cap_40
  · exact cap_41
  · exact cap_42
  · exact cap_43
  · exact cap_44
  · exact cap_45
  · exact cap_46
  · exact cap_47
  · exact cap_48
  · exact cap_49
  · exact cap_50
  · exact cap_51

/-- No 12 vertices of `G52` are independent. -/
private theorem G52_no_indep12 (T : Finset (Fin 52))
    (hind : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ad a b = false) : T.card ≤ 11 := by
  classical
  by_cases hT : T.Nonempty
  · let i := T.min' hT
    have hi : i ∈ T := T.min'_mem hT
    have hcard : (T.erase i).card ≤ 10 := by
      apply Cert.bounded_sound ad 52 10 (adTail i) _ (adTail_cap i)
      · intro j hj
        obtain ⟨hji, hjT⟩ := Finset.mem_erase.mp hj
        have hlt : i < j := lt_of_le_of_ne (T.min'_le j hjT) hji.symm
        have hnj := hind i hi j hjT hji.symm
        exact List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hlt, hnj]⟩
      · intro a ha b hb hne
        exact hind a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hne
    have heq := Finset.card_erase_add_one hi
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hT]

end E151Witness52


/-- Restrict the graph on 52 vertices to the first m vertices. -/
theorem E151Next.witness52Bound {m : ℕ} (hle : m ≤ 52) : Erdos151.H m ≤ 11 := by
  let F : SimpleGraph (Fin m) := E151Witness52.G52.comap (Fin.castLE hle)
  have hF_tri : F.CliqueFree 3 := by
    intro t ht
    apply E151Witness52.G52_triFree (t.image (Fin.castLE hle))
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
      exact ht.isClique ha hb (fun h => huv (by rw [h]))
    · rw [Finset.card_image_of_injective _ (Fin.castLE_injective hle), ht.card_eq]
  obtain ⟨s, hs⟩ := OMA.R_Erdos151_erdos_151_R3.H_attained F hF_tri
  have hcard : (s.image (Fin.castLE hle)).card = Erdos151.H m := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hle), hs.card_eq]
  have h11 : (s.image (Fin.castLE hle)).card ≤ 11 := by
    apply E151Witness52.G52_no_indep12
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact Bool.eq_false_iff.mpr (hs.isIndepSet ha hb (fun he => hxy (congrArg (Fin.castLE hle) he)))
  omega

#print axioms E151Next.witness52Bound
