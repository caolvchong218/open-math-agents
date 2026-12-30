import High13Private23
import High13LightTwo61

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U S L : Finset (Fin n)} {z : Fin n}

/-- Relative to a maximum independent triple in the bare-edge graph,
each row with a unique neighbour in the triple costs at most two
extra units. Three such rows cannot all have separate partners. -/
private theorem triple_light23 (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 10)
    (ls : L ⊆ active G U z) (low : ∀ x ∈ L, bareCore G U x ≤ 3)
    (lim : ∀ T ⊆ L, Clean61 G T → T.card ≤ 3)
    (sl : S ⊆ L) (no : Clean61 G S) (sz : S.card = 3) :
    4 * L.card ≤ 16 + ∑ x ∈ L, light61 G U x := by
  let B := L \ S
  let P := B.filter (fun x => (S.filter (Bare G x)).card = 1)
  let R := P.filter (fun x => bareCore G U x = 1)
  have bound : P.card + R.card ≤ 4 := Match23.private_count G D hz hd ls lim sl no sz
    (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
  have point (x : Fin n) (xb : x ∈ B) :
      4 ≤ light61 G U x + (S.filter (Bare G x)).card +
        (if x ∈ P then 1 else 0) + (if x ∈ R then 1 else 0) := by
    obtain ⟨xl,xs⟩ := mem_sdiff.mp xb
    have pos : 0 < (S.filter (Bare G x)).card := by
      by_contra! bad
      have no' := insert61 G (x := x) no (by
        intro y hy br
        have h : 0 < (S.filter (Bare G x)).card := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,br⟩⟩
        omega)
      have le := lim _ (insert_subset xl sl) no'
      rw [card_insert_of_notMem xs,sz] at le
      omega
    have ge : (S.filter (Bare G x)).card ≤ bareCore G U x := by
      apply card_le_card
      intro y hy
      obtain ⟨ys,xy⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr xy.1,active_sub G (ls (sl ys))⟩,xy⟩
    have := (light_bounds61 G U x).1
    simp only [R,P,mem_filter,xb,true_and]
    split_ifs <;> omega
  have flip : (∑ x ∈ B, (S.filter (Bare G x)).card) =
      ∑ y ∈ S, (B.filter (Bare G y)).card := by
    simp only [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro x _
    have eq : Bare G x y ↔ Bare G y x := ⟨bare_reverse G,bare_reverse G⟩
    simp only [eq]
  have charge (y : Fin n) (ys : y ∈ S) :
      (B.filter (Bare G y)).card ≤ light61 G U y := by
    apply le_trans (b := bareCore G U y)
    · apply card_le_card
      intro x hx
      obtain ⟨xb,yx⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr yx.1,
        active_sub G (ls (mem_sdiff.mp xb).1)⟩,yx⟩
    have := (light_bounds61 G U y).1
    have := low y (sl ys)
    omega

  have h := sum_le_sum point
  simp only [sum_const,smul_eq_mul,sum_add_distrib,← card_filter,flip] at h
  have pe : B.filter (· ∈ P) = P := by ext x; simp [P]
  have re : B.filter (· ∈ R) = R := by ext x; simp [R,P,and_assoc]
  rw [pe,re] at h
  have b := sum_le_sum charge
  have c : B.card = L.card - S.card := card_sdiff_of_subset sl
  have e : (∑ x ∈ B, light61 G U x) + (∑ x ∈ S, light61 G U x) =
      ∑ x ∈ L, light61 G U x := sum_sdiff sl
  omega

theorem active_two16 (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 10) :
    4 * (active G U z).card ≤ 16 + ∑ u ∈ active G U z, light61 G U u := by
  let A := active G U z
  let L := A.filter (fun x => bareCore G U x ≤ 3)
  by_cases ex : ∃ S ⊆ L, Clean61 G S ∧ S.card = 4
  · obtain ⟨S,sub,no,sz⟩ := ex
    exact four_light61 G D hz hd (sub.trans (filter_subset _ _)) no sz
      (fun _ h => (mem_filter.mp (sub h)).2)
  have lim (T : Finset (Fin n)) (tl : T ⊆ L) (ind : Clean61 G T) : T.card ≤ 3 := by
    by_contra! big
    obtain ⟨S,st,sz⟩ := exists_subset_card_eq (show 4 ≤ T.card by omega)
    exact ex ⟨S,st.trans tl,fun x hx y hy => ind x (st hx) y (st hy),sz⟩
  by_cases triple : ∃ S ⊆ L, Clean61 G S ∧ S.card = 3
  · obtain ⟨S,sl,no,sz⟩ := triple
    have hit := triple_light23 G D hz hd (show L ⊆ A from filter_subset _ _)
      (fun x hx => (mem_filter.mp hx).2) lim sl no sz
    have rest (x : Fin n) (hx : x ∈ A \ L) : 4 ≤ light61 G U x := by
      have big : ¬ bareCore G U x ≤ 3 := fun lt =>
        (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,lt⟩)
      have := (light_bounds61 G U x).1
      omega
    have pay := sum_le_sum rest
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset (show L ⊆ A from filter_subset _ _)] at pay
    have eq := sum_sdiff (f := light61 G U) (show L ⊆ A from filter_subset _ _)
    change 4 * A.card ≤ 16 + ∑ u ∈ A, light61 G U u
    omega
  have lim2 (T : Finset (Fin n)) (tl : T ⊆ L) (ind : Clean61 G T) : T.card ≤ 2 := by
    have le := lim T tl ind
    have ne : T.card ≠ 3 := fun h => triple ⟨T,tl,ind,h⟩
    omega
  have w := bare_greedy_price_light G 4 6 (by
    intro b
    by_cases lb : 4 ≤ b
    · rw [Nat.sub_eq_zero_of_le lb,mul_zero]; decide
    have ub : b ≤ 3 := by omega
    interval_cases b <;> decide) U 2 (show L ⊆ U from (filter_subset _ _).trans (active_sub G)) lim2
  have eq : (∑ x ∈ A, (4 - bareCore G U x)) = ∑ x ∈ L, (4 - bareCore G U x) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro x xa xl
    have hi : ¬ bareCore G U x ≤ 3 := fun e => xl (mem_filter.mpr ⟨xa,e⟩)
    omega
  have h := sum_le_sum (s := A) (f := fun _ => (4 : ℕ))
    (g := fun x => (4 - bareCore G U x) + light61 G U x) (fun x _ => by
      have := (light_bounds61 G U x).1
      omega)
  rw [sum_const,smul_eq_mul,sum_add_distrib,eq] at h
  change 4 * A.card ≤ 16 + ∑ u ∈ A, light61 G U u
  omega


theorem two_low23 (D : Data G U) (hm : U.card ≤ 23) (hz : z ∉ U) (hd : (N G z).card = 10) :
    4 * (active G U z).card + 18 * (N G z ∩ U).card ≤
      24 + rate61 G z * (N G z ∩ U).card + (∑ u ∈ active G U z, price23 G U z u) +
        4 * spill G U z + tariffPlus G U z + 4 * contacts G U z := by
  have rate : rate61 G z = 16 := by unfold rate61; rw [hd]; decide
  rw [rate]
  have sharp := active_two16 G D hz hd
  have pay := sum_le_sum (s := active G U z) fun u _ => price_light23 G U z u
  by_cases small : (N G z ∩ U).card ≤ 4
  · omega
  have rows := Outside.Next.walk_strength G D.diam D.core hz
  have inc : (active G U z).card ≤ singlesAt G U U z := by
    have b := card_le_card (into_pool G (Subset.refl (active G U z)))
    rw [pool_card] at b
    refine b.trans (sum_le_sum ?_)
    intro h hh
    apply card_le_card
    intro u hu
    obtain ⟨um,e⟩ := mem_filter.mp hu
    obtain ⟨au,un⟩ := mem_sdiff.mp um
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨active_sub G au,un⟩,e⟩
  have id : over G U z = spill G U z := rfl
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.active_two16
#print axioms E151Next.NearFlow.two_low23
