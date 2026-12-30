import High13Swap23Defs
import High13LightTwo61

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z h k : Fin n}

lemma price_light23 (U : Finset (Fin n)) (z x : Fin n) : light61 G U x ≤ price23 G U z x := by
  unfold price23
  split
  · exact le_rfl
  exact (light_bounds61 G U x).2

private lemma no_core_bare23 {x y : Fin n} (zero : bareCore G U x = 0) (hy : y ∈ U) :
    ¬ Bare G x y := by
  intro b
  have hp : 0 < bareCore G U x :=
    card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr b.1,hy⟩,b⟩⟩
  omega

/-- If one fibre has size four, at most two vertices in any other
fibre can have zero internal bare degree. -/
private lemma fibre_clean23 (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 9)
    (hh : h ∈ N G z ∩ U) (kk : k ∈ N G z ∩ U) (hk : h ≠ k)
    (full : (slot G (active G U z) z h).card = 4) :
    ((slot G (active G U z) z k).filter (fun u => bareCore G U u = 0)).card ≤ 2 := by
  let A := active G U z
  let B := slot G A z h
  let C := (slot G A z k).filter (fun u => bareCore G U u = 0)
  let V := B ∪ C
  have va : V ⊆ A := by
    intro x hx
    rcases mem_union.mp hx with hb|hc
    · exact (mem_sdiff.mp (mem_filter.mp hb).1).1
    exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hc).1).1).1
  have vu : V ⊆ U := va.trans (active_sub G)
  have no : ∀ x ∈ V, ∀ y ∈ V, ¬ Bare G x y := by
    intro x xv y yv b
    rcases mem_union.mp xv with xb|xc
    · rcases mem_union.mp yv with yb|yc
      · exact b.2 h (slot_adj G xb) (slot_adj G yb)
      exact no_core_bare23 G (mem_filter.mp yc).2 (vu xv) (bare_reverse G b)
    exact no_core_bare23 G (mem_filter.mp xc).2 (vu yv) b
  have data : Three G U V z := ⟨D.fail,hz,vu,no,fun _ m => active_clean G (va m),hd⟩
  have fs : B ⊆ slot G V z h := by
    intro x xb
    obtain ⟨xm,e⟩ := mem_filter.mp xb
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ xb,(mem_sdiff.mp xm).2⟩,e⟩
  have ge := card_le_card fs
  have le := slot_cap G (V := V) D.fail (mem_inter.mp hh).1
  change B.card = 4 at full
  have eq : (slot G V z h).card = 4 := by omega
  have cs : C ⊆ slot G V z k := by
    intro x xc
    obtain ⟨xm,e⟩ := mem_filter.mp (mem_filter.mp xc).1
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_right _ xc,(mem_sdiff.mp xm).2⟩,e⟩
  exact (card_le_card cs).trans (four_three G data hh kk hk eq)


private lemma pays23 (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 9)
    (hh : h ∈ N G z ∩ U) (kk : k ∈ N G z ∩ U) (hk : h ≠ k)
    (full : (slot G (active G U z) z h).card = 4) :
    (slot G (active G U z) z k).card ≤
      2 + ∑ x ∈ slot G (active G U z) z k, price23 G U z x := by
  let S := slot G (active G U z) z k
  let C := S.filter (fun u => bareCore G U u = 0)
  have sm : C.card ≤ 2 := fibre_clean23 G D hz hd hh kk hk full
  have pay : (∑ _u ∈ S \ C, (1 : ℕ)) ≤ ∑ u ∈ S, price23 G U z u := by
    calc
      _ ≤ ∑ u ∈ S \ C, price23 G U z u := by
        apply sum_le_sum
        intro u hu
        have nz : bareCore G U u ≠ 0 := fun eq =>
          (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,eq⟩)
        have := (light_bounds61 G U u).1
        have := price_light23 G U z u
        omega
      _ ≤ _ := sum_le_sum_of_subset sdiff_subset
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset (show C ⊆ S from filter_subset _ _)] at pay
  change S.card ≤ 2 + ∑ u ∈ S, price23 G U z u
  omega

private lemma triples23 (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 9)
    (ht : (N G z ∩ U).card = 3) :
    4 * (active G U z).card ≤ 42 + ∑ x ∈ active G U z, price23 G U z x := by
  let T := N G z ∩ U
  let A := active G U z
  let F := slot G A z
  have poolEq : A = T.biUnion F := by
    apply Subset.antisymm (into_pool G (Subset.refl A))
    intro u hu
    obtain ⟨k,_,uk⟩ := mem_biUnion.mp hu
    exact (mem_sdiff.mp (mem_filter.mp uk).1).1
  have apart : (T : Set (Fin n)).PairwiseDisjoint F := by
    intro h _ k _ hk
    exact slots_apart G A z hk
  change T.card = 3 at ht
  have ac : A.card = ∑ k ∈ T, (F k).card := by rw [poolEq,card_biUnion apart]
  have sumEq : (∑ u ∈ A, price23 G U z u) = ∑ k ∈ T, ∑ u ∈ F k, price23 G U z u := by
    rw [poolEq,sum_biUnion apart]
  change 4 * A.card ≤ 42 + ∑ x ∈ A, price23 G U z x
  rw [sumEq]
  by_cases small : A.card ≤ 10
  · omega
  have two : ∀ h ∈ T, ∃ k ∈ T, k ≠ h ∧ (F k).card = 4 := by
    intro h hh
    by_contra! miss
    have point (k : Fin n) (hk : k ∈ T.erase h) : (F k).card ≤ 3 := by
      have hi : (F k).card ≤ 13 - (N G z).card :=
        slot_cap G D.fail (mem_inter.mp (mem_of_mem_erase hk)).1
      have := miss k (mem_of_mem_erase hk) (mem_erase.mp hk).1
      omega
    have cap : (F h).card ≤ 13 - (N G z).card := slot_cap G D.fail (mem_inter.mp hh).1
    have bound := sum_le_sum point
    rw [sum_const,smul_eq_mul,card_erase_of_mem hh,ht] at bound
    rw [← add_sum_erase T _ hh] at ac
    omega
  have each (h : Fin n) (hh : h ∈ T) : (F h).card ≤ 2 + ∑ u ∈ F h, price23 G U z u := by
    obtain ⟨k,kk,ne,big⟩ := two h hh
    exact pays23 G D hz hd kk hh ne big
  have cnt := sum_le_sum each
  rw [sum_add_distrib,sum_const,smul_eq_mul,ht,← ac] at cnt
  have cap := active_cap G D z
  change A.card ≤ (13 - (N G z).card) * T.card at cap
  rw [hd,ht] at cap
  omega

theorem three_low23 (D : Data G U) (hn : n = 61)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (hz : z ∉ U) (hd : (N G z).card ≤ 9) :
    4 * (active G U z).card + 18 * (N G z ∩ U).card ≤
      24 + rate61 G z * (N G z ∩ U).card + (∑ u ∈ active G U z, price23 G U z u) +
        4 * spill G U z + tariffPlus G U z + 4 * contacts G U z := by
  have up := upper23_61 G D lower hn
  have size := active_size_cut G U z
  have cap := active_cap G D z
  by_cases high : 4 ≤ (N G z ∩ U).card
  · have rate := Nat.mul_le_mul_right (N G z ∩ U).card
      (show 24 ≤ rate61 G z by unfold rate61; split <;> omega)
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
  by_cases nine : (N G z).card = 9
  · have rr : rate61 G z = 24 := by unfold rate61; rw [nine]; decide
    rw [rr]
    rw [nine] at cap
    by_cases three : (N G z ∩ U).card = 3
    · have := triples23 G D hz nine three
      omega
    omega
  have coeff : 4 * (13 - (N G z).card) + 18 ≤ rate61 G z + 6 := by
    unfold rate61
    split <;> omega
  have lim := Nat.mul_le_mul_right (N G z ∩ U).card coeff
  rw [Nat.add_mul,Nat.mul_assoc,Nat.add_mul] at lim
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.three_low23
