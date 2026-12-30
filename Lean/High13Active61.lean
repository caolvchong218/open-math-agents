import High13Greedy61
import High13Swap61Defs

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z h k : Fin n}

private lemma no_core_bare61 {x y : Fin n} (zero : bareCore G U x = 0) (hy : y ∈ U) :
    ¬ Bare G x y := by
  intro b
  have hp : 0 < bareCore G U x :=
    card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr b.1,hy⟩,b⟩⟩
  omega

/-- If one fibre has size four, at most two vertices in any other
fibre can have zero internal bare degree. -/
private lemma fibre_clean61 (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 9)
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
      exact no_core_bare61 G (mem_filter.mp yc).2 (vu xv) (bare_reverse G b)
    exact no_core_bare61 G (mem_filter.mp xc).2 (vu yv) b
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

private lemma fibre_cost61 (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 9)
    (hh : h ∈ N G z ∩ U) (kk : k ∈ N G z ∩ U) (hk : h ≠ k)
    (full : (slot G (active G U z) z h).card = 4) :
    4 * (slot G (active G U z) z k).card ≤
      12 + ∑ u ∈ slot G (active G U z) z k, alpha61 G U u := by
  let S := slot G (active G U z) z k
  let C := S.filter (fun u => bareCore G U u = 0)
  have sm : C.card ≤ 2 := fibre_clean61 G D hz hd hh kk hk full
  have le : S.card ≤ 13 - (N G z).card := slot_cap G D.fail (mem_inter.mp kk).1
  have pay : (∑ _u ∈ S \ C, (2 : ℕ)) ≤ ∑ u ∈ S, alpha61 G U u := by
    calc
      _ ≤ ∑ u ∈ S \ C, alpha61 G U u := by
        apply sum_le_sum
        intro u hu
        have nz : bareCore G U u ≠ 0 := fun eq =>
          (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,eq⟩)
        unfold alpha61
        split_ifs <;> omega
      _ ≤ _ := sum_le_sum_of_subset sdiff_subset
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset (show C ⊆ S from filter_subset _ _)] at pay
  change 4 * S.card ≤ 12 + ∑ u ∈ S, alpha61 G U u
  omega

theorem active_three61_tight (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 9) :
    4 * (active G U z).card ≤ 12 * (N G z ∩ U).card + 4 +
      ∑ u ∈ active G U z, alpha61 G U u := by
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
  have cost : (∑ k ∈ T, 4 * (F k).card) ≤
      12 * T.card + 4 + ∑ k ∈ T, ∑ u ∈ F k, alpha61 G U u := by
    by_cases ex : ∃ h ∈ T, (F h).card = 4
    · obtain ⟨h,hh,full⟩ := ex
      have point (k : Fin n) (hk : k ∈ T.erase h) :
          4 * (F k).card ≤ 12 + ∑ u ∈ F k, alpha61 G U u :=
        fibre_cost61 G D hz hd hh (mem_of_mem_erase hk) (mem_erase.mp hk).1.symm full
      have tp : 0 < T.card := card_pos.mpr ⟨h,hh⟩
      have tot := sum_le_sum (s := T.erase h) point
      rw [sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem hh] at tot
      rw [← add_sum_erase T _ hh,← add_sum_erase T (fun k => ∑ u ∈ F k, alpha61 G U u) hh]
      omega
    push Not at ex
    have point (k : Fin n) (hk : k ∈ T) : 4 * (F k).card ≤ 12 := by
      have ub : (F k).card ≤ 13 - (N G z).card := slot_cap G D.fail (mem_inter.mp hk).1
      have ne := ex k hk
      omega
    have tot := sum_le_sum (s := T) point
    rw [sum_const,smul_eq_mul] at tot
    omega
  change 4 * A.card ≤ 12 * T.card + 4 + ∑ u ∈ A, alpha61 G U u
  rw [poolEq,card_biUnion apart,sum_biUnion apart,mul_sum]
  exact cost

theorem active_three61 (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 9) :
    4 * (active G U z).card ≤ 12 * (N G z ∩ U).card + 12 +
      ∑ u ∈ active G U z, alpha61 G U u  := by
  have h := active_three61_tight G D hz hd
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.active_three61_tight
#print axioms E151Next.NearFlow.active_three61
