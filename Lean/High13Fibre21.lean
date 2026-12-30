import High13One22

namespace E151Next.NearFlow.Fibre21
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z h k : Fin n}


def hit (U : Finset (Fin n)) (z h x : Fin n) : Prop :=
  ∃ y ∈ slot G (active G U z) z h, Bare G x y

noncomputable def pay (U : Finset (Fin n)) (z h k : Fin n) :=
  ((slot G (active G U z) z k).filter (hit G U z h)).card

private lemma clean21 (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 9)
    (hh : h ∈ N G z ∩ U) (kk : k ∈ N G z ∩ U) (hk : h ≠ k)
    (full : (slot G (active G U z) z h).card = 4) :
    ((slot G (active G U z) z k).filter (fun u => ¬ hit G U z h u)).card ≤ 2 := by
  let A := active G U z
  let B := slot G A z h
  let C := (slot G A z k).filter (fun u => ¬ hit G U z h u)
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
      exact (mem_filter.mp yc).2 ⟨x,xb,bare_reverse G b⟩
    rcases mem_union.mp yv with yb|yc
    · exact (mem_filter.mp xc).2 ⟨y,yb,b⟩
    exact b.2 k (slot_adj G (mem_filter.mp xc).1) (slot_adj G (mem_filter.mp yc).1)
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



lemma pair21 (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 9)
    (hh : h ∈ N G z ∩ U) (kk : k ∈ N G z ∩ U) (hk : h ≠ k) :
    (slot G (active G U z) z h).card + (slot G (active G U z) z k).card ≤
      6 + pay G U z h k := by
  let F := slot G (active G U z) z
  have a : (F h).card ≤ 4 := by
    have e := slot_cap G (V := active G U z) D.fail (mem_inter.mp hh).1
    rw [hd] at e
    exact e
  have b : (F k).card ≤ 4 := by
    have e := slot_cap G (V := active G U z) D.fail (mem_inter.mp kk).1
    rw [hd] at e
    exact e
  have sat {i j : Fin n} (ii : i ∈ N G z ∩ U) (jj : j ∈ N G z ∩ U) (ne : i ≠ j)
      (hi : (F i).card = 4) : (F j).card ≤ 2 + pay G U z i j := by
    have old := clean21 G D hz hd ii jj ne hi
    have eq := card_filter_add_card_filter_not (s := F j) (hit G U z i)
    unfold pay
    unfold F at eq ⊢
    omega
  change (F h).card + (F k).card ≤ _
  by_cases four : (F h).card = 4
  · have := sat hh kk hk four
    omega
  by_contra! fail
  have pos : 0 < pay G U z k h := by
    have := sat kk hh hk.symm (by omega)
    omega
  obtain ⟨x,xm⟩ := card_pos.mp pos
  obtain ⟨xh,y,yk,xy⟩ := mem_filter.mp xm
  have back : 0 < pay G U z h k :=
    card_pos.mpr ⟨y,mem_filter.mpr ⟨yk,x,xh,bare_reverse G xy⟩⟩
  omega

lemma pay_bound (ht : (N G z ∩ U).card = 3) (kk : k ∈ N G z ∩ U) :
    (∑ h ∈ (N G z ∩ U).erase k, pay G U z h k) ≤
    ∑ x ∈ slot G (active G U z) z k, price22 G U z x := by
  let J := (N G z ∩ U).erase k
  let F := slot G (active G U z) z
  unfold pay
  simp only [card_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro x hx
  rw [← card_filter]
  let M := J.filter fun h => hit G U z h x
  have lim : M.card ≤ 2 :=
    (card_le_card (show M ⊆ J from filter_subset _ _)).trans (by
      unfold J
      rw [card_erase_of_mem kk,ht])
  have toB (h : Fin n) (hh : h ∈ M) : ∃ y ∈ F h, Bare G x y := (mem_filter.mp hh).2
  let _ : Nonempty (Fin n) := ⟨x⟩
  choose! f fm fe using toB
  have inj : Set.InjOn f (↑M : Set (Fin n)) := by
    intro i ii j jj eq
    by_contra ne
    exact Finset.disjoint_left.mp (slots_apart G (active G U z) z ne) (fm i ii) (eq.symm ▸ fm j jj)
  have sub : M.image f ⊆ (N G x ∩ U).filter (Bare G x) := by
    apply image_subset_iff.mpr
    intro h hh
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr (fe h hh).1,
      active_sub G (mem_sdiff.mp (mem_filter.mp (fm h hh)).1).1⟩,fe h hh⟩
  have cap : M.card ≤ bareCore G U x := by
    have := card_le_card sub
    rw [card_image_of_injOn inj] at this
    exact this
  change M.card ≤ _
  have := price_pos22 G U z x
  omega

theorem triple21 (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 9)
    (ht : (N G z ∩ U).card = 3) :
    4 * (active G U z).card ≤ 36 + ∑ x ∈ active G U z, price22 G U z x := by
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
  have sumEq : (∑ u ∈ A, price22 G U z u) = ∑ k ∈ T, ∑ u ∈ F k, price22 G U z u := by
    rw [poolEq,sum_biUnion apart]
  change 4 * A.card ≤ 36 + ∑ x ∈ A, price22 G U z x
  rw [sumEq]
  have point (k : Fin n) (kk : k ∈ T) : A.card + (F k).card ≤
      12 + ∑ x ∈ F k, price22 G U z x := by
    have p := sum_le_sum (s := T.erase k) fun h hh =>
      pair21 G D hz hd (mem_of_mem_erase hh) kk (mem_erase.mp hh).1
    simp only [sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem kk,ht] at p
    have t := pay_bound G ht kk
    have h := ac
    rw [← add_sum_erase T _ kk] at h
    unfold T at h p
    unfold F A at h ⊢
    omega
  have counts := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,ht] at counts
  omega

end E151Next.NearFlow.Fibre21
#print axioms E151Next.NearFlow.Fibre21.triple21
