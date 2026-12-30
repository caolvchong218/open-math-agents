import High14LowerRamsey
import High14LowerThree
import High14Upper75Cost

namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.Outside.Counting E151Next.Outside.Joint
open E151Next.Outside.Labels E151Next.Outside.Global
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z : Fin n}

/-- At order 75 a support of size 20 has a common support neighbour for
every pair. This assumption alone is used in the local estimates below. -/
def Joined (U : Finset (Fin n)) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∃ w ∈ U, G.Adj x w ∧ G.Adj y w

lemma joined_clear (J : Joined G U) (x : Fin n) (xu : x ∈ U) (y : Fin n) (yu : y ∈ U) :
    ¬ Bare G x y := by
  intro b
  obtain ⟨w,_,xw,yw⟩ := J x xu y yu b.1.ne
  exact b.2 w xw yw

lemma joined_zero (J : Joined G U) {x : Fin n} (xu : x ∈ U) : NearFlow.bareCore G U x = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro y hy
  exact joined_clear G J x xu y (mem_inter.mp (mem_filter.mp hy).1).2 (mem_filter.mp hy).2

lemma joined_reserve (J : Joined G U) (z : Fin n) : reserve G U z = 0 :=
  sum_eq_zero (fun _ hx => joined_zero G J (mem_inter.mp hx).2)

/-- When a bare label and another label certify the only two paths to
a common neighbour b, it is safe to add b. The two labels are nonadjacent
and neither edge from b is a maximal clique. -/
lemma pair_free (J : Joined G U) (hz : z ∉ U) {h k b : Fin n}
    (ht : h ∈ N G z ∩ U) (kt : k ∈ N G z ∩ U) (hk : h ≠ k)
    (bare : Bare G z h) (bu : b ∈ U) (hb : G.Adj h b) (kb : G.Adj k b)
    (cap : c G z b ≤ 2) : b ∈ freeSet G z ∧ c G z b = 2 := by
  have bn : b ∉ N G z := fun m => bare.2 b ((memN G).mp m) hb
  have nk := bare.2 k ((memN G).mp (mem_inter.mp kt).1)
  have eq : (N G z).filter (G.Adj b) = {h,k} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨(mem_inter.mp ht).1,hb.symm⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_inter.mp kt).1,kb.symm⟩))) ?_
    simpa [hk,c] using cap
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun w => hz (w ▸ bu),
    fun a => bn ((memN G).mpr a)⟩,?_⟩,by simp [c,eq,hk]⟩
  rintro ⟨q,hq,inc⟩
  obtain ⟨v,vq,nv⟩ := escapes_neighbor G z q hq
  have vb := (mem_insert.mp (inc vq)).resolve_right (fun a => nv ((memN G).mp a))
  subst v
  have pair {y : Fin n} (yq : y ∈ q) (yb : y ≠ b) : y = h ∨ y = k := by
    have a := mem_filter.mpr ⟨(mem_insert.mp (inc yq)).resolve_left yb,hq.1.1 vq yq yb.symm⟩
    simpa only [eq,mem_insert,mem_singleton] using a
  obtain ⟨y,ye⟩ := card_pos.mp (show 0 < (q.erase b).card by
    rw [card_erase_of_mem vq]; have := hq.2; omega)
  obtain ⟨yb,yq⟩ := mem_erase.mp ye
  have yu : y ∈ U := (pair yq yb).elim (fun e => e.symm ▸ (mem_inter.mp ht).2)
    (fun e => e.symm ▸ (mem_inter.mp kt).2)
  obtain ⟨a,aq,ab,ay⟩ := extra_vertex G hq vq yq yb.symm (joined_clear G J b bu y yu)
  have edge := hq.1.1 aq yq ay
  rcases pair aq ab with rfl|rfl <;> rcases pair yq yb with rfl|rfl
  · exact ay rfl
  · exact nk edge
  · exact nk edge.symm
  · exact ay rfl

/-- The other labels can be assigned to common neighbours b of a fixed
bare label h. Each such b has at least three paths, so at most twice
its excess can be assigned to it. -/
lemma full_excess (D : Frontier14.Data G U) (J : Joined G U)
    (hz : z ∉ U) (hd : (N G z).card = 13)
    (nonempty : NearFlow.cross G U z < (N G z ∩ U).card) :
    (N G z ∩ U).card ≤ 1 + 2*NearFlow.spill G U z := by
  have lc : (bareLabels G U z).card + NearFlow.cross G U z = (N G z ∩ U).card :=
    labels_card G U z
  obtain ⟨h,hm⟩ := card_pos.mp (show 0 < (bareLabels G U z).card by omega)
  obtain ⟨ht,bare⟩ := mem_filter.mp hm
  let Y := (U \ N G z).filter fun b => G.Adj b h ∧ 3 ≤ c G z b
  let F := fun b => ((N G z).filter (G.Adj b)).erase h
  have cover : (N G z ∩ U).erase h ⊆ Y.biUnion F := by
    intro k hk
    obtain ⟨kh,kt⟩ := mem_erase.mp hk
    obtain ⟨b,bu,hb,kb⟩ := J h (mem_inter.mp ht).2 k (mem_inter.mp kt).2 kh.symm
    have bn : b ∉ N G z := fun m => bare.2 b ((memN G).mp m) hb
    have big : 3 ≤ c G z b := by
      by_contra! small
      have bf := (pair_free G J hz ht kt kh.symm bare bu hb kb (by omega)).1
      exact (mem_filter.mp bf).2 (large_set G (d := 13) D.fail _
        (by rw [card_insert_of_notMem bn,hd]))
    exact mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨mem_sdiff.mpr ⟨bu,bn⟩,hb.symm,big⟩,
      mem_erase.mpr ⟨kh,mem_filter.mpr ⟨(mem_inter.mp kt).1,kb.symm⟩⟩⟩
  have count : ((N G z ∩ U).erase h).card ≤ 2 * NearFlow.spill G U z := by
    refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
    unfold NearFlow.spill
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset (show Y ⊆ U \ N G z from filter_subset _ _))
    apply sum_le_sum
    intro b bm
    obtain ⟨bh,lo⟩ := (mem_filter.mp bm).2
    unfold F
    rw [card_erase_of_mem (mem_filter.mpr ⟨(mem_inter.mp ht).1,bh⟩),cc G b z]
    unfold c at lo ⊢
    omega
  rw [card_erase_of_mem ht] at count
  omega

end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.full_excess
