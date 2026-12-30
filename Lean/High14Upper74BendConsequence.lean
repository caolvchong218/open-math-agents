import High14Upper74BendLabel
namespace E151Next.Frontier14.Slope.Bend
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Flexible14
open E151Next.NearFlow (bareCore spill cross rough)
open E151Next.NearFlow.Press22 (spokes spokes_ind spokes_link)
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U W : Finset (Fin n)}
    {z h k a b w v x y : Fin n}
open Doubled (doubles)




/-- A sole local incidence of a bare edge must reach the opposite label's link. -/
theorem consequence (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 12)
    (ht : (N G z ∩ U).card = 2) (e : spill G U z = 0) (p : cross G U z = 0)
    (aa : a ∈ active G U z) (lab : (N G z).filter (G.Adj a) = {h})
    (small : bareCore G U a + rough G U z ≤ 1)
    (wit : NearFlow.Witness22 G U) (five : (∑ x ∈ U, bareCore G U x) ≤ 5) :
    ∃ k ∈ N G z ∩ U, k ≠ h ∧ bareCore G U h = 0 ∧
      ((bareCore G U a = 1 ∧ bareCore G U k = 0 ∧ ∃ b ∈ links G U k, Bare G a b) ∨
       (bareCore G U a = 0 ∧ bareCore G U k = 1 ∧ ∃ b ∈ links G U h, Bare G k b)) := by
  obtain ⟨bh,one⟩ := no_label G D hz hd ht e p aa lab small wit five
  have out (v : Fin n) (hv : v ∈ N G z ∩ U) : Bare G z v := by
    by_contra no
    have pos : 0 < cross G U z := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,no⟩⟩
    omega
  have cap (x : Fin n) (hx : x ∈ U \ N G z) : c G z x ≤ 2 := by
    have le : c G x z - 2 ≤ spill G U z := single_le_sum (f := fun u => c G u z - 2)
      (fun _ _ => Nat.zero_le _) hx
    rw [cc G x z] at le
    omega
  obtain ⟨am,i,hh,_,ax⟩ := active_in G aa
  have hEq := singleton_injective (ax.symm.trans lab)
  subst i
  have pos : 0 < ((N G z ∩ U).erase h).card := by rw [card_erase_of_mem hh]; omega
  obtain ⟨k,ke⟩ := card_pos.mp pos
  obtain ⟨kh,kt⟩ := mem_erase.mp ke
  have pair : N G z ∩ U = {h,k} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset hh (singleton_subset_iff.mpr kt)) ?_
    simp [kh.symm,ht]
  have li := D.core.eight h (mem_inter.mp hh).2
  have lj := D.core.eight k (mem_inter.mp kt).2
  have rs : rough G U z = bareCore G U h + bareCore G U k := by simp [rough,pair,kh.symm]
  have ah : G.Adj a h := (mem_filter.mp (show h ∈ (N G z).filter (G.Adj a) by rw [lab];simp)).2
  have nh : ∀ x ∈ U, ¬ Bare G x h := by
    intro x xu br
    have mo : 0 < bareCore G U h := card_pos.mpr
      ⟨x,mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr br.1.symm,xu⟩,bare_reverse G br⟩⟩
    omega
  refine ⟨k,kt,kh,bh,?_⟩
  by_contra no
  have nk : ∀ b ∈ links G U k, ¬ Bare G a b := by
    intro b bm br
    have pos : 0 < bareCore G U a := card_pos.mpr
      ⟨b,mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr br.1,links_core G U k bm⟩,br⟩⟩
    exact no (.inl ⟨by omega,by omega,b,bm,br⟩)
  have na : ∀ b ∈ links G U h, ¬ Bare G k b := by
    intro b bm br
    have pos : 0 < bareCore G U k := card_pos.mpr
      ⟨b,mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr br.1,links_core G U h bm⟩,br⟩⟩
    exact no (.inr ⟨by omega,by omega,b,bm,br⟩)
  let W := U.filter fun x => ¬ Bare G a x ∧ ¬ Bare G k x
  have sb : W ⊆ U := filter_subset _ _
  have zw : z ∉ W := fun m => hz (sb m)
  have pairW : N G z ∩ W = N G z ∩ U := by
    refine Finset.Subset.antisymm (inter_subset_inter (Subset.refl _) sb) ?_
    intro v vm
    obtain ⟨vn,vu⟩ := mem_inter.mp vm
    exact mem_inter.mpr ⟨vn,mem_filter.mpr ⟨vu,active_clean G aa v vm,
      fun br => (out k kt).2 v ((memN G).mp vn) br.1⟩⟩
  have low : ∀ x ∈ W, ∀ v ∈ N G z ∩ W, ¬ Bare G x v := by
    intro x xw v vt br
    rw [pairW,pair,mem_insert,mem_singleton] at vt
    rcases vt with rfl|rfl
    · exact nh x (sb xw) br
    exact (mem_filter.mp xw).2.2 (bare_reverse G br)
  have clean : ∀ x ∈ W, ¬ Bare G a x := fun x xw => (mem_filter.mp xw).2.1
  have sa : a ∈ slot G W z h := by
    have aw : a ∈ W := mem_filter.mpr ⟨(mem_sdiff.mp am).1,fun br => br.1.ne rfl,
      fun br => active_clean G aa k kt (bare_reverse G br)⟩
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨aw,(mem_sdiff.mp am).2⟩,lab⟩
  have outW : ∀ v ∈ N G z ∩ W, Bare G z v := by rw [pairW];exact out
  have capW : ∀ x ∈ W \ N G z, c G z x ≤ 2 := by
    intro x xm
    exact cap x (mem_sdiff.mpr ⟨sb (mem_sdiff.mp xm).1,(mem_sdiff.mp xm).2⟩)
  have keep : links G U h ⊆ N G h ∩ W := by
    intro x hx
    have hm := links_sub G U h hx
    exact mem_inter.mpr ⟨hm,mem_filter.mpr ⟨links_core G U h hx,
      fun br => br.2 h ah ((memN G).mp hm).symm,na x hx⟩⟩
  have keepK : links G U k ⊆ N G k ∩ W := by
    intro x hx
    refine mem_inter.mpr ⟨links_sub G U k hx,mem_filter.mpr ⟨links_core G U k hx,nk x hx,?_⟩⟩
    intro br
    obtain ⟨v,hv,bv⟩ := (mem_filter.mp hx).2
    exact br.2 v (mem_filter.mp hv).2 bv
  have first := card_le_card keep
  have second := card_le_card keepK
  have hcap := Single.rough_cap G five a
  have floor := Single.spoke_floor G (mem_sdiff.mp am).1 ah
  have many' := many G D hd wit sb zw outW capW (pairW.trans pair) kh low sa clean
    (by omega) keep keepK
  omega

end E151Next.Frontier14.Slope.Bend
#print axioms E151Next.Frontier14.Slope.Bend.consequence
