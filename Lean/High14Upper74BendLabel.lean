import High14Upper74BendOther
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




/-- If the unique dirty incidence is at the source's own label,
its spokes absorb at least three incidences of internal bare edges. -/
theorem label (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 12)
    (ht : (N G z ∩ U).card = 2) (e : spill G U z = 0) (p : cross G U z = 0)
    (aa : a ∈ active G U z) (lab : (N G z).filter (G.Adj a) = {h})
    (small : bareCore G U a + rough G U z ≤ 1)
    (wit : NearFlow.Witness22 G U) (red : bareCore G U h = 1) :
    3 ≤ ∑ x ∈ spokes G U a h, bareCore G U x := by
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
  have ba : bareCore G U a = 0 := by omega
  have bk : bareCore G U k = 0 := by omega
  obtain ⟨b,bm⟩ := card_pos.mp (show 0 < bareCore G U h by omega)
  obtain ⟨bi,hb⟩ := mem_filter.mp bm
  have bu := (mem_inter.mp bi).2
  have bn : b ∉ N G z := fun m => (out h hh).2 b ((memN G).mp m) hb.1
  have ab : a ≠ b := by
    intro he
    exact active_clean G aa h hh (he.symm ▸ bare_reverse G hb)
  let W := U.erase b
  have sb : W ⊆ U := erase_subset _ _
  have zw : z ∉ W := fun hz' => hz (sb hz')
  have wn : b ∉ W := notMem_erase _ _
  have pairW : N G z ∩ W = N G z ∩ U := by
    refine Finset.Subset.antisymm (inter_subset_inter (Subset.refl _) sb) ?_
    intro x xm
    obtain ⟨xn,xu⟩ := mem_inter.mp xm
    exact mem_inter.mpr ⟨xn,mem_erase.mpr ⟨fun e => bn (e ▸ xn),xu⟩⟩
  have lowK {x : Fin n} (xu : x ∈ U) : ¬ Bare G x k := by
    intro b'
    have mo : 0 < bareCore G U k := card_pos.mpr
      ⟨x,mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr b'.1.symm,xu⟩,bare_reverse G b'⟩⟩
    omega
  have low : ∀ x ∈ W, ∀ v ∈ N G z ∩ W, ¬ Bare G x v := by
    intro x xw v vt br
    rw [pairW,pair,mem_insert,mem_singleton] at vt
    rcases vt with rfl|rfl
    · have xb : x = b := card_le_one.mp red.le _
        (mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr br.1.symm,sb xw⟩,bare_reverse G br⟩) _ bm
      exact wn (xb ▸ xw)
    exact lowK (sb xw) br
  have clean : ∀ x ∈ W, ¬ Bare G a x := by
    intro x xw br
    have mo : 0 < bareCore G U a := card_pos.mpr ⟨x,mem_filter.mpr
      ⟨mem_inter.mpr ⟨(memN G).mpr br.1,sb xw⟩,br⟩⟩
    omega
  have keep : links G U h ⊆ N G h ∩ W := by
    intro x hx
    refine mem_inter.mpr ⟨links_sub G U h hx,mem_erase.mpr ⟨?_,links_core G U h hx⟩⟩
    intro xb
    subst x
    obtain ⟨v,hv,bv⟩ := (mem_filter.mp hx).2
    exact hb.2 v (mem_filter.mp hv).2 bv
  have sa : a ∈ slot G W z h :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨ab,(mem_sdiff.mp am).1⟩,(mem_sdiff.mp am).2⟩,lab⟩
  have outW : ∀ v ∈ N G z ∩ W, Bare G z v := by rw [pairW];exact out
  have capW : ∀ x ∈ W \ N G z, c G z x ≤ 2 := by
    intro x xm
    exact cap x (mem_sdiff.mpr ⟨sb (mem_sdiff.mp xm).1,(mem_sdiff.mp xm).2⟩)
  have af := slot_free_local G zw (Subset.refl W) low (show h ∈ N G z ∩ W by rwa [pairW]) sa
  have hkeep := card_le_card keep
  by_cases kb : G.Adj b k
  · have eq : (N G z).filter (G.Adj b) = {h,k} := by
      symm
      refine eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨(mem_inter.mp hh).1,hb.1.symm⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_inter.mp kt).1,kb⟩))) ?_
      rw [card_pair kh.symm]
      exact cap b (mem_sdiff.mpr ⟨bu,bn⟩)
    have cover (y : Fin n) (yw : y ∈ W) (yf : y ∈ freeSet G z) : y = a ∨ y = b :=
      Or.inl (no_other G D hd sa af (bare_reverse G hb) ab bn eq (lowK bu)
        (out h hh) clean wn yw yf)
    have T : Rules G W z h k a b :=
      ⟨⟨D.fail,zw,low,hd,pairW.trans pair,kh.symm,outW,sa,cover,capW⟩,
        clean,wn,ab,bare_reverse G hb,kb,eq,lowK bu⟩
    have keepK : links G U k ⊆ insert b (N G k ∩ W) := by
      intro x hx
      by_cases xb : x = b
      · exact mem_insert.mpr (.inl xb)
      exact mem_insert_of_mem (mem_inter.mpr ⟨links_sub G U k hx,
        mem_erase.mpr ⟨xb,links_core G U k hx⟩⟩)
    have count := (card_le_card keepK).trans (card_insert_le _ _)
    have := obstruct G T sb (by omega)
    omega
  have keepK : links G U k ⊆ N G k ∩ W := by
    intro x hx
    have xk := links_sub G U k hx
    exact mem_inter.mpr ⟨xk,mem_erase.mpr
      ⟨fun e => kb (e ▸ ((memN G).mp xk).symm),links_core G U k hx⟩⟩
  have := card_le_card keepK
  exact many G D hd wit sb zw outW capW (pairW.trans pair) kh low sa clean (by omega) keep keepK

theorem no_label (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 12)
    (ht : (N G z ∩ U).card = 2) (e : spill G U z = 0) (p : cross G U z = 0)
    (aa : a ∈ active G U z) (lab : (N G z).filter (G.Adj a) = {h})
    (small : bareCore G U a + rough G U z ≤ 1)
    (wit : NearFlow.Witness22 G U) (five : (∑ x ∈ U, bareCore G U x) ≤ 5) :
    bareCore G U h = 0 ∧ bareCore G U a + rough G U z = 1 := by
  obtain ⟨am,i,hh,_,ax⟩ := active_in G aa
  have eq := singleton_injective (ax.symm.trans lab)
  subst i
  have ah : G.Adj a h := (mem_filter.mp (show h ∈ (N G z).filter (G.Adj a) by rw [lab];simp)).2
  have hcap := Single.rough_cap G five a
  have floor := Single.spoke_floor G (mem_sdiff.mp am).1 ah
  have paid := (Single.cut G D hz hd ht e p aa lab small wit).2.2
  have hm : bareCore G U h ≤ rough G U z := single_le_sum (f := bareCore G U)
    (fun _ _ => Nat.zero_le _) hh
  constructor
  · by_contra! pos
    have := label G D hz hd ht e p aa lab small wit (by omega)
    omega
  by_contra! notOne
  have := paid (by omega)
  omega

end E151Next.Frontier14.Slope.Bend
#print axioms E151Next.Frontier14.Slope.Bend.no_label
