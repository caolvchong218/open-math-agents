import High14Upper74BendConsequence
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




lemma peel (bu : b ∈ U) (au : a ∈ U) (ba : Bare G b a) :
    (∑ x ∈ U.erase b, bareCore G (U.erase b) x) + 2 ≤ ∑ x ∈ U, bareCore G U x := by
  have pos : 1 ≤ bareCore G U b := card_pos.mpr
    ⟨a,mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr ba.1,au⟩,ba⟩⟩
  have inc (x : Fin n) : ((N G x ∩ U.erase b).filter (Bare G x)) ⊆
      ((N G x ∩ U).filter (Bare G x)) := by
    intro y hy
    obtain ⟨m,r⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp m).1,
      mem_of_mem_erase (mem_inter.mp m).2⟩,r⟩
  have extra : bareCore G (U.erase b) a < bareCore G U a := by
    refine card_lt_card ⟨inc a,?_⟩
    intro sub
    have bm := sub (mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr ba.1.symm,bu⟩,bare_reverse G ba⟩)
    exact notMem_erase _ _ (mem_inter.mp (mem_filter.mp bm).1).2
  have rest : (∑ x ∈ U.erase b, bareCore G (U.erase b) x) <
      ∑ x ∈ U.erase b, bareCore G U x :=
    sum_lt_sum (fun x _ => card_le_card (inc x)) ⟨a,mem_erase.mpr ⟨ba.1.ne.symm,au⟩,extra⟩
  have eq := sum_erase_add _ (bareCore G U) bu
  omega

lemma clear_small (sm : (∑ x ∈ U, bareCore G U x) ≤ 1) : Clear G U := by
  intro x hx y hy br
  have := peel G hx hy br
  omega

private lemma drop (U : Finset (Fin n)) (h x : Fin n) :
    (N G h ∩ U).card ≤ (N G h ∩ U.erase x).card + 1 := by
  have inc : N G h ∩ U ⊆ insert x (N G h ∩ U.erase x) := by
    intro v vm
    by_cases eq : v = x
    · exact mem_insert.mpr (.inl eq)
    exact mem_insert_of_mem (mem_inter.mpr
      ⟨(mem_inter.mp vm).1,mem_erase.mpr ⟨eq,(mem_inter.mp vm).2⟩⟩)
  exact (card_le_card inc).trans (card_insert_le _ _)

private lemma keep (U : Finset (Fin n)) (h x : Fin n) (miss : ¬ G.Adj h x) :
    (N G h ∩ U).card ≤ (N G h ∩ U.erase x).card := by
  apply card_le_card
  intro v vm
  exact mem_inter.mpr ⟨(mem_inter.mp vm).1,mem_erase.mpr
    ⟨fun eq => miss (eq ▸ (memN G).mp (mem_inter.mp vm).1),(mem_inter.mp vm).2⟩⟩

lemma shrink (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 12)
    (ht : (N G z ∩ U).card = 2) (e : spill G U z = 0) (p : cross G U z = 0)
    (aa : a ∈ active G U z) (lab : (N G z).filter (G.Adj a) = {h})
    (kt : k ∈ N G z ∩ U) (kh : k ≠ h)
    (sub : W ⊆ U) (hw : h ∈ W) (kw : k ∈ W) (aw : a ∈ W)
    (clear : Clear G W) :
    (N G h ∩ W).card + (N G k ∩ W).card ≤ 14 := by
  by_contra! big
  obtain ⟨am,i,hh,_,ax⟩ := active_in G aa
  have hEq := singleton_injective (ax.symm.trans lab)
  subst i
  have ii := mem_inter.mpr ⟨(mem_inter.mp hh).1,hw⟩
  have jj := mem_inter.mpr ⟨(mem_inter.mp kt).1,kw⟩
  have pair : N G z ∩ W = {h,k} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset ii (singleton_subset_iff.mpr jj)) ?_
    have := card_le_card (inter_subset_inter (Subset.refl (N G z)) sub)
    simp [kh.symm]
    omega
  apply Patch.forbidden G clear (fun m => hz (sub m)) ii jj kh pair big D.fail hd
    (mem_filter.mpr ⟨mem_sdiff.mpr ⟨aw,(mem_sdiff.mp am).2⟩,lab⟩)
  · intro x xm
    by_contra no
    have : 0 < cross G U z := card_pos.mpr ⟨x,mem_filter.mpr
      ⟨mem_inter.mpr ⟨(mem_inter.mp xm).1,sub (mem_inter.mp xm).2⟩,no⟩⟩
    omega
  intro x xm
  have le : c G x z - 2 ≤ spill G U z := single_le_sum (f := fun b => c G b z - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr
      ⟨sub (mem_sdiff.mp xm).1,(mem_sdiff.mp xm).2⟩)
  rw [cc G x z] at le
  omega

lemma crossing (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 12)
    (ht : (N G z ∩ U).card = 2) (e : spill G U z = 0) (p : cross G U z = 0)
    (aa : a ∈ active G U z) (lab : (N G z).filter (G.Adj a) = {h})
    (kt : k ∈ N G z ∩ U) (kh : k ≠ h)
    (sub : W ⊆ U) (hw : h ∈ W) (kw : k ∈ W) (aw : a ∈ W)
    (clean : ∀ x ∈ W, ¬ Bare G h x ∧ ¬ Bare G k x ∧ ¬ Bare G a x)
    (wide : 15 ≤ (N G h ∩ W).card + (N G k ∩ W).card)
    (three : (∑ x ∈ W, bareCore G W x) ≤ 3) :
    (N G h ∩ W).card + (N G k ∩ W).card = 15 ∧
    ∃ x ∈ W, ∃ y ∈ W, Bare G x y ∧ G.Adj h x ∧ G.Adj k y := by
  have bad : ¬ Clear G W := by
    intro good
    have := shrink G D hz hd ht e p aa lab kt kh sub hw kw aw good
    omega
  unfold Clear at bad
  push Not at bad
  obtain ⟨x,xw,y,yw,br⟩ := bad
  have rem {v w : Fin n} (vw : v ∈ W) (ww : w ∈ W) (r : Bare G v w) :
      (N G h ∩ W.erase v).card + (N G k ∩ W.erase v).card ≤ 14 := by
    have pr := peel G vw ww r
    obtain ⟨ch,ck,ca⟩ := clean w ww
    exact shrink G D hz hd ht e p aa lab kt kh ((erase_subset v W).trans sub)
      (mem_erase.mpr ⟨fun eq => ch (eq.symm ▸ r),hw⟩)
      (mem_erase.mpr ⟨fun eq => ck (eq.symm ▸ r),kw⟩)
      (mem_erase.mpr ⟨fun eq => ca (eq.symm ▸ r),aw⟩) (clear_small G (by omega))
  have rx := rem xw yw br
  have ry := rem yw xw (bare_reverse G br)
  have dxh := drop G W h x
  have dxk := drop G W k x
  have dyh := drop G W h y
  have dyk := drop G W k y
  by_cases hx : G.Adj h x
  · have l := keep G W h y (fun hy => br.2 h hx.symm hy.symm)
    have ky : G.Adj k y := by
      by_contra ky
      have := keep G W k y ky
      omega
    exact ⟨by omega,x,xw,y,yw,br,hx,ky⟩
  have l := keep G W h x hx
  have kx : G.Adj k x := by
    by_contra kx
    have := keep G W k x kx
    omega
  have r := keep G W k y (fun ky => br.2 k kx.symm ky.symm)
  have hy : G.Adj h y := by
    by_contra hy
    have := keep G W h y hy
    omega
  exact ⟨by omega,y,yw,x,xw,bare_reverse G br,hy,kx⟩

end E151Next.Frontier14.Slope.Bend
#print axioms E151Next.Frontier14.Slope.Bend.crossing
