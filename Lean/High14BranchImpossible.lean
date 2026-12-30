import High14BranchLabels
namespace E151Next.Frontier14.Slope.Doubled
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow (bare_gap bareCore cross spill gap gap_card)
open E151Next.NearFlow.Press22 (spokes spokes_link spokes_ind)
open E151Next.Outside E151Next.Outside.Labels E151Next.Outside.Counting
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}
    {z a b h k w v x y t : Fin n}

namespace Final
variable {G} (T : Final G U)
include T

lemma pick : ∃ h ∈ red G U, ∃ a, a ∈ senders G U h := by
  obtain ⟨z,zo⟩ := card_pos.mp (show 0 < (outside G U).card by rw [T.t40]; decide)
  obtain ⟨hd,sz,p,e⟩ := T.basic zo
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp sz
  have az : a ∈ received G U z := by simp [eq]
  have bz : b ∈ received G U z := by simp [eq]
  have aa := received_sub G U z az
  have bb := received_sub G U z bz
  obtain ⟨_,h,hn,hl,ax⟩ := active_in G aa
  obtain ⟨_,k,kn,kl,bx⟩ := active_in G bb
  have rel := force G T.D (mem_compl.mp (mem_filter.mp zo).1) hd
    (mem_filter.mp zo).2 p e aa bb ab ax bx T.cap
  have hc := T.cap h (mem_inter.mp hn).2
  have kc := T.cap k (mem_inter.mp kn).2
  by_cases hh : bareCore G U h = 1
  · exact ⟨h,mem_filter.mpr ⟨(mem_inter.mp hn).2,hh⟩,a,mem_filter.mpr ⟨T.source_red zo az,hl⟩⟩
  exact ⟨k,mem_filter.mpr ⟨(mem_inter.mp kn).2,by omega⟩,b,mem_filter.mpr ⟨T.source_red zo bz,kl⟩⟩

lemma all_spokes (hr : h ∈ red G U) (asend : a ∈ senders G U h) :
    ((spokes G U a h).filter fun x => 1 ≤ bareCore G U x) = (senders G U h).erase a ∧
      3 ≤ ((senders G U h).erase a).card := by
  obtain ⟨ar,hl⟩ := mem_filter.mp asend
  obtain ⟨z,zo,az,ax⟩ := T.use_label ar hl
  obtain ⟨hd,sz,p,e⟩ := T.basic zo
  obtain ⟨b,bz⟩ := card_pos.mp (show 0 < ((received G U z).erase a).card by
    rw [card_erase_of_mem az,sz]; decide)
  obtain ⟨ba,bz⟩ := mem_erase.mp bz
  have aa := received_sub G U z az
  have bb := received_sub G U z bz
  obtain ⟨_,k,kn,_,bx⟩ := active_in G bb
  have hn := mem_filter.mp (show h ∈ (N G z).filter (G.Adj a) by rw [ax]; simp)
  have diff : h ≠ k := by
    rintro rfl
    exact ba (T.unique zo aa bb ax bx).symm
  have kb : bareCore G U k = 0 := by
    have kc := T.cap k (mem_inter.mp kn).2
    by_contra no
    have kr : k ∈ red G U := mem_filter.mpr ⟨(mem_inter.mp kn).2,by omega⟩
    exact diff (card_le_one.mp (T.one_red zo).le h (mem_inter.mpr ⟨hn.1,hr⟩) k
      (mem_inter.mpr ⟨(mem_inter.mp kn).1,kr⟩))
  have rel := force G T.D (mem_compl.mp (mem_filter.mp zo).1) hd
    (mem_filter.mp zo).2 p e aa bb ba.symm ax bx T.cap
  have lo := rel.2 (by rw [(mem_filter.mp hr).2,kb])
  have sub : ((spokes G U a h).filter fun x => 1 ≤ bareCore G U x) ⊆
      (senders G U h).erase a := by
    intro x hx
    obtain ⟨xs,xb⟩ := mem_filter.mp hx
    obtain ⟨xu,hx,ax,_⟩ := mem_filter.mp xs
    have xr : x ∈ red G U := mem_filter.mpr ⟨xu,le_antisymm (T.cap x xu) xb⟩
    have xl : h ∈ links G U x :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hr).1,hx.symm⟩,
        a,mem_filter.mpr ⟨(mem_filter.mp ar).1,ax.symm⟩,hn.2.symm⟩
    exact mem_erase.mpr ⟨ax.ne.symm,mem_filter.mpr ⟨xr,xl⟩⟩
  have up := T.senders_four hr
  exact ⟨eq_of_subset_of_card_le sub (by rw [card_erase_of_mem asend]; omega),
    lo.trans (card_le_card sub)⟩

theorem contradiction : False := by
  obtain ⟨h,hr,a,ha⟩ := T.pick
  obtain ⟨eq,sz⟩ := T.all_spokes hr ha
  let S := (senders G U h).erase a
  obtain ⟨x,xs⟩ := card_pos.mp (show 0 < S.card from lt_of_lt_of_le (by decide : 0 < 3) sz)
  obtain ⟨y,ys⟩ := card_pos.mp (show 0 < (S.erase x).card by
    rw [card_erase_of_mem xs]
    change 3 ≤ S.card at sz
    omega)
  obtain ⟨yx,ys⟩ := mem_erase.mp ys
  have xs' := (mem_filter.mp (show x ∈ (spokes G U a h).filter (fun x => 1 ≤ bareCore G U x) by rw [eq]; exact xs)).1
  have ys' := (mem_filter.mp (show y ∈ (spokes G U a h).filter (fun x => 1 ≤ bareCore G U x) by rw [eq]; exact ys)).1
  have ysx : y ∈ (spokes G U x h).filter (fun u => 1 ≤ bareCore G U u) := by
    rw [(T.all_spokes hr (mem_erase.mp xs).2).1]
    exact mem_erase.mpr ⟨yx,(mem_erase.mp ys).2⟩
  have xy := (mem_filter.mp (mem_filter.mp ysx).1).2.2.1
  exact spokes_ind G U a h xs' ys' yx.symm xy

end Final

theorem impossible (D : Data G U)
    (cap : ∀ u ∈ U, bareCore G U u ≤ 1)
    (full : ∀ u ∈ U, (N G u).card = 13)
    (lk : ∀ u ∈ U, (links G U u).card = 8)
    (t40 : ((Uᶜ).filter fun z => (N G z ∩ U).card = 2).card = 40)
    (s10 : (U.filter fun u => bareCore G U u = 1).card = 10)
    (two : ∀ z ∉ U, (N G z ∩ U).card = 2 → (N G z).card = 12 ∧ (received G U z).card = 2 ∧
      cross G U z = 0 ∧ spill G U z = 0) : False :=
  Final.contradiction (G := G) (U := U) ⟨D,cap,full,lk,t40,s10,two⟩

end E151Next.Frontier14.Slope.Doubled
#print axioms E151Next.Frontier14.Slope.Doubled.impossible
