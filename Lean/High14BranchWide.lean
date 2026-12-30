import High14BranchFlows
import High14Upper74WideHubs
namespace E151Next.Frontier14.Slope.Wide
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow (bareCore gap_card bare_gap cross spill rough)
open E151Next.Outside E151Next.Outside.Labels E151Next.Outside.Counting
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}
    {z a b h k : Fin n}

lemma reach (D : Data G U) (hn : n = 74) (hm : U.card = 23)
    (hz : z ∉ U) (hd : (N G z).card = 12) (ht : (N G z ∩ U).card = 2)
    (p : cross G U z = 0) (e : spill G U z = 0)
    (aa : a ∈ active G U z) (bb : b ∈ active G U z) (ab : a ≠ b)
    (ca : bareCore G U a = 1) (cb : bareCore G U b = 1)
    (rs : rough G U z ≤ 1) :
    rough G U z = 1 ∧ 8 ≤ fee G U z a + fee G U z b := by
  obtain ⟨_,h,hh,hl,ax⟩ := active_in G aa
  obtain ⟨_,k,kk,kl,bx⟩ := active_in G bb
  have hk : h ≠ k := by
    rintro rfl
    have := Pair.same_bound G D hz hd ht p aa bb ab ax bx
    omega
  have pair : N G z ∩ U = {h,k} := by
    symm
    exact eq_of_subset_of_card_le (insert_subset hh (singleton_subset_iff.mpr kk))
      (by rw [card_pair hk,ht])
  have r : rough G U z = bareCore G U h + bareCore G U k := by simp [rough,pair,hk]
  have co := Flows.pressure G D hz hd ht p e aa bb ab ax bx ca.le cb.le
  have cap := spoke_cap G D hn hm (active_sub G aa) ca ((memN G).mp (links_sub G U a hl))
  have pos : bareCore G U h + bareCore G U k = 1 := by
    by_contra no
    have := co.1 (by omega)
    omega
  refine ⟨r.trans pos,?_⟩
  by_cases hs : bareCore G U h = 1
  · have act : bareCore G U a = 1 ∧ ∃ w ∈ links G U a,
        (N G z).filter (G.Adj a) = {w} ∧ warm G U a w :=
      ⟨ca,h,hl,ax,hs,co.2 pos⟩
    unfold fee
    rw [if_pos act]
    split_ifs <;> omega
  have co' := Flows.pressure G D hz hd ht p e bb aa ab.symm bx ax cb.le ca.le
  have act : bareCore G U b = 1 ∧ ∃ w ∈ links G U b,
      (N G z).filter (G.Adj b) = {w} ∧ warm G U b w :=
    ⟨cb,k,kl,bx,by omega,co'.2 (by omega)⟩
  unfold fee
  rw [if_pos act]
  split_ifs <;> omega

theorem two_charge (D : Data G U) (hn : n = 74) (hm : U.card = 23)
    (hz : z ∉ U) (hd : (N G z).card = 12) (ht : (N G z ∩ U).card = 2)
    (p : cross G U z = 0) (e : spill G U z = 0) (s : (active G U z).card = 2) :
    11 ≤ charges G U z := by
  have cap (u : Fin n) (hu : u ∈ U) : bareCore G U u ≤ 2 := by
    have := ten G D hn (by omega) hu
    have := D.core.eight u hu
    have := gap_card G U u
    have := bare_gap G U u
    omega
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp s
  have aa : a ∈ active G U z := by simp [eq]
  have bb : b ∈ active G U z := by simp [eq]
  have ca := cap a (active_sub G aa)
  have cb := cap b (active_sub G bb)
  have tags : 3 * rough G U z ≤ ∑ h ∈ N G z ∩ U, tag G U h := by
    unfold rough
    rw [mul_sum]
    apply sum_le_sum
    intro u hu
    have := cap u (mem_inter.mp hu).2
    unfold tag
    split <;> omega
  have price (u : Fin n) (hu : u ∈ U) :
      3 * bareCore G U u ≤ fee G U z u ∧ (2 ≤ bareCore G U u → 8 ≤ fee G U z u) := by
    have := cap u hu
    unfold fee
    split_ifs <;> omega
  have xa := price a (active_sub G aa)
  have xb := price b (active_sub G bb)
  have pay : 11 ≤ fee G U z a + fee G U z b + 3 * rough G U z := by
    by_contra! low
    have choice := Pair.paired G D hz hd ht p aa bb ab
    have ca1 : bareCore G U a = 1 := by omega
    have cb1 : bareCore G U b = 1 := by omega
    have := reach G D hn hm hz hd ht p e aa bb ab ca1 cb1 (by omega)
    omega
  unfold charges
  rw [eq,sum_pair ab]
  omega

end E151Next.Frontier14.Slope.Wide
#print axioms E151Next.Frontier14.Slope.Wide.two_charge
