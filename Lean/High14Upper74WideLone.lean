import High14LowerPatch
import High14BranchCut
namespace E151Next.Frontier14.Slope.Wide
open E151Next.NearFlow (bareCore cross spill rough bare_gap gap_card)
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Flexible14
open E151Next.Outside.Joint
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}
    {z h k a b w v x y : Fin n}



open E151Next.Frontier14.Slope.Patch (Single forbidden)
variable {u : Fin n}

/-- The one-edge argument only needs an internal degree of at least nine
at a bare-edge endpoint. This holds for every support size. -/
private lemma pick (D : Data G U)
    (H : Single G U u v) (hh : h ∈ N G z ∩ U) (kt : k ∈ N G z ∩ U)
    (aa : a ∈ active G U z) (ha : G.Adj h a) :
    ∃ W ⊆ U, Clear G W ∧ h ∈ W ∧ k ∈ W ∧ a ∈ W ∧
      15 ≤ (N G h ∩ W).card + (N G k ∩ W).card := by
  have hu := (mem_inter.mp hh).2
  have ku := (mem_inter.mp kt).2
  have au := active_sub G aa
  let P := ({h,k,a} : Finset (Fin n))
  have good (x : Fin n) (xp : x ∈ P) (y : Fin n) (yp : y ∈ P) : ¬Bare G x y := by
    intro br
    have self : ∀ z, ¬Bare G z z := fun _ e => e.1.ne rfl
    have hk : ¬Bare G h k := fun b =>
      b.2 z ((memN G).mp (mem_inter.mp hh).1).symm ((memN G).mp (mem_inter.mp kt).1).symm
    simp only [P,mem_insert,mem_singleton] at xp yp
    rcases xp with rfl|rfl|rfl <;> rcases yp with rfl|rfl|rfl <;>
      first | exact br.1.ne rfl | exact hk br | exact hk (bare_reverse G br) |
        exact active_clean G aa _ hh br | exact active_clean G aa _ kt br |
        exact active_clean G aa _ hh (bare_reverse G br) |
        exact active_clean G aa _ kt (bare_reverse G br)
  have avoid : ∃ x y, Single G U x y ∧ x ∉ P := by
    by_cases m : u ∈ P
    · exact ⟨v,u,H.swap G,fun e => good u m v e H.2.2.1⟩
    exact ⟨u,v,H,m⟩
  obtain ⟨x,y,S,nx⟩ := avoid
  have lowH := inner_eight G D.core hu
  have lowK := inner_eight G D.core ku
  have drop (i j : Fin n) : (N G i ∩ U).card ≤ (N G i ∩ U.erase j).card + 1 := by
    have inc : N G i ∩ U ⊆ insert j (N G i ∩ U.erase j) := by
      intro p pm
      by_cases e : p = j
      · exact mem_insert.mpr (.inl e)
      exact mem_insert_of_mem (mem_inter.mpr
        ⟨(mem_inter.mp pm).1,mem_erase.mpr ⟨e,(mem_inter.mp pm).2⟩⟩)
    exact (card_le_card inc).trans (card_insert_le _ _)
  have same (i j : Fin n) (nh : ¬ G.Adj i j) : (N G i ∩ U).card ≤ (N G i ∩ U.erase j).card := by
    apply card_le_card
    intro p pm
    exact mem_inter.mpr ⟨(mem_inter.mp pm).1,mem_erase.mpr
      ⟨fun e => nh (e ▸ (memN G).mp (mem_inter.mp pm).1),(mem_inter.mp pm).2⟩⟩
  have done' (i j : Fin n) (R : Single G U i j) (miss : i ∉ P)
      (sz : 15 ≤ (N G h ∩ U.erase i).card + (N G k ∩ U.erase i).card) :
      ∃ W ⊆ U, Clear G W ∧ h ∈ W ∧ k ∈ W ∧ a ∈ W ∧
        15 ≤ (N G h ∩ W).card + (N G k ∩ W).card := by
    simp only [P,mem_insert,mem_singleton,not_or] at miss
    exact ⟨U.erase i,erase_subset _ _,R.2.2.2.1,mem_erase.mpr ⟨Ne.symm miss.1,hu⟩,
      mem_erase.mpr ⟨Ne.symm miss.2.1,ku⟩,mem_erase.mpr ⟨Ne.symm miss.2.2,au⟩,sz⟩
  have i := drop h x
  have j := drop k x
  by_cases e : y ∈ P
  · apply done' x y S nx
    have hi : 9 ≤ (N G y ∩ U).card := by
      have positive : 0 < bareCore G U y := card_pos.mpr
        ⟨x,mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr S.2.2.1.1.symm,S.1⟩,bare_reverse G S.2.2.1⟩⟩
      have l := D.core.eight y S.2.1
      have k := gap_card G U y
      have b := bare_gap G U y
      omega
    simp only [P,mem_insert,mem_singleton] at e
    rcases e with rfl|rfl|rfl
    · omega
    · omega
    have hx : ¬ G.Adj h x := fun e => S.2.2.1.2 h e.symm ha.symm
    have := same h x hx
    omega
  by_cases hx : G.Adj h x
  · by_cases kx : G.Adj k x
    · have := same h y (fun e => S.2.2.1.2 h hx.symm e.symm)
      have := same k y (fun e => S.2.2.1.2 k kx.symm e.symm)
      exact done' y x (S.swap G) e (by omega)
    have := same k x kx
    exact done' x y S nx (by omega)
  have := same h x hx
  exact done' x y S nx (by omega)

theorem lone (D : Data G U)
    (H : Single G U u v) (hz : z ∉ U) (hd : (N G z).card = 12)
    (ht : (N G z ∩ U).card = 2) (p : cross G U z = 0) (e : spill G U z = 0) :
    (active G U z).card = 0 := by
  by_contra! miss
  obtain ⟨r,rr⟩ := card_pos.mp (Nat.pos_of_ne_zero miss)
  obtain ⟨rm,i,it,_,rx⟩ := active_in G rr
  obtain ⟨j,jm⟩ := card_pos.mp (show 0 < ((N G z ∩ U).erase i).card by
    rw [card_erase_of_mem it,ht];decide)
  obtain ⟨ji,jt⟩ := mem_erase.mp jm
  have ri : G.Adj r i := (mem_filter.mp (show i ∈ (N G z).filter (G.Adj r) by rw [rx];simp)).2
  obtain ⟨W,sub,J,iw,jw,rw',sz⟩ := pick G D H it jt rr ri.symm
  have ii := mem_inter.mpr ⟨(mem_inter.mp it).1,iw⟩
  have jj := mem_inter.mpr ⟨(mem_inter.mp jt).1,jw⟩
  have pair : N G z ∩ W = {i,j} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset ii (singleton_subset_iff.mpr jj)) ?_
    have := card_le_card (inter_subset_inter (Subset.refl (N G z)) sub)
    simp [ji.symm]
    omega
  apply forbidden G J (fun m => hz (sub m)) ii jj ji pair sz D.fail hd
    (mem_filter.mpr ⟨mem_sdiff.mpr ⟨rw',(mem_sdiff.mp rm).2⟩,rx⟩)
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


end E151Next.Frontier14.Slope.Wide
#print axioms E151Next.Frontier14.Slope.Wide.lone
