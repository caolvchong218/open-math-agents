import High14Upper74WideEdges
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Joint E151Next.Outside.Counting
namespace Wide
open E151Next.NearFlow.Press22
variable {a h k z : Fin n}

open E151Next.Outside.Labels

private lemma big_center {x : Fin n} (H : Clear G (U.erase x))
    (two : ∃ a ∈ U, ∃ b ∈ U, Bare G a b ∧ (¬ Clear G (U.erase a) ∨ ¬ Clear G (U.erase b))) :
    2 ≤ bareCore G U x := by
  have meets {u v : Fin n} (hu : u ∈ U) (hv : v ∈ U) (br : Bare G u v) : u = x ∨ v = x := by
    by_contra! miss
    exact H u (mem_erase.mpr ⟨miss.1,hu⟩) v (mem_erase.mpr ⟨miss.2,hv⟩) br
  by_contra! sm
  have clean {y : Fin n} (hy : y ∈ U) (xy : Bare G x y) : Clear G (U.erase y) := by
    have uniq {u : Fin n} (hu : u ∈ U) (xu : Bare G x u) : u = y :=
      card_le_one.mp (show bareCore G U x ≤ 1 by omega) _
        (mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr xu.1,hu⟩,xu⟩) _
        (mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr xy.1,hy⟩,xy⟩)
    intro u hu v hv b
    obtain ⟨uy,um⟩ := mem_erase.mp hu
    obtain ⟨vy,vm⟩ := mem_erase.mp hv
    rcases meets um vm b with e|e
    · exact vy (uniq vm (e ▸ b))
    exact uy (uniq um (e ▸ bare_reverse G b))
  obtain ⟨a,aa,b,bb,ab,out⟩ := two
  rcases meets aa bb ab with e|e
  · subst a
    exact out.elim (fun f => f H) (fun g => g (clean bb ab))
  subst b
  exact out.elim (fun f => f (clean aa (bare_reverse G ab))) (fun g => g H)

private lemma star_sub {i j r x : Fin n} (D : Data G U) (H : Clear G (U.erase x))
    (iU : i ∈ U) (jU : j ∈ U) (rU : r ∈ U) (ir : G.Adj i r)
    (ix : i ≠ x) (jx : j ≠ x) (rx : r ≠ x) :
    ∃ V ⊆ U, Clear G V ∧ i ∈ V ∧ j ∈ V ∧ r ∈ V ∧
      15 ≤ (N G i ∩ V).card + (N G j ∩ V).card := by
  have i8 := inner_eight G D.core iU
  have j8 := inner_eight G D.core jU
  by_cases sz : 15 ≤ (N G i ∩ U.erase x).card + (N G j ∩ U.erase x).card
  · exact ⟨U.erase x,erase_subset _ _,H,mem_erase.mpr ⟨ix,iU⟩,mem_erase.mpr ⟨jx,jU⟩,
      mem_erase.mpr ⟨rx,rU⟩,sz⟩
  have drop (v : Fin n) : (N G v ∩ U).card ≤ (N G v ∩ U.erase x).card + 1 := by
    have inc : N G v ∩ U ⊆ insert x (N G v ∩ U.erase x) := by
      intro y hy
      by_cases e : y = x
      · exact mem_insert.mpr (.inl e)
      exact mem_insert_of_mem (mem_inter.mpr
        ⟨(mem_inter.mp hy).1,mem_erase.mpr ⟨e,(mem_inter.mp hy).2⟩⟩)
    exact (card_le_card inc).trans (card_insert_le _ _)
  have same (v : Fin n) (nv : ¬ G.Adj v x) : (N G v ∩ U).card ≤ (N G v ∩ U.erase x).card := by
    apply card_le_card
    intro y hy
    exact mem_inter.mpr ⟨(mem_inter.mp hy).1,mem_erase.mpr
      ⟨fun e => nv (e ▸ (memN G).mp (mem_inter.mp hy).1),(mem_inter.mp hy).2⟩⟩
  have ai : G.Adj i x := by
    by_contra m
    have := same i m
    have := drop j
    omega
  have aj : G.Adj j x := by
    by_contra m
    have := same j m
    have := drop i
    omega
  let V := U.filter fun w => ¬ Bare G x w
  have cl : Clear G V := by
    intro a ha b hb edge
    obtain ⟨au,aa⟩ := mem_filter.mp ha
    obtain ⟨bu,bb⟩ := mem_filter.mp hb
    by_cases ax : a = x
    · exact bb (ax ▸ edge)
    by_cases bx : b = x
    · exact aa (bx ▸ bare_reverse G edge)
    exact H a (mem_erase.mpr ⟨ax,au⟩) b (mem_erase.mpr ⟨bx,bu⟩) edge
  have le {v : Fin n} (adj : G.Adj v x) : (N G v ∩ U).card ≤ (N G v ∩ V).card := by
    apply card_le_card
    intro y hy
    obtain ⟨yn,yu⟩ := mem_inter.mp hy
    exact mem_inter.mpr ⟨yn,mem_filter.mpr ⟨yu,fun b => b.2 v adj.symm ((memN G).mp yn).symm⟩⟩
  have iV : i ∈ V := mem_filter.mpr ⟨iU,fun b => by
    have iZ : 8 ≤ (N G i ∩ U).card := i8
    have ib : 0 < bareCore G U i := card_pos.mpr
      ⟨x,mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr ai,by
        by_contra nx
        have eq : U.erase x = U := erase_eq_of_notMem nx
        rw [eq] at sz
        omega⟩,bare_reverse G b⟩⟩
    have := gap_card G U i
    have := bare_gap G U i
    have := D.core.eight i iU
    have := drop i
    have := drop j
    omega⟩
  have jV : j ∈ V := mem_filter.mpr ⟨jU,fun b => by
    have jb : 0 < bareCore G U j := card_pos.mpr
      ⟨x,mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr aj,by
        by_contra nx
        have eq : U.erase x = U := erase_eq_of_notMem nx
        rw [eq] at sz
        omega⟩,bare_reverse G b⟩⟩
    have := gap_card G U j
    have := bare_gap G U j
    have := D.core.eight j jU
    have := drop i
    have := drop j
    omega⟩
  have rV : r ∈ V := mem_filter.mpr ⟨rU,fun b => b.2 i ai.symm ir.symm⟩
  have := le ai
  have := le aj
  exact ⟨V,filter_subset _ _,cl,iV,jV,rV,by omega⟩

theorem no_center (D : Frontier14.Data G U) (W : NearFlow.Witness22 G U)
    (hn : n = 74) (hm : U.card = 23)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u)
    (x : Fin n) : ¬ Clear G (U.erase x) := by
  intro H
  have big := big_center G H (two_edges G D W hn hm lower point)
  obtain ⟨z,hz,hd,ht,p,s,e,small⟩ := critical G D W hn hm lower point
  obtain ⟨r,rr⟩ := card_pos.mp (show 0 < (active G U z).card by omega)
  obtain ⟨rm,i,it,_,rx⟩ := active_in G rr
  obtain ⟨j,jm⟩ := card_pos.mp (show 0 < ((N G z ∩ U).erase i).card by
    rw [card_erase_of_mem it,ht];decide)
  obtain ⟨ji,jt⟩ := mem_erase.mp jm
  have ri : G.Adj r i := (mem_filter.mp (show i ∈ (N G z).filter (G.Adj r) by rw [rx];simp)).2
  have nx {v : Fin n} (hv : v ∈ N G z ∩ U) : v ≠ x := by
    intro ex
    subst v
    have t : bareCore G U x ≤ rough G U z :=
      single_le_sum (f := bareCore G U) (fun _ _ => Nat.zero_le _) hv
    omega
  have rn : r ≠ x := by
    intro ex
    subst r
    have t : bareCore G U x ≤ Patch.duty G U z :=
      single_le_sum (f := bareCore G U) (fun _ _ => Nat.zero_le _) rr
    omega
  obtain ⟨V,sub,J,iw,jw,rw',sz⟩ := star_sub G D H (mem_inter.mp it).2
    (mem_inter.mp jt).2 (active_sub G rr) ri.symm (nx it) (nx jt) rn
  have ii := mem_inter.mpr ⟨(mem_inter.mp it).1,iw⟩
  have jj := mem_inter.mpr ⟨(mem_inter.mp jt).1,jw⟩
  have pair : N G z ∩ V = {i,j} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset ii (singleton_subset_iff.mpr jj)) ?_
    have := card_le_card (inter_subset_inter (Subset.refl (N G z)) sub)
    simp [ji.symm]
    omega
  apply Patch.forbidden G J (fun m => hz (sub m)) ii jj ji pair sz D.fail hd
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

end Wide
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.Wide.no_center
