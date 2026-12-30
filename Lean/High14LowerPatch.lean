import High14LowerSide
namespace E151Next.Frontier14.Slope.Patch
open E151Next.NearFlow (bareCore cross spill rough)
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Flexible14
open E151Next.Outside.Joint
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}
    {z h k a b w v x y : Fin n}


lemma forbidden (J : Clear G U) (hz : z ∉ U)
    (hh : h ∈ N G z ∩ U) (kt : k ∈ N G z ∩ U) (kh : k ≠ h)
    (pair : N G z ∩ U = {h,k})
    (big : 15 ≤ (N G h ∩ U).card + (N G k ∩ U).card)
    (bad : ¬ G.cliqueTransversalNumber ≤ n - 14)
    (hd : (N G z).card = 12) (aa : a ∈ slot G U z h)
    (out : ∀ x ∈ N G z ∩ U, Bare G z x)
    (cap : ∀ x ∈ U \ N G z, c G z x ≤ 2) : False := by
  obtain ⟨am,ax⟩ := mem_filter.mp aa
  have hu := (mem_inter.mp hh).2
  have ku := (mem_inter.mp kt).2
  have af := slot_free_local G hz (Subset.refl U) (fun x hx y hy => J x hx y (mem_inter.mp hy).2) hh aa
  have ae : c G z a = 1 := by unfold c; rw [ax,card_singleton]
  have top := free_sperner G (d := 12) bad hd af
  rw [ae] at top
  have fbound : (freeSet G z).card ≤ 2 := by simpa using top
  have ka : ¬ G.Adj k a := by
    intro edge
    have m := mem_filter.mpr ⟨(mem_inter.mp kt).1,edge.symm⟩
    rw [ax,mem_singleton] at m
    exact kh m
  by_cases joint : ∃ b ∈ U, G.Adj h b ∧ G.Adj k b
  · obtain ⟨b,bu,hb,kb⟩ := joint
    have bn : b ∉ N G z := fun m => (out h hh).2 b ((memN G).mp m) hb
    have lo := cap b (mem_sdiff.mpr ⟨bu,bn⟩)
    obtain ⟨bf,be⟩ := Clear.pair_safe G J hz hh kt kh.symm (out h hh) bu hb kb lo
    have ab : a ≠ b := by rintro rfl; omega
    have both : (N G z).filter (G.Adj b) = {h,k} := by
      symm
      apply eq_of_subset_of_card_le
      · exact insert_subset (mem_filter.mpr ⟨(mem_inter.mp hh).1,hb.symm⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_inter.mp kt).1,kb.symm⟩))
      simpa [kh.symm,c] using lo
    have cover (x : Fin n) (_ : x ∈ U) (xf : x ∈ freeSet G z) : x = a ∨ x = b := by
      have eq : ({a,b} : Finset (Fin n)) = freeSet G z := by
        refine eq_of_subset_of_card_le (insert_subset af (singleton_subset_iff.mpr bf)) ?_
        simpa [ab] using top
      simpa [← eq] using xf
    have T : Clean.Rules G U z h k a b :=
      ⟨⟨bad,hz,fun x hx y hy => J x hx y (mem_inter.mp hy).2,
        hd,pair,kh.symm,out,mem_filter.mpr ⟨am,ax⟩,cover,cap⟩,
        J,bu,ab,bf,hb.symm,kb.symm,both⟩
    have left : (N G h ∩ U).card ≤ (rows G U a b h).card + 2 := by
      have inc := card_le_card (show (N G h ∩ U) ∩ {a,b} ⊆ ({a,b} : Finset (Fin n)) from inter_subset_right)
      have part := card_sdiff_add_card_inter (N G h ∩ U) {a,b}
      rw [card_pair ab] at inc
      unfold rows
      omega
    have right : (N G k ∩ U).card ≤ (rows G U a b k).card + 1 := by
      have inc : (N G k ∩ U) ∩ {a,b} ⊆ ({b} : Finset (Fin n)) := by
        intro x hx
        obtain ⟨xn,xp⟩ := mem_inter.mp hx
        exact (mem_insert.mp xp).resolve_left
          (fun xa => ka (xa ▸ (memN G).mp (mem_inter.mp xn).1))
      have le := card_le_card inc
      rw [card_singleton] at le
      have part := card_sdiff_add_card_inter (N G k ∩ U) {a,b}
      unfold rows
      omega
    have := T.bound
    omega
  obtain ⟨b,bf,cover⟩ : ∃ b ∈ freeSet G z, ∀ x ∈ U, x ∈ freeSet G z → x = a ∨ x = b := by
    have sm : ((freeSet G z).erase a).card ≤ 1 := by rw [card_erase_of_mem af];omega
    rcases ((freeSet G z).erase a).eq_empty_or_nonempty with e|⟨b,bm⟩
    · refine ⟨a,af,?_⟩
      intro x _ xf
      left
      by_contra xa
      have m := mem_erase.mpr ⟨xa,xf⟩
      rw [e] at m
      exact notMem_empty _ m
    refine ⟨b,mem_of_mem_erase bm,?_⟩
    intro x _ xf
    by_cases xa : x = a
    · exact .inl xa
    exact .inr (Finset.card_le_one.mp sm x (mem_erase.mpr ⟨xa,xf⟩) b bm)
  have T : Setup G U z h k a b :=
    ⟨bad,hz,fun x hx y hy => J x hx y (mem_inter.mp hy).2,hd,pair,kh.symm,out,
      mem_filter.mpr ⟨am,ax⟩,cover,cap⟩

  have tally := Mix.shifted T bf J
  have eq : rows G U a b k = N G k ∩ U := by
    refine Finset.Subset.antisymm sdiff_subset ?_
    intro u um
    refine mem_sdiff.mpr ⟨um,?_⟩
    intro hit
    have ku := (memN G).mp (mem_inter.mp um).1
    rcases mem_insert.mp hit with ua|ub
    · exact ka (ua ▸ ku)
    have ub' := mem_singleton.mp ub
    subst u
    have ab : a ≠ b := fun eq => ka (eq.symm ▸ ku)
    obtain ⟨q,hq,inc,aq,bq⟩ := free_clique G (d := 12) bad hd af bf ab
    obtain ⟨u,uq,ua,ub⟩ := extra_vertex G hq aq bq ab
      (J a (mem_sdiff.mp am).1 b (mem_inter.mp um).2)
    have un := (mem_insert.mp ((mem_insert.mp (inc uq)).resolve_left ua)).resolve_left ub
    have uh := slot_own G aa un (hq.1.1 aq uq ua.symm)
    exact joint ⟨b,(mem_inter.mp um).2,uh ▸ hq.1.1 uq bq ub,ku⟩
  rw [eq] at tally
  omega


/-- Deleting either end of the unique bare edge makes all remaining
core edges triangular. -/
def Single (U : Finset (Fin n)) (u v : Fin n) : Prop :=
  u ∈ U ∧ v ∈ U ∧ Bare G u v ∧ Clear G (U.erase u) ∧ Clear G (U.erase v)

variable {u : Fin n}

lemma Single.swap (H : Single G U u v) : Single G U v u :=
  ⟨H.2.1,H.1,bare_reverse G H.2.2.1,H.2.2.2.2,H.2.2.2.1⟩

lemma Single.test (H : Single G U u v) {x y : Fin n}
    (xu : x ∈ U) (yu : y ∈ U) (br : Bare G x y) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have l : x = u ∨ y = u := by
    by_contra! m
    exact H.2.2.2.1 x (mem_erase.mpr ⟨m.1,xu⟩) y (mem_erase.mpr ⟨m.2,yu⟩) br
  have r : x = v ∨ y = v := by
    by_contra! m
    exact H.2.2.2.2 x (mem_erase.mpr ⟨m.1,xu⟩) y (mem_erase.mpr ⟨m.2,yu⟩) br
  have ne := H.2.2.1.1.ne
  rcases l with l|l <;> rcases r with r|r <;>
    first | exact .inl ⟨l,r⟩ | exact .inr ⟨r,l⟩ | exact (ne (l.symm.trans r)).elim

private lemma pick (D : Data G U) (hn : n = 74) (hm : U.card ≤ 21)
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
    have hi := (partner_inner G D hn hm S.2.1 S.1 (bare_reverse G S.2.2.1)).1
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

theorem lone (D : Data G U) (hn : n = 74) (hm : U.card ≤ 21)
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
  obtain ⟨W,sub,J,iw,jw,rw',sz⟩ := pick G D hn hm H it jt rr ri.symm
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

end E151Next.Frontier14.Slope.Patch
#print axioms E151Next.Frontier14.Slope.Patch.lone
