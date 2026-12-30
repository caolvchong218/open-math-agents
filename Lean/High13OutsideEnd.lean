import High13OutsideScore
import High13OutsideCommon
import High13Spokes22

namespace E151Next.Outside.Twenty
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open NearFlow Counting Joint Labels FiveColumns
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z : Fin n}

/-- One single row and a second row touching both labels exhaust all
the free rows. The remaining rows force a large family of independent
adjacent vertices in the link of the first label. -/
theorem dense_rows (D : NearFlow.Data G U)
    (common : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∃ w ∈ U, G.Adj u w ∧ G.Adj v w)
    (zo : z ∉ U) (hd : (N G z).card = 11) (ht : (N G z ∩ U).card = 2)
    (hs : (pool G U U z).card = 1) (e : spill G U z = 0) (m : contacts G U z = 0) :
    ∃ h ∈ U, ∃ I ⊆ N G h ∩ U, (N G h ∩ U).card ≤ I.card + 3 ∧ G.IsIndepSet (I : Set (Fin n)) := by
  have clear (x : Fin n) (xu : x ∈ U) (y : Fin n) (yu : y ∈ U) : ¬ Bare G x y := by
    intro b
    obtain ⟨t,_,xt,yt⟩ := common x xu y yu b.1.ne
    exact b.2 t xt yt
  have label (x : Fin n) (xu : x ∈ U) (y : Fin n) (hy : y ∈ N G z ∩ U) :=
    clear x xu y (mem_inter.mp hy).2
  have out (x : Fin n) (xt : x ∈ N G z ∩ U) : Bare G z x := by
    refine ⟨(memN G).mp (mem_inter.mp xt).1,?_⟩
    intro y zy xy
    have pos : 0 < c G x z := card_pos.mpr ⟨y,mem_filter.mpr ⟨(memN G).mpr xy,zy⟩⟩
    have le : c G x z ≤ contacts G U z := single_le_sum (f := fun u => c G u z)
      (fun _ _ => Nat.zero_le _) xt
    omega
  have cap (x : Fin n) (hx : x ∈ U \ N G z) : c G z x ≤ 2 := by
    have le : c G x z - 2 ≤ spill G U z := single_le_sum (f := fun u => c G u z - 2)
      (fun _ _ => Nat.zero_le _) hx
    rw [cc G x z] at le
    omega
  obtain ⟨a,ap⟩ := card_pos.mp (show 0 < (pool G U U z).card by omega)
  obtain ⟨h,hh,ax⟩ := mem_biUnion.mp ap
  obtain ⟨k,ke⟩ := card_pos.mp (show 0 < ((N G z ∩ U).erase h).card by
    rw [card_erase_of_mem hh,ht]; decide)
  obtain ⟨kh,kk⟩ := mem_erase.mp ke
  have pair : N G z ∩ U = {h,k} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset hh (singleton_subset_iff.mpr kk)) ?_
    simp [kh.symm,ht]
  have hu := (mem_inter.mp hh).2
  have ku := (mem_inter.mp kk).2
  have au := (mem_sdiff.mp (mem_filter.mp ax).1).1
  have ka : ¬ G.Adj k a := fun ka => kh (slot_own G ax (mem_inter.mp kk).1 ka.symm)
  obtain ⟨b,bu,hb,kb⟩ := common h hu k ku kh.symm
  have ab : a ≠ b := by rintro rfl; exact ka kb
  have bn : b ∉ N G z := fun bmem => (out h hh).2 b ((memN G).mp bmem) hb
  have bo : b ∈ U \ N G z := mem_sdiff.mpr ⟨bu,bn⟩
  have eq : (N G z).filter (G.Adj b) = N G z ∩ U := by
    symm
    apply eq_of_subset_of_card_le
    · rw [pair]
      exact insert_subset (mem_filter.mpr ⟨(mem_inter.mp hh).1,hb.symm⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_inter.mp kk).1,kb.symm⟩))
    exact (cap b bo).trans_eq ht.symm
  have bl : JointColumns.Block G U (N G z) {b} := by
    refine ⟨singleton_subset_iff.mpr bu,?_,?_,?_,?_,neighbourhood G (Subset.refl _)⟩
    · intro x hx
      exact label x ((mem_singleton.mp hx).symm ▸ bu)
    · intro u huv v hv
      exact (out u huv).2 v ((memN G).mp (mem_inter.mp hv).1)
    · intro x hx y hy xy
      exact xy.ne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)
    intro x hx v hv xv
    obtain rfl := mem_singleton.mp hx
    exact (mem_inter.mp (show v ∈ N G z ∩ U from eq ▸ mem_filter.mpr ⟨hv,xv⟩)).2
  have bf : b ∈ freeSet G z := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun w => zo (w ▸ bu),
      fun x => bn ((memN G).mpr x)⟩,?_⟩
    rintro ⟨q,hq,sub⟩
    exact JointColumns.block_safe G bl q hq (by simpa only [singleton_union] using sub)
  have T : Setup G U z h k a b := ⟨D.fail,zo,label,hd,pair,kh.symm,out,ax,bo,bf,ab,cap⟩
  let F := winners G U a b h k
  have hrow : (N G h ∩ U).card ≤ (rows G U a b h).card + 2 := by
    have ub := card_le_card (show ({a,b} : Finset (Fin n)) ∩ (N G h ∩ U) ⊆
      ({a,b} : Finset (Fin n)) from inter_subset_left)
    have ge := inner_eight G D.core hu
    unfold rows
    rw [card_sdiff]
    rw [show ({a,b} : Finset (Fin n)).card = 2 by simp [ab]] at ub
    omega
  have krow : 7 ≤ (rows G U a b k).card := by
    have lb := inner_eight G D.core ku
    have sub : (N G k ∩ U).erase b ⊆ rows G U a b k := by
      intro x hx
      obtain ⟨xb,xn⟩ := mem_erase.mp hx
      have xa : x ≠ a := by rintro rfl; exact ka ((memN G).mp (mem_inter.mp xn).1)
      exact mem_sdiff.mpr ⟨xn,by simp [xa,xb]⟩
    have le := card_le_card sub
    rw [card_erase_of_mem (mem_inter.mpr ⟨(memN G).mpr kb,bu⟩)] at le
    omega
  have many : (N G h ∩ U).card ≤ F.card + 4 := by
    have bound := T.tally
    unfold F
    omega
  have valid (x : Fin n) (hx : x ∈ F) :
      x ∈ U ∧ x ≠ b ∧ G.Adj h x ∧ G.Adj a x ∧ ∀ y, G.Adj y a → G.Adj y h → ¬ G.Adj y x := by
    obtain ⟨xm,p⟩ := mem_filter.mp hx
    have prop : x ∈ U ∧ x ≠ b := by
      rcases mem_union.mp xm with l|l <;>
        exact ⟨(mem_inter.mp (mem_sdiff.mp l).1).2,
          fun r => (mem_sdiff.mp l).2 (mem_insert_of_mem (mem_singleton.mpr r))⟩
    exact ⟨prop.1,prop.2,p.resolve_left (clear a au x prop.1)⟩
  have bnot : b ∉ F := fun x => (valid b x).2.1 rfl
  have ba := (free_adj G (d := 11) D.fail hd T.afree T.bfree ab).symm
  refine ⟨h,hu,insert b F,insert_subset (mem_inter.mpr ⟨(memN G).mpr hb,bu⟩) ?_,?_,?_⟩
  · intro x hx
    exact mem_inter.mpr ⟨(memN G).mpr (valid x hx).2.2.1,(valid x hx).1⟩
  · rw [card_insert_of_notMem bnot]; omega
  intro x hx y hy ne xy
  change x ∈ insert b F at hx
  change y ∈ insert b F at hy
  rcases mem_insert.mp hx with rfl|xf <;> rcases mem_insert.mp hy with rfl|yf
  · exact ne rfl
  · exact (valid _ yf).2.2.2.2 _ ba hb.symm xy
  · exact (valid _ xf).2.2.2.2 _ ba hb.symm xy.symm
  exact (valid _ yf).2.2.2.2 _ (valid _ xf).2.2.2.1.symm (valid _ xf).2.2.1.symm xy


theorem no_common (E : SimpleGraph (Fin n)) (D : NearFlow.Data G U)
    (lower : 24 * U.card ≤ ∑ u ∈ U, linkSum G u) (hn : n = 61)
    (sub : E ≤ G) (no : ¬ HasHit E) (minimal : ∀ H, H < E → HasHit H)
    (inside : ∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ links G U u)
    (sz : 20 ≤ U.card ∧ U.card ≤ 21)
    (common : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∃ w ∈ U, G.Adj u w ∧ G.Adj v w) : False := by
  obtain ⟨z,zo,hd,ht,hs,e,m⟩ := forced_column G D lower hn sz common
  obtain ⟨h,hu,I,si,hi,ii⟩ := dense_rows G D common zo hd ht hs e m
  have gap := Spokes.leave_four E G sub no minimal inside hu
    (show I ∩ links G U h ⊆ links G U h from inter_subset_right)
    (fun x hx y hy ne => ii (mem_inter.mp hx).1 (mem_inter.mp hy).1 ne)
  have count := card_union_add_card_inter I (links G U h)
  have le := card_le_card (union_subset si (show links G U h ⊆ N G h ∩ U from
    fun _ hv => mem_inter.mpr ⟨links_sub G U h hv,links_core G U h hv⟩))
  omega

theorem minimal_twentyone61 (E : SimpleGraph (Fin n)) (D : NearFlow.Data G U)
    (lower : 24 * U.card ≤ ∑ u ∈ U, linkSum G u) (hn : n = 61)
    (sub : E ≤ G) (no : ¬ HasHit E) (minimal : ∀ H, H < E → HasHit H)
    (inside : ∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ links G U u)
    (out : ∀ v ∉ U, N E v = ∅) : 21 ≤ U.card := by
  have known := Nineteen.minimal_twenty61 G E D lower hn sub no minimal inside out
  by_contra! small
  have sz : U.card = 20 := by omega
  apply no_common G E D lower hn sub no minimal inside ⟨known,by omega⟩
  intro u hu v hv ne
  obtain ⟨w,wu,uw,vw⟩ := small_common20 G E D hn sz lower sub no minimal inside out hu hv ne
  exact ⟨w,wu,sub uw,sub vw⟩

end E151Next.Outside.Twenty
#print axioms E151Next.Outside.Twenty.no_common
#print axioms E151Next.Outside.Twenty.minimal_twentyone61
