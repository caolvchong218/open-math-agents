import High14Upper74Fees
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Labels
namespace BarePaths
variable {z x y r : Fin n} {S R : Finset (Fin n)}

private lemma sub14 : active G U z ⊆ U.erase z := by
  intro x hx
  refine mem_erase.mpr ⟨?_,active_sub G hx⟩
  rintro rfl
  obtain ⟨_,d,h,_,e⟩ := mem_filter.mp hx
  have eq : (N G x).filter (G.Adj x) = N G x :=
    filter_true_of_mem (fun a ha => (memN G).mp ha)
  rw [eq] at e
  rw [e,card_singleton] at d
  omega

private lemma core14 {h : Fin n} (ht : h ∈ N G z ∩ U) : h ∈ N G z ∩ U.erase z :=
  mem_inter.mpr ⟨(mem_inter.mp ht).1,mem_erase.mpr
    ⟨((memN G).mp (mem_inter.mp ht).1).ne.symm,(mem_inter.mp ht).2⟩⟩

private lemma label14 {u : Fin n} (hu : u ∈ active G U z) :
    ∀ v ∈ N G z ∩ U.erase z, ¬ Bare G u v :=
  fun _ hv => active_clean G hu _ (mem_inter.mpr
    ⟨(mem_inter.mp hv).1,mem_of_mem_erase (mem_inter.mp hv).2⟩)



noncomputable def tag (z x : Fin n) := (N G z).filter (G.Adj x)
noncomputable def fibre (S : Finset (Fin n)) (z x : Fin n) :=
  S.filter fun v => tag G z v = tag G z x

lemma tag_different (sub : S ⊆ active G U z) (hx : x ∈ S) (b : Bare G x y) :
    tag G z x ≠ tag G z y := by
  obtain ⟨_,h,ht,_,eq⟩ := active_in G (sub hx)
  intro same
  have mx : h ∈ tag G z x := by unfold tag; rw [eq]; simp
  exact b.2 h (mem_filter.mp mx).2 (mem_filter.mp (same ▸ mx : h ∈ tag G z y)).2

lemma fibre_bound (D : Frontier14.Data G U) (hd : (N G z).card = 11)
    (sub : S ⊆ active G U z) (hx : x ∈ S) : (fibre G S z x).card ≤ 3 := by
  obtain ⟨_,h,ht,_,eq⟩ := active_in G (sub hx)
  have inc : fibre G S z x ⊆ slot G S z h := by
    intro v hv
    obtain ⟨vs,same⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨vs,(mem_sdiff.mp (active_in G (sub vs)).1).2⟩,same.trans eq⟩
  have le := (card_le_card inc).trans (slot_cap14 G D.fail (mem_inter.mp ht).1)
  omega

private lemma is_free (hx : x ∈ active G U z) : x ∈ freeSet G z := by
  obtain ⟨m,h,ht,_,eq⟩ := active_in G hx
  apply slot_free_local G (notMem_erase _ _) (sub14 G) (fun _ ho => label14 G ho) (core14 G ht)
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,(mem_sdiff.mp m).2⟩,eq⟩

private lemma add_pair (hx : x ∈ active G U z) (hy : y ∈ active G U z)
    (ne : x ≠ y) (ok : ¬ G.Adj x y ∨ (¬ Bare G x y ∧ tag G z x ≠ tag G z y)) :
    Safe G (insert x (insert y (N G z))) := by
  intro q hq inc
  have xq : x ∈ q := by
    by_contra m
    apply (mem_filter.mp (is_free G hy)).2
    exact ⟨q,hq,fun _ ha => (mem_insert.mp (inc ha)).resolve_left (fun e => m (e ▸ ha))⟩
  have yq : y ∈ q := by
    by_contra m
    apply (mem_filter.mp (is_free G hx)).2
    refine ⟨q,hq,?_⟩
    intro a ha
    rcases mem_insert.mp (inc ha) with e|h
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem ((mem_insert.mp h).resolve_left (fun e => m (e ▸ ha)))
  obtain ⟨no,diff⟩ := ok.resolve_left (not_not.mpr (hq.1.1 xq yq ne))
  obtain ⟨a,aq,ax,ay⟩ := extra_vertex G hq xq yq ne no
  have az := (mem_insert.mp ((mem_insert.mp (inc aq)).resolve_left ax)).resolve_left ay
  have ta : a ∈ tag G z x := mem_filter.mpr ⟨az,hq.1.1 xq aq ax.symm⟩
  have tb : a ∈ tag G z y := mem_filter.mpr ⟨az,hq.1.1 yq aq ay.symm⟩
  obtain ⟨_,h,_,_,ex⟩ := active_in G hx
  obtain ⟨_,k,_,_,ey⟩ := active_in G hy
  unfold tag at *
  rw [ex,mem_singleton] at ta
  rw [ey,mem_singleton] at tb
  exact diff (by rw [ex,ey,← ta,← tb])

private lemma triple (D : Frontier14.Data G U) (hd : (N G z).card = 11)
    (hx : x ∈ active G U z) (hy : y ∈ active G U z) (hr : r ∈ active G U z)
    (xy : x ≠ y) (xr : x ≠ r) (yr : y ≠ r) (miss : ¬ G.Adj x y)
    (okx : ¬ G.Adj x r ∨ (¬ Bare G x r ∧ tag G z x ≠ tag G z r))
    (oky : ¬ G.Adj y r ∨ (¬ Bare G y r ∧ tag G z y ≠ tag G z r)) : False := by
  have xn := (mem_sdiff.mp (active_in G hx).1).2
  have yn := (mem_sdiff.mp (active_in G hy).1).2
  have rn := (mem_sdiff.mp (active_in G hr).1).2
  have big : 14 ≤ (insert x (insert y (insert r (N G z)))).card := by
    have mx : x ∉ insert y (insert r (N G z)) := by simp [xy,xr,xn]
    have my : y ∉ insert r (N G z) := by simp [yr,yn]
    rw [card_insert_of_notMem mx,card_insert_of_notMem my,card_insert_of_notMem rn,hd]
  obtain ⟨q,hq,inc⟩ := large_set G (d := 13) D.fail _ big
  by_cases xq : x ∈ q
  · have m : y ∉ q := fun h => miss (hq.1.1 xq h xy)
    apply add_pair G hx hr xr okx q hq
    intro a ha
    rcases mem_insert.mp (inc ha) with e|a'
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem ((mem_insert.mp a').resolve_left (fun e => m (e ▸ ha)))
  exact add_pair G hy hr yr oky q hq
    (fun _ ha => (mem_insert.mp (inc ha)).resolve_left (fun e => xq (e ▸ ha)))

lemma two (D : Frontier14.Data G U) (hd : (N G z).card = 11)
    (sub : S ⊆ active G U z) (v : Fin n) : (S.filter (Bare G v)).card ≤ 2 := by
  by_contra! big
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (S.filter (Bare G v)).card by omega)
  have pair : 1 < ((S.filter (Bare G v)).erase x).card := by rw [card_erase_of_mem hx]; omega
  obtain ⟨y,r,hy,hr,yr⟩ := one_lt_card_iff.mp pair
  obtain ⟨yx,hy⟩ := mem_erase.mp hy
  obtain ⟨rx,hr⟩ := mem_erase.mp hr
  obtain ⟨xs,bx⟩ := mem_filter.mp hx
  obtain ⟨ys,by'⟩ := mem_filter.mp hy
  obtain ⟨rs,br⟩ := mem_filter.mp hr
  exact triple G D hd (sub xs) (sub ys) (sub rs) yx.symm rx.symm yr
    (bx.2 y by'.1) (.inl (bx.2 r br.1)) (.inl (by'.2 r br.1))

lemma path_cover (D : Frontier14.Data G U) (hd : (N G z).card = 11)
    (sub : S ⊆ active G U z) {v : Fin n} (hx : x ∈ S) (hy : y ∈ S) (hr : r ∈ S)
    (bx : Bare G v x) (by' : Bare G v y) (xy : x ≠ y)
    (rx : tag G z r ≠ tag G z x) (ry : tag G z r ≠ tag G z y) :
    Bare G x r ∨ Bare G y r := by
  by_contra! none
  exact triple G D hd (sub hx) (sub hy) (sub hr) xy
    (fun e => rx (congrArg (tag G z) e.symm)) (fun e => ry (congrArg (tag G z) e.symm))
    (bx.2 y by'.1) (.inr ⟨none.1,rx.symm⟩) (.inr ⟨none.2,ry.symm⟩)

end BarePaths
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.BarePaths.path_cover
