import High14BranchBase

namespace E151Next.Frontier14
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.Outside.Labels
open E151Next.NearFlow (bareCore)
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U V S : Finset (Fin n)} {z : Fin n}

private theorem bare_greedy_price (price budget : ℕ) 
    (charge : ∀ b : ℕ, (b+1)*(price-b) ≤ budget) (U : Finset (Fin n)) (k : ℕ) (sub : S ⊆ U)
    (limit : ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, ¬ Bare G x y) → T.card ≤ k) :
    (∑ x ∈ S, (price - bareCore G U x)) ≤ budget * k := by
  induction k generalizing S with
  | zero =>
    rcases S.eq_empty_or_nonempty with e|⟨x,hx⟩
    · simp [e]
    have h := limit {x} (singleton_subset_iff.mpr hx) (by
      intro u hu v hv b
      exact b.1.ne ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm))
    simp at h
  | succ k ih =>
    rcases S.eq_empty_or_nonempty with e|ne
    · simp [e]
    obtain ⟨x,hx,hi⟩ := exists_max_image S (fun x => price - bareCore G U x) ne
    let R := insert x (S.filter (Bare G x))
    have xr : x ∈ R := mem_insert_self _ _
    have rs : R ⊆ S := insert_subset hx (filter_subset _ _)
    have sz : R.card ≤ bareCore G U x + 1 := by
      refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_le_card ?_) _)
      intro y hy
      obtain ⟨ys,b⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr b.1,sub ys⟩,b⟩
    have total : (∑ y ∈ R, (price - bareCore G U y)) ≤ budget := by
      calc
        _ ≤ ∑ _y ∈ R, (price - bareCore G U x) := sum_le_sum (fun y hy => hi y (rs hy))
        _ = R.card * (price - bareCore G U x) := by rw [sum_const,smul_eq_mul]
        _ ≤ _ := (Nat.mul_le_mul_right _ sz).trans (charge (bareCore G U x))
    have smaller : (∑ y ∈ S \ R, (price - bareCore G U y)) ≤ budget*k := by
      apply ih (sdiff_subset.trans sub)
      intro T ts ind
      have xn : x ∉ T := fun h => (mem_sdiff.mp (ts h)).2 xr
      have no {y : Fin n} (hy : y ∈ T) : ¬ Bare G x y := by
        intro br
        obtain ⟨ys,yr⟩ := mem_sdiff.mp (ts hy)
        exact yr (mem_insert_of_mem (mem_filter.mpr ⟨ys,br⟩))
      have h := limit (insert x T) (insert_subset hx (ts.trans sdiff_subset)) (by
        intro u hu v hv b
        rcases mem_insert.mp hu with rfl|ut <;> rcases mem_insert.mp hv with rfl|vt
        · exact b.1.ne rfl
        · exact no vt b
        · exact no ut (bare_reverse G b)
        exact ind u ut v vt b)
      rw [card_insert_of_notMem xn] at h
      omega
    have eq := sum_sdiff (f := fun y => price - bareCore G U y) rs
    rw [Nat.mul_succ]
    omega



private lemma sub14 : active14 G U z ⊆ U.erase z := by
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

private lemma label14 {u : Fin n} (hu : u ∈ active14 G U z) :
    ∀ v ∈ N G z ∩ U.erase z, ¬ Bare G u v :=
  fun _ hv => active_clean G hu _ (mem_inter.mpr
    ⟨(mem_inter.mp hv).1,mem_of_mem_erase (mem_inter.mp hv).2⟩)

private lemma free14 : active14 G U z ⊆ freeSet G z := by
  intro y hy
  obtain ⟨ym,h,ht,_,e⟩ := active_in G hy
  exact slot_free_local G (notMem_erase _ _) (sub14 G) (fun _ h => label14 G h)
    (core14 G ht) (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy,(mem_sdiff.mp ym).2⟩,e⟩)

theorem active_empty14 (D : Data G U) (hd : (N G z).card = 13) :
    (active14 G U z).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x hx
  have xn := (mem_sdiff.mp (active_in G hx).1).2
  exact (mem_filter.mp (free14 G hx)).2
    (large_set G (d := 13) D.fail _ (by rw [card_insert_of_notMem xn,hd]))

theorem active_one14 (D : Data G U) (hd : (N G z).card = 12) :
    (active14 G U z).card ≤ 2 := by
  rcases (active14 G U z).eq_empty_or_nonempty with e|⟨x,hx⟩
  · simp [e]
  obtain ⟨_,h,_,_,e⟩ := active_in G hx
  have hc : c G z x = 1 := by unfold c; rw [e,card_singleton]
  have bound := free_sperner G (d := 12) D.fail hd (free14 G hx)
  rw [hc] at bound
  exact (card_le_card (free14 G)).trans (by simpa using bound)

theorem active_bound (D : Data G U) (hd : (N G z).card = 12 ∨ (N G z).card = 11) :
    2 * (active14 G U z).card ≤ 4*(13-(N G z).card) +
      ∑ u ∈ active14 G U z, bareCore G U u := by
  rcases hd with hd|hd
  · have := active_one14 G D hd
    omega
  have lim (T : Finset (Fin n)) (ts : T ⊆ active14 G U z)
      (ind : ∀ x ∈ T, ∀ y ∈ T, ¬ Bare G x y) : T.card ≤ 4 := by
    have inc : T ⊆ pool G (U.erase z) T z := by
      intro x hx
      obtain ⟨xm,h,ht,_,e⟩ := active_in G (ts hx)
      exact mem_biUnion.mpr ⟨h,core14 G ht,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,(mem_sdiff.mp xm).2⟩,e⟩⟩
    have b := card_le_card inc
    rw [pool_card] at b
    exact b.trans (singles_two_local14 G D.fail (notMem_erase _ _) (ts.trans (sub14 G)) ind
      (fun _ h => label14 G (ts h)) hd)
  have w := bare_greedy_price G 2 2 (by
    intro b
    by_cases h : 2 ≤ b
    · rw [Nat.sub_eq_zero_of_le h,mul_zero]; omega
    interval_cases b <;> decide) U 4 (active_sub G) lim
  have h := sum_le_sum (s := active14 G U z) (f := fun _ => (2 : ℕ))
    (g := fun x => (2 - bareCore G U x) + bareCore G U x) (fun x _ => by omega)
  rw [sum_const,smul_eq_mul,sum_add_distrib] at h
  omega

end E151Next.Frontier14
#print axioms E151Next.Frontier14.active_bound
#print axioms E151Next.Frontier14.active_empty14
#print axioms E151Next.Frontier14.active_one14
