import High14Branch
import High14Upper75Paths

namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.Outside.Labels
open E151Next.NearFlow (bareCore)
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U V S : Finset (Fin n)} {z : Fin n}

lemma active_in {x : Fin n} (hx : x ∈ active G U z) :
    x ∈ U \ N G z ∧ ∃ h ∈ N G z ∩ U, h ∈ links G U x ∧
      (N G z).filter (G.Adj x) = {h} := by
  obtain ⟨m,_,h,hl,e⟩ := mem_filter.mp hx
  have hh : h ∈ (N G z).filter (G.Adj x) := by rw [e]; simp
  exact ⟨m,h,mem_inter.mpr ⟨(mem_filter.mp hh).1,links_core G U x hl⟩,hl,e⟩

lemma active_clean {x : Fin n} (hx : x ∈ active G U z) :
    ∀ v ∈ N G z ∩ U, ¬ Bare G x v := by
  intro v hv br
  obtain ⟨_,h,_,hl,e⟩ := active_in G hx
  have vm := mem_filter.mpr ⟨(mem_inter.mp hv).1,br.1⟩
  rw [e,mem_singleton] at vm
  subst v
  obtain ⟨y,hy,vy⟩ := (mem_filter.mp hl).2
  exact br.2 y (mem_filter.mp hy).2 vy

lemma into_pool (sub : S ⊆ active G U z) : S ⊆ pool G U S z := by
  intro x hx
  obtain ⟨xm,h,ht,_,e⟩ := active_in G (sub hx)
  exact mem_biUnion.mpr ⟨h,ht,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,(mem_sdiff.mp xm).2⟩,e⟩⟩

lemma active_sub : active G U z ⊆ U :=
  fun _ hx => (mem_sdiff.mp (active_in G hx).1).1

lemma active_cap (D : Data G U) (z : Fin n) :
    (active G U z).card ≤ (14 - (N G z).card) * (N G z ∩ U).card := by
  have h := card_le_card (into_pool G (Subset.refl (active G U z)))
  rw [pool_card] at h
  exact h.trans (singles_cap_raw14 G D.fail U _ z)

private theorem bare_greedy_price (price : ℕ → ℕ) (budget : ℕ) 
    (charge : ∀ b : ℕ, (b+1)*(price b) ≤ budget) (U : Finset (Fin n)) (k : ℕ) (sub : S ⊆ U)
    (limit : ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, ¬ Bare G x y) → T.card ≤ k) :
    (∑ x ∈ S, (price (bareCore G U x))) ≤ budget * k := by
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
    obtain ⟨x,hx,hi⟩ := exists_max_image S (fun x => price (bareCore G U x)) ne
    let R := insert x (S.filter (Bare G x))
    have xr : x ∈ R := mem_insert_self _ _
    have rs : R ⊆ S := insert_subset hx (filter_subset _ _)
    have sz : R.card ≤ bareCore G U x + 1 := by
      refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_le_card ?_) _)
      intro y hy
      obtain ⟨ys,b⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr b.1,sub ys⟩,b⟩
    have total : (∑ y ∈ R, (price (bareCore G U y))) ≤ budget := by
      calc
        _ ≤ ∑ _y ∈ R, (price (bareCore G U x)) := sum_le_sum (fun y hy => hi y (rs hy))
        _ = R.card * (price (bareCore G U x)) := by rw [sum_const,smul_eq_mul]
        _ ≤ _ := (Nat.mul_le_mul_right _ sz).trans (charge (bareCore G U x))
    have smaller : (∑ y ∈ S \ R, (price (bareCore G U y))) ≤ budget*k := by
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
    have eq := sum_sdiff (f := fun y => price (bareCore G U y)) rs
    rw [Nat.mul_succ]
    omega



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

lemma free : active G U z ⊆ freeSet G z := by
  intro y hy
  obtain ⟨ym,h,ht,_,e⟩ := active_in G hy
  exact slot_free_local G (notMem_erase _ _) (sub14 G) (fun _ h => label14 G h)
    (core14 G ht) (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy,(mem_sdiff.mp ym).2⟩,e⟩)

theorem active_empty (D : Data G U) (hd : (N G z).card = 13) :
    (active G U z).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x hx
  have xn := (mem_sdiff.mp (active_in G hx).1).2
  exact (mem_filter.mp (free G hx)).2
    (large_set G (d := 13) D.fail _ (by rw [card_insert_of_notMem xn,hd]))

theorem active_one (D : Data G U) (hd : (N G z).card = 12) :
    (active G U z).card ≤ 2 := by
  rcases (active G U z).eq_empty_or_nonempty with e|⟨x,hx⟩
  · simp [e]
  obtain ⟨_,h,_,_,e⟩ := active_in G hx
  have hc : c G z x = 1 := by unfold c; rw [e,card_singleton]
  have bound := free_sperner G (d := 12) D.fail hd (free G hx)
  rw [hc] at bound
  exact (card_le_card (free G)).trans (by simpa using bound)

private theorem closed (b : ℕ) : (b + 1) * (32 - rate b) ≤ 36 := by
  have le := Nat.mul_div_le 36 (b+1)
  have aux (k : ℕ) : 32 - (32 - k) ≤ k := by omega
  have a : 32 - rate b ≤ 36 / (b+1) := aux _
  exact (Nat.mul_le_mul_left (b+1) a).trans le

lemma weighted (D : Data G U) (hd : (N G z).card = 11) :
    32 * (active G U z).card ≤ 144 + fees G U z := by
  have lim (T : Finset (Fin n)) (ts : T ⊆ active G U z)
      (ind : ∀ x ∈ T, ∀ y ∈ T, ¬ Bare G x y) : T.card ≤ 4 := by
    have inc : T ⊆ pool G (U.erase z) T z := by
      intro x hx
      obtain ⟨xm,h,ht,_,e⟩ := active_in G (ts hx)
      exact mem_biUnion.mpr ⟨h,core14 G ht,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,(mem_sdiff.mp xm).2⟩,e⟩⟩
    have b := card_le_card inc
    rw [pool_card] at b
    exact b.trans (singles_two_local14 G D.fail (notMem_erase _ _) (ts.trans (sub14 G)) ind
      (fun _ h => label14 G (ts h)) hd)
  have w := bare_greedy_price G (fun b => 32 - rate b) 36 closed U 4 (active_sub G) lim
  have h := sum_le_sum (s := active G U z) (f := fun _ => (32 : ℕ))
    (g := fun x => (32 - rate (bareCore G U x)) + rate (bareCore G U x)) (fun x _ => by omega)
  rw [sum_const,smul_eq_mul,sum_add_distrib] at h
  unfold fees
  omega

lemma internal_two (D : Data G U) (hd : (N G z).card = 11) :
    48 * (received G U z).card ≤ 48 * bareCore G U z + 144 + fees G U z := by
  have a := weighted G D hd
  have b := received_le G D z
  have s := card_le_card (received_sub G U z)
  rw [hd] at b
  omega

end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.internal_two
#print axioms E151Next.Frontier14.Slope.active_empty
#print axioms E151Next.Frontier14.Slope.active_one
