import High13SwapGlobalDefs

namespace E151Next.NearFlow

open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U S : Finset (Fin n)} {z : Fin n}

/-- A greedy independent-set lower bound on the graph formed by
internal bare edges. A maximum-weight vertex pays for itself and
its neighbours with at most twelve units. -/
private lemma closed_cost (x : Fin n) (U : Finset (Fin n)) :
    (bareCore G U x + 1) * (6 - mass G U x) ≤ 12 := by
  unfold mass
  by_cases h : 6 ≤ bareCore G U x
  · rw [if_neg (show ¬ bareCore G U x < 2 by omega),Nat.sub_eq_zero_of_le h,mul_zero]
    decide
  have le : bareCore G U x ≤ 5 := by omega
  interval_cases bareCore G U x <;> decide

theorem bare_greedy (U : Finset (Fin n)) (k : ℕ) (sub : S ⊆ U)
    (limit : ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, ¬ Bare G x y) → T.card ≤ k) :
    (∑ x ∈ S, (6 - mass G U x)) ≤ 12 * k := by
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
    obtain ⟨x,hx,hi⟩ := exists_max_image S (fun x => 6 - mass G U x) ne
    let R := insert x (S.filter (Bare G x))
    have xr : x ∈ R := mem_insert_self _ _
    have rs : R ⊆ S := insert_subset hx (filter_subset _ _)
    have sz : R.card ≤ bareCore G U x + 1 := by
      refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_le_card ?_) _)
      intro y hy
      obtain ⟨ys,b⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr b.1,sub ys⟩,b⟩
    have total : (∑ y ∈ R, (6 - mass G U y)) ≤ 12 := by
      calc
        _ ≤ ∑ _y ∈ R, (6 - mass G U x) := sum_le_sum (fun y hy => hi y (rs hy))
        _ = R.card * (6 - mass G U x) := by rw [sum_const,smul_eq_mul]
        _ ≤ _ := (Nat.mul_le_mul_right _ sz).trans (closed_cost G x U)
    have smaller : (∑ y ∈ S \ R, (6 - mass G U y)) ≤ 12*k := by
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
    have eq := sum_sdiff (f := fun y => 6 - mass G U y) rs
    omega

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
    (active G U z).card ≤ (13 - (N G z).card) * (N G z ∩ U).card := by
  have h := card_le_card (into_pool G (Subset.refl (active G U z)))
  rw [pool_card] at h
  exact h.trans (singles_cap_raw G D.fail U _ z)

lemma active_one (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 11) :
    (active G U z).card ≤ 2 := by
  rcases (active G U z).eq_empty_or_nonempty with e|⟨x,hx⟩
  · simp [e]
  have inc : active G U z ⊆ freeSet G z := by
    intro y hy
    obtain ⟨ym,h,ht,_,e⟩ := active_in G hy
    exact slot_free_local G hz (active_sub G) (fun _ h => active_clean G h) ht
      (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy,(mem_sdiff.mp ym).2⟩,e⟩)
  obtain ⟨_,h,_,_,e⟩ := active_in G hx
  have hc : c G z x = 1 := by unfold c; rw [e,card_singleton]
  have bound := free_sperner G (d := 11) D.fail hd (inc hx)
  rw [hc] at bound
  exact (card_le_card inc).trans (by simpa using bound)

lemma active_two (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 10) :
    6 * (active G U z).card ≤ 48 + ∑ x ∈ active G U z, mass G U x := by
  have lim (T : Finset (Fin n)) (ts : T ⊆ active G U z)
      (ind : ∀ x ∈ T, ∀ y ∈ T, ¬ Bare G x y) : T.card ≤ 4 := by
    have b := card_le_card (into_pool G ts)
    rw [pool_card] at b
    exact b.trans (singles_two_local G D.fail hz (ts.trans (active_sub G)) ind
      (fun _ h => active_clean G (ts h)) hd)
  have w := bare_greedy G U 4 (active_sub G) lim
  have h := sum_le_sum (s := active G U z) (f := fun _ => (6 : ℕ))
    (g := fun x => (6 - mass G U x) + mass G U x) (fun x _ => by omega)
  rw [sum_const,smul_eq_mul,sum_add_distrib] at h
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.bare_greedy
#print axioms E151Next.NearFlow.active_two
#print axioms E151Next.NearFlow.active_one
