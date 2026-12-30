import High13ActiveGreedy
import High13SwapThree
import High13Swap61Defs

namespace E151Next.NearFlow

open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U S : Finset (Fin n)} {z : Fin n}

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


private lemma active_price (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 10)
    (price budget : ℕ) (price_le : price ≤ 4) (charge : ∀ b : ℕ, (b+1)*(price-b) ≤ budget) :
    price * (active G U z).card ≤ budget * 4 + ∑ x ∈ active G U z, alpha61 G U x := by
  have lim (T : Finset (Fin n)) (ts : T ⊆ active G U z)
      (ind : ∀ x ∈ T, ∀ y ∈ T, ¬ Bare G x y) : T.card ≤ 4 := by
    have b := card_le_card (into_pool G ts)
    rw [pool_card] at b
    exact b.trans (singles_two_local G D.fail hz (ts.trans (active_sub G)) ind
      (fun _ h => active_clean G (ts h)) hd)
  have w := bare_greedy_price G price budget charge U 4 (active_sub G) lim
  have h := sum_le_sum (s := active G U z) (f := fun _ => price)
    (g := fun x => (price - bareCore G U x) + alpha61 G U x) (fun x _ => by
      unfold alpha61
      split_ifs <;> omega)
  rw [sum_const,smul_eq_mul,sum_add_distrib,Nat.mul_comm _ price] at h
  exact h.trans (Nat.add_le_add_right w _)

theorem active_two61 (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 10) :
    4 * (active G U z).card ≤ 4 * (N G z ∩ U).card + 12 +
      ∑ u ∈ active G U z, alpha61 G U u := by
  have h := active_price G D hz hd 4 6 (by decide) (by
    intro b
    by_cases lb : 4 ≤ b
    · rw [Nat.sub_eq_zero_of_le lb,mul_zero]; decide
    have ub : b ≤ 3 := by omega
    interval_cases b <;> decide)
  have h' := active_price G D hz hd 2 2 (by decide) (by
    intro b
    by_cases lb : 2 ≤ b
    · rw [Nat.sub_eq_zero_of_le lb,mul_zero]; decide
    have ub : b ≤ 1 := by omega
    interval_cases b <;> decide)
  have cap := active_cap G D z
  rw [hd] at cap
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.active_two61
