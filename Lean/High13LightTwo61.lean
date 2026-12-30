import High13Light61
import High13Unique61

namespace E151Next.NearFlow

open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U S : Finset (Fin n)} {z : Fin n}

theorem bare_greedy_price_light (price budget : ℕ) 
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



private lemma two_touches61 (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 10)
    (sub : S ⊆ active G U z) (no : Clean61 G S) (sz : S.card = 4)
    {x : Fin n} (xa : x ∈ active G U z) (xs : x ∉ S) :
    2 ≤ (S.filter (Bare G x)).card := by
  by_contra! few
  obtain ⟨a,as',cut⟩ : ∃ a ∈ S, ∀ b ∈ S.erase a, ¬ Bare G x b := by
    by_cases ex : ∃ a ∈ S, Bare G x a
    · obtain ⟨a,am,ax⟩ := ex
      refine ⟨a,am,?_⟩
      intro b bm bx
      exact (mem_erase.mp bm).1 (card_le_one.mp (by omega : (S.filter (Bare G x)).card ≤ 1)
        _ (mem_filter.mpr ⟨mem_of_mem_erase bm,bx⟩) _ (mem_filter.mpr ⟨am,ax⟩))
    obtain ⟨a,am⟩ := card_pos.mp (by omega : 0 < S.card)
    exact ⟨a,am,fun b bm bx => ex ⟨b,mem_of_mem_erase bm,bx⟩⟩
  have ts : S.erase a ⊆ active G U z := (erase_subset _ _).trans sub
  have sz' : (S.erase a).card = 3 := by rw [card_erase_of_mem as',sz]
  have no' : Clean61 G (S.erase a) := fun b bm c cm =>
    no b (mem_of_mem_erase bm) c (mem_of_mem_erase cm)
  have ss : ({a,x} : Finset (Fin n)) ⊆ active G U z :=
    insert_subset (sub as') (singleton_subset_iff.mpr xa)
  have cap := unique_ext61 G D hz hd ts sz' no' ss (by
    intro y hy h
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact (mem_erase.mp h).1 rfl
    exact xs (mem_of_mem_erase h)) (by
    intro y hy b bm
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact no _ as' _ (mem_of_mem_erase bm)
    exact cut _ bm)
  have ax : a ≠ x := fun e => xs (e ▸ as')
  simp [ax] at cap

lemma four_light61 (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 10)
    (sub : S ⊆ active G U z) (no : Clean61 G S) (sz : S.card = 4)
    (low : ∀ x ∈ S, bareCore G U x ≤ 3) :
    4 * (active G U z).card ≤ 16 + ∑ u ∈ active G U z, light61 G U u := by
  let B := active G U z \ S
  have point (x : Fin n) (xb : x ∈ B) :
      4 ≤ light61 G U x + (S.filter (Bare G x)).card := by
    obtain ⟨xa,xs⟩ := mem_sdiff.mp xb
    have pair := two_touches61 G D hz hd sub no sz xa xs
    have ge : (S.filter (Bare G x)).card ≤ bareCore G U x := by
      apply card_le_card
      intro y hy
      obtain ⟨ys,xy⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr xy.1,active_sub G (sub ys)⟩,xy⟩
    have := (light_bounds61 G U x).1
    omega
  have flip : (∑ x ∈ B, (S.filter (Bare G x)).card) =
      ∑ y ∈ S, (B.filter (Bare G y)).card := by
    simp only [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro x _
    have eq : Bare G x y ↔ Bare G y x := ⟨bare_reverse G,bare_reverse G⟩
    simp only [eq]
  have charge (y : Fin n) (ys : y ∈ S) :
      (B.filter (Bare G y)).card ≤ light61 G U y := by
    apply le_trans (b := bareCore G U y)
    · apply card_le_card
      intro x hx
      obtain ⟨xb,yx⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr yx.1,
        active_sub G (mem_sdiff.mp xb).1⟩,yx⟩
    have := (light_bounds61 G U y).1
    have := low y ys
    omega
  have h := sum_le_sum point
  rw [sum_const,smul_eq_mul,sum_add_distrib,flip] at h
  have b := sum_le_sum charge
  have c : B.card = (active G U z).card - S.card := card_sdiff_of_subset sub
  have e : (∑ x ∈ B, light61 G U x) + (∑ x ∈ S, light61 G U x) =
      ∑ x ∈ active G U z, light61 G U x := sum_sdiff sub
  omega

/-- The coefficient for a single incident bare edge drops from two
to one. If four independent low-degree rows exist, any remaining
row is forced to touch their set in at least two places. -/
theorem active_two_light61 (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 10) :
    4 * (active G U z).card ≤ 18 + ∑ u ∈ active G U z, light61 G U u := by
  let A := active G U z
  let L := A.filter (fun x => bareCore G U x ≤ 3)
  by_cases ex : ∃ S ⊆ L, Clean61 G S ∧ S.card = 4
  · obtain ⟨S,sub,no,sz⟩ := ex
    have a := four_light61 G D hz hd (sub.trans (filter_subset _ _)) no sz
      (fun _ h => (mem_filter.mp (sub h)).2)
    omega
  have lim (T : Finset (Fin n)) (tl : T ⊆ L) (ind : Clean61 G T) : T.card ≤ 3 := by
    by_contra! big
    obtain ⟨S,st,sz⟩ := exists_subset_card_eq (show 4 ≤ T.card by omega)
    exact ex ⟨S,st.trans tl,fun x hx y hy => ind x (st hx) y (st hy),sz⟩
  have w := bare_greedy_price_light G 4 6 (by
    intro b
    by_cases lb : 4 ≤ b
    · rw [Nat.sub_eq_zero_of_le lb,mul_zero]; decide
    have ub : b ≤ 3 := by omega
    interval_cases b <;> decide) U 3 (show L ⊆ U from (filter_subset _ _).trans (active_sub G)) lim
  have eq : (∑ x ∈ A, (4 - bareCore G U x)) = ∑ x ∈ L, (4 - bareCore G U x) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro x xa xl
    have hi : ¬ bareCore G U x ≤ 3 := fun e => xl (mem_filter.mpr ⟨xa,e⟩)
    omega
  have h := sum_le_sum (s := A) (f := fun _ => (4 : ℕ))
    (g := fun x => (4 - bareCore G U x) + light61 G U x) (fun x _ => by
      have := (light_bounds61 G U x).1
      omega)
  rw [sum_const,smul_eq_mul,sum_add_distrib,eq] at h
  change 4 * A.card ≤ 18 + ∑ u ∈ A, light61 G U u
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.active_two_light61
