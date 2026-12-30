import High14Upper74Defs

namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

open E151Next.Outside.Labels

variable {z : Fin n} {S : Finset (Fin n)}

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


private lemma closed74 (b : ℕ) : (b + 1) * (10 - rate74 b) ≤ 12 := by
  by_cases hi : 3 < b
  · simp [rate74,show b ≠ 0 by omega,show ¬ b ≤ 2 by omega,show b ≠ 3 by omega]
  have small : b ≤ 3 := by omega
  interval_cases b <;> decide

lemma greedy74 (D : Frontier14.Data G U) (hd : (N G z).card = 11) :
    10 * (received G U z).card ≤ 48 + ∑ u ∈ received G U z, fee74 G U z u := by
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
  have sub := received_sub G U z
  have w := bare_greedy_price G (fun b => 10 - rate74 b) 12 closed74 U 4
    (sub.trans (active_sub G)) (fun T ht => lim T (ht.trans sub))
  have h := sum_le_sum (s := received G U z) (f := fun _ => (10 : ℕ))
    (g := fun u => (10 - rate74 (bareCore G U u)) + fee74 G U z u) (fun u _ => by
      unfold fee74
      omega)
  rw [sum_const,smul_eq_mul,sum_add_distrib] at h
  omega

noncomputable def hotStarts (U : Finset (Fin n)) (u : Fin n) :=
  (sends G U u).filter (fun z => bareCore G U u = 0 ∧ hot22 G U z u)

noncomputable def perSource (U : Finset (Fin n)) (u : Fin n) :=
  (sends G U u).card * rate74 (bareCore G U u) + 2 * (hotStarts G U u).card

lemma fee_flip (U : Finset (Fin n)) :
    (∑ z, ∑ u ∈ received G U z, fee74 G U z u) = ∑ u ∈ U, perSource G U u := by
  have eq (z : Fin n) :
      (∑ u ∈ received G U z, fee74 G U z u) =
      ∑ u ∈ U, if u ∈ received G U z then fee74 G U z u else 0 := by
    have le : U.filter (fun u => u ∈ received G U z) = received G U z := by
      ext u
      exact mem_filter.trans ⟨fun p => p.2,fun h =>
        ⟨active_sub G (received_sub G U z h),h⟩⟩
    rw [← sum_filter,le]
  rw [sum_congr rfl (fun z _ => eq z),sum_comm]
  apply sum_congr rfl
  intro u _
  rw [← sum_filter]
  unfold fee74 perSource hotStarts sends
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,Nat.mul_comm 2]

lemma send_cap74 (D : Frontier14.Data G U) (u : Fin n) :
    (sends G U u).card ≤ (links G U u).card * (14 - (N G u).card) := by
  refine le_trans (card_le_card ?_) (starts_le G D u)
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _,received_sub G U z (mem_filter.mp hz).2⟩

def Hubs74 (U : Finset (Fin n)) : Prop :=
  ∀ u ∈ U, (links G U u).card = 8 →
    (hotStarts G U u).card ≤ 2 * (14 - (N G u).card)

theorem hubs74 (D : Frontier14.Data G U) (E : SimpleGraph (Fin n))
    (sub : E ≤ G) (no : ¬ HasHit E) (minimal : ∀ F, F < E → HasHit F)
    (inside : ∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ links G U u) :
    Hubs74 G U := by
  intro u hu h8
  let A := (links G U u).filter fun h => 4 ≤ (Press22.spokes G U u h).card
  have small : A.card ≤ 2 :=
    Press22.two_hubs E G sub no minimal inside hu h8 (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
  have inc : hotStarts G U u ⊆ A.biUnion (slot G univ u) := by
    intro z hz
    obtain ⟨zo,_,h,hl,eq,four⟩ := mem_filter.mp hz
    have act := received_sub G U z (mem_filter.mp zo).2
    have un := (mem_sdiff.mp (mem_filter.mp act).1).2
    have zn : z ∉ N G u := fun h => un ((memN G).mpr ((memN G).mp h).symm)
    have rev : (N G u).filter (G.Adj z) = (N G z).filter (G.Adj u) := by
      ext x
      simp only [mem_filter,memN,and_comm]
    exact mem_biUnion.mpr ⟨h,mem_filter.mpr ⟨hl,four⟩,
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,zn⟩,rev.trans eq⟩⟩
  refine ((card_le_card inc).trans card_biUnion_le).trans ?_
  calc
    _ ≤ ∑ _h ∈ A, (14 - (N G u).card) :=
      sum_le_sum fun _ hh => slot_cap14 G D.fail (links_sub G U u (mem_filter.mp hh).1)
    _ = A.card * (14 - (N G u).card) := by rw [sum_const,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ small

end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.greedy74
#print axioms E151Next.Frontier14.Slope.hubs74
