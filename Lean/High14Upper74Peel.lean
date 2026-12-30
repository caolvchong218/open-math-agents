import High14Upper74Dense
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Labels
namespace BarePaths
variable {z x y : Fin n} {S R : Finset (Fin n)}

private lemma fee_positive (sub : S ⊆ U) (hy : y ∈ S) (b : Bare G x y) (z : Fin n) :
    6 ≤ fee74 G U z x := by
  have pos : 0 < bareCore G U x := card_pos.mpr
    ⟨y,mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr b.1,sub hy⟩,b⟩⟩
  unfold fee74 rate74
  split_ifs <;> omega

/-- An isolated vertex costs at most twelve. If a vertex has a single
bare neighbour in the remaining set, the two together cost at most twelve. -/
private theorem peel (peelable : ∀ T ⊆ S, T.Nonempty → ∃ x ∈ T, (T.filter (Bare G x)).card ≤ 1)
    (sub : S ⊆ U) (z : Fin n) (k : ℕ) (rs : R ⊆ S)
    (limit : ∀ T ⊆ R, (∀ x ∈ T, ∀ y ∈ T, ¬ Bare G x y) → T.card ≤ k) :
    (∑ x ∈ R, (12 - fee74 G U z x)) ≤ 12*k := by
  induction k generalizing R with
  | zero =>
    rcases R.eq_empty_or_nonempty with e|⟨x,hx⟩
    · simp [e]
    have h := limit {x} (singleton_subset_iff.mpr hx) (by
      intro u hu v hv b
      exact b.1.ne ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm))
    simp at h
  | succ k ih =>
    rcases R.eq_empty_or_nonempty with e|ne
    · simp [e]
    obtain ⟨x,hx,hi⟩ := peelable R rs ne
    let A := insert x (R.filter (Bare G x))
    have xr : x ∈ A := mem_insert_self _ _
    have ar : A ⊆ R := insert_subset hx (filter_subset _ _)
    have total : (∑ y ∈ A, (12 - fee74 G U z y)) ≤ 12 := by
      rcases (R.filter (Bare G x)).eq_empty_or_nonempty with e|⟨y,hy⟩
      · simp [A,e]
      have pos := card_pos.mpr (show (R.filter (Bare G x)).Nonempty from ⟨y,hy⟩)
      obtain ⟨a,eq⟩ := card_eq_one.mp (show (R.filter (Bare G x)).card = 1 by omega)
      obtain ⟨ha,b⟩ := mem_filter.mp (show a ∈ R.filter (Bare G x) by simp [eq])
      have xfee := fee_positive G sub (rs ha) b z
      have afee := fee_positive G sub (rs hx) (bare_reverse G b) z
      unfold A
      rw [eq,sum_pair b.1.ne]
      omega
    have smaller : (∑ y ∈ R \ A, (12 - fee74 G U z y)) ≤ 12*k := by
      apply ih (sdiff_subset.trans rs)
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
    have eq := sum_sdiff (f := fun y => 12 - fee74 G U z y) ar
    rw [Nat.mul_succ]
    omega

private theorem weighted (D : Frontier14.Data G U) (hd : (N G z).card = 11)
    (sub : S ⊆ active G U z)
    (limit : ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, ¬ Bare G x y) → T.card ≤ 4) :
    (∑ x ∈ S, (12 - fee74 G U z x)) ≤ 48 := by
  have core := sub.trans (active_sub G)
  by_cases peelable : ∀ T ⊆ S, T.Nonempty → ∃ x ∈ T, (T.filter (Bare G x)).card ≤ 1
  · exact peel G peelable core z 4 (Subset.refl S) limit
  push Not at peelable
  obtain ⟨T,ts,ne,big⟩ := peelable
  obtain ⟨eq,sz⟩ := dense_small G D hd sub ts ne big
  subst T
  have h := sum_le_sum (s := S) (f := fun x => 12 - fee74 G U z x)
    (g := fun _ => (6 : ℕ)) (by
      intro x hx
      have p := big x hx
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (S.filter (Bare G x)).card by omega)
      have fee := fee_positive G core (mem_filter.mp hy).1 (mem_filter.mp hy).2 z
      omega)
  rw [sum_const,smul_eq_mul] at h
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



theorem eleven (D : Frontier14.Data G U) (hd : (N G z).card = 11) :
    12 * (received G U z).card ≤ 48 + ∑ u ∈ received G U z, fee74 G U z u := by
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
  have w := weighted G D hd sub (fun T ht => lim T (ht.trans sub))
  have h := sum_le_sum (s := received G U z) (f := fun _ => (12 : ℕ))
    (g := fun u => (12 - fee74 G U z u) + fee74 G U z u) (fun u _ => by omega)
  rw [sum_const,smul_eq_mul,sum_add_distrib] at h
  omega

end BarePaths
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.BarePaths.eleven
