import High14Upper74Flat
import High14Upper74Dense
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Labels E151Next.Outside.Global E151Next.Outside.Joint
namespace Flat
open BarePaths
variable {z x y h k : Fin n} {S R : Finset (Fin n)}

private lemma fee_positive (sub : S ⊆ U) (hy : y ∈ S) (b : Bare G x y) (_z : Fin n) :
    6 ≤ feeFlat G U x := by
  have pos : 0 < bareCore G U x := card_pos.mpr
    ⟨y,mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr b.1,sub hy⟩,b⟩⟩
  unfold feeFlat
  split_ifs <;> omega

/-- An isolated vertex costs at most twelve. If a vertex has a single
bare neighbour in the remaining set, the two together cost at most twelve. -/
private theorem peel (peelable : ∀ T ⊆ S, T.Nonempty → ∃ x ∈ T, (T.filter (Bare G x)).card ≤ 1)
    (sub : S ⊆ U) (z : Fin n) (k : ℕ) (rs : R ⊆ S)
    (limit : ∀ T ⊆ R, (∀ x ∈ T, ∀ y ∈ T, ¬ Bare G x y) → T.card ≤ k) :
    (∑ x ∈ R, (12 - feeFlat G U x)) ≤ 12*k := by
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
    have total : (∑ y ∈ A, (12 - feeFlat G U y)) ≤ 12 := by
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
    have smaller : (∑ y ∈ R \ A, (12 - feeFlat G U y)) ≤ 12*k := by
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
    have eq := sum_sdiff (f := fun y => 12 - feeFlat G U y) ar
    rw [Nat.mul_succ]
    omega

private theorem weighted (D : Frontier14.Data G U) (hd : (N G z).card = 11)
    (sub : S ⊆ active G U z)
    (limit : ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, ¬ Bare G x y) → T.card ≤ 4) :
    (∑ x ∈ S, (12 - feeFlat G U x)) ≤ 48 := by
  have core := sub.trans (active_sub G)
  by_cases peelable : ∀ T ⊆ S, T.Nonempty → ∃ x ∈ T, (T.filter (Bare G x)).card ≤ 1
  · exact peel G peelable core z 4 (Subset.refl S) limit
  push Not at peelable
  obtain ⟨T,ts,ne,big⟩ := peelable
  obtain ⟨eq,sz⟩ := dense_small G D hd sub ts ne big
  subst T
  have h := sum_le_sum (s := S) (f := fun x => 12 - feeFlat G U x)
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
    12 * (received G U z).card ≤ 48 + ∑ u ∈ received G U z, feeFlat G U u := by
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
    (g := fun u => (12 - feeFlat G U u) + feeFlat G U u) (fun u _ => by omega)
  rw [sum_const,smul_eq_mul,sum_add_distrib] at h
  omega

private lemma no_core_bare74 {x y : Fin n} (zero : NearFlow.bareCore G U x = 0) (hy : y ∈ U) :
    ¬ Bare G x y := by
  intro b
  have hp : 0 < NearFlow.bareCore G U x :=
    card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr b.1,hy⟩,b⟩⟩
  omega

/-- If one fibre has size four, at most two vertices in any other
fibre can have zero internal bare degree. -/
private lemma fibre_clean74 (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 10)
    (hh : h ∈ N G z ∩ U) (kk : k ∈ N G z ∩ U) (hk : h ≠ k)
    (full : (slot G (received G U z) z h).card = 4) :
    ((slot G (received G U z) z k).filter (fun u => NearFlow.bareCore G U u = 0)).card ≤ 2 := by
  let A := received G U z
  let B := slot G A z h
  let C := (slot G A z k).filter (fun u => NearFlow.bareCore G U u = 0)
  let V := B ∪ C
  have va : V ⊆ A := by
    intro x hx
    rcases mem_union.mp hx with hb|hc
    · exact (mem_sdiff.mp (mem_filter.mp hb).1).1
    exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hc).1).1).1
  have vu : V ⊆ U := va.trans ((recv_sub_near G).trans (NearFlow.active_sub G))
  have no : ∀ x ∈ V, ∀ y ∈ V, ¬ Bare G x y := by
    intro x xv y yv b
    rcases mem_union.mp xv with xb|xc
    · rcases mem_union.mp yv with yb|yc
      · exact b.2 h (slot_adj G xb) (slot_adj G yb)
      exact no_core_bare74 G (mem_filter.mp yc).2 (vu xv) (bare_reverse G b)
    exact no_core_bare74 G (mem_filter.mp xc).2 (vu yv) b
  have data : Three14 G U V z := ⟨D.fail,hz,vu,no,fun _ m => NearFlow.active_clean G (recv_sub_near G (va m)),hd⟩
  have fs : B ⊆ slot G V z h := by
    intro x xb
    obtain ⟨xm,e⟩ := mem_filter.mp xb
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ xb,(mem_sdiff.mp xm).2⟩,e⟩
  have ge := card_le_card fs
  have le := slot_cap14 G (V := V) D.fail (mem_inter.mp hh).1
  change B.card = 4 at full
  have eq : (slot G V z h).card = 4 := by omega
  have cs : C ⊆ slot G V z k := by
    intro x xc
    obtain ⟨xm,e⟩ := mem_filter.mp (mem_filter.mp xc).1
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_right _ xc,(mem_sdiff.mp xm).2⟩,e⟩
  exact (card_le_card cs).trans (four_three14 G data hh kk hk eq)

private lemma fibre_cost74 (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 10)
    (hh : h ∈ N G z ∩ U) (kk : k ∈ N G z ∩ U) (hk : h ≠ k)
    (full : (slot G (received G U z) z h).card = 4) :
    12 * (slot G (received G U z) z k).card ≤
      36 + ∑ u ∈ slot G (received G U z) z k, feeFlat G U u := by
  let S := slot G (received G U z) z k
  let C := S.filter (fun u => NearFlow.bareCore G U u = 0)
  have sm : C.card ≤ 2 := fibre_clean74 G D hz hd hh kk hk full
  have le : S.card ≤ 14 - (N G z).card := slot_cap14 G D.fail (mem_inter.mp kk).1
  have pay : (∑ _u ∈ S \ C, (6 : ℕ)) ≤ ∑ u ∈ S, feeFlat G U u := by
    calc
      _ ≤ ∑ u ∈ S \ C, feeFlat G U u := by
        apply sum_le_sum
        intro u hu
        have nz : NearFlow.bareCore G U u ≠ 0 := fun eq =>
          (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,eq⟩)
        unfold feeFlat
        split_ifs <;> omega
      _ ≤ _ := sum_le_sum_of_subset sdiff_subset
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset (show C ⊆ S from filter_subset _ _)] at pay
  change 12 * S.card ≤ 36 + ∑ u ∈ S, feeFlat G U u
  omega

theorem three_flat (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 10) :
    12 * (received G U z).card ≤ 36 * (N G z ∩ U).card + 12 +
      ∑ u ∈ received G U z, feeFlat G U u := by
  let T := N G z ∩ U
  let A := received G U z
  let F := slot G A z
  have poolEq : A = T.biUnion F := by
    apply Subset.antisymm (NearFlow.into_pool G (recv_sub_near G))
    intro u hu
    obtain ⟨k,_,uk⟩ := mem_biUnion.mp hu
    exact (mem_sdiff.mp (mem_filter.mp uk).1).1
  have apart : (T : Set (Fin n)).PairwiseDisjoint F := by
    intro h _ k _ hk
    exact slots_apart G A z hk
  have cost : (∑ k ∈ T, 12 * (F k).card) ≤
      36 * T.card + 12 + ∑ k ∈ T, ∑ u ∈ F k, feeFlat G U u := by
    by_cases ex : ∃ h ∈ T, (F h).card = 4
    · obtain ⟨h,hh,full⟩ := ex
      have point (k : Fin n) (hk : k ∈ T.erase h) :
          12 * (F k).card ≤ 36 + ∑ u ∈ F k, feeFlat G U u :=
        fibre_cost74 G D hz hd hh (mem_of_mem_erase hk) (mem_erase.mp hk).1.symm full
      have tp : 0 < T.card := card_pos.mpr ⟨h,hh⟩
      have tot := sum_le_sum (s := T.erase h) point
      rw [sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem hh] at tot
      rw [← add_sum_erase T _ hh,← add_sum_erase T (fun k => ∑ u ∈ F k, feeFlat G U u) hh]
      omega
    push Not at ex
    have point (k : Fin n) (hk : k ∈ T) : 12 * (F k).card ≤ 36 := by
      have ub : (F k).card ≤ 14 - (N G z).card := slot_cap14 G D.fail (mem_inter.mp hk).1
      have ne := ex k hk
      omega
    have tot := sum_le_sum (s := T) point
    rw [sum_const,smul_eq_mul] at tot
    omega
  change 12 * A.card ≤ 36 * T.card + 12 + ∑ u ∈ A, feeFlat G U u
  rw [poolEq,card_biUnion apart,sum_biUnion apart,mul_sum]
  exact cost



end Flat
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.Flat.eleven
#print axioms E151Next.Frontier14.Slope.Flat.three_flat
