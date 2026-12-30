import High14Upper74Rigid
import High14Upper74EveryBase
import High14Upper74EveryPressure
import High14BranchEvery12
import High14Upper74Column24
import High14Upper74Dense
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Labels E151Next.Outside.Global
namespace Every
open Retain BarePaths
variable {S V R : Finset (Fin n)} {z x y : Fin n}

/-- An independent four-set cannot leave any other arrival in the column. -/
lemma small (D : Frontier14.Data G U) (hz : z ∉ U) (hd : (N G z).card = 11)
    (sub : S ⊆ active G U z) (hx : x ∈ S)
    (xv : x ∉ V) (vs : V ⊆ S) (ind : ∀ a ∈ V, ∀ b ∈ V, ¬ Bare G a b) : V.card ≤ 3 := by
  by_contra! big
  have sv := vs.trans sub
  have su := sub.trans (Slope.active_sub G)
  have many (T : Finset (Fin n)) (ts : T ⊆ S)
      (no : ∀ a ∈ T, ∀ b ∈ T, ¬ Bare G a b) : T.card ≤ 4 := by
    have inc : T ⊆ pool G U T z := by
      intro u hu
      obtain ⟨um,h,ht,_,e⟩ := Slope.active_in G (sub (ts hu))
      exact mem_biUnion.mpr ⟨h,ht,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,(mem_sdiff.mp um).2⟩,e⟩⟩
    have p := card_le_card inc
    rw [pool_card] at p
    exact p.trans (singles_two_local14 G D.fail hz (ts.trans su) no
      (fun a ha => Slope.active_clean G (sub (ts ha))) hd)
  have some : ∃ y ∈ V, Bare G x y := by
    by_contra! ex
    have lim := many (insert x V) (insert_subset hx vs) (by
      intro a ha b hb br
      rcases mem_insert.mp ha with rfl|ua <;> rcases mem_insert.mp hb with rfl|ub
      · exact br.1.ne rfl
      · exact ex _ ub br
      · exact ex _ ua (bare_reverse G br)
      exact ind _ ua _ ub br)
    rw [card_insert_of_notMem xv] at lim
    omega
  obtain ⟨y,yv,xy⟩ := some
  let T := insert x (V.erase y)
  have xt : x ∈ T := mem_insert_self _ _
  have ts : T ⊆ S := insert_subset hx ((erase_subset _ _).trans vs)
  have it : ∀ a ∈ T, ∀ b ∈ T, ¬ Bare G a b := by
    intro a ha d hd' br
    rcases mem_insert.mp ha with rfl|hv1 <;> rcases mem_insert.mp hd' with rfl|hv2
    · exact br.1.ne rfl
    · exact (mem_erase.mp hv2).1 (unique_collision G D hz hd sv ind big (sub hx)
        (mem_of_mem_erase hv2) yv br xy)
    · exact (mem_erase.mp hv1).1 (unique_collision G D hz hd sv ind big (sub hx)
        (mem_of_mem_erase hv1) yv (bare_reverse G br) xy)
    exact ind a (mem_of_mem_erase hv1) d (mem_of_mem_erase hv2) br
  have nt : x ∉ V.erase y := fun e => xv (mem_of_mem_erase e)
  have ct : 4 ≤ T.card := by
    rw [show T = insert x (V.erase y) from rfl,card_insert_of_notMem nt,card_erase_of_mem yv]
    omega
  obtain ⟨xm,a,at',_,e⟩ := Slope.active_in G (sub hx)
  have tt := rigidity G D hz hd (ts.trans sub) it ct xt e
  have xs : x ∈ slot G T z a := mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨xt,(mem_sdiff.mp xm).2⟩,e⟩
  have un (u : Fin n) (hu : u ∈ slot G T z a) (ne : u ≠ x) : u ∈ slot G V z a := by
    obtain ⟨h,e⟩ := mem_filter.mp hu
    obtain ⟨hw,hn⟩ := mem_sdiff.mp h
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_of_mem_erase ((mem_insert.mp hw).resolve_left ne),hn⟩,e⟩
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < ((slot G T z a).erase x).card by
    rw [card_erase_of_mem xs,tt]; decide)
  have hv' := un v (mem_of_mem_erase hv) (mem_erase.mp hv).1
  have vv := rigidity G D hz hd sv ind big (mem_sdiff.mp (mem_filter.mp hv').1).1
    (mem_filter.mp hv').2
  have back : slot G V z a ⊆ (slot G T z a).erase x := by
    intro u hu
    obtain ⟨h,f⟩ := mem_filter.mp hu
    obtain ⟨uv,hn⟩ := mem_sdiff.mp h
    have uy : u ≠ y := by
      rintro rfl
      exact xy.2 a (slot_adj G xs) (slot_adj G hu)
    exact mem_erase.mpr ⟨fun eq => xv (eq ▸ uv),mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨uy,uv⟩),hn⟩,f⟩⟩
  have sz := card_le_card back
  rw [card_erase_of_mem xs,vv,tt] at sz
  omega

private lemma fee_positive (sub : S ⊆ U) (hy : y ∈ S) (b : Bare G x y) (_z : Fin n) :
    4 ≤ fee G U x := by
  have pos : 0 < bareCore G U x := card_pos.mpr
    ⟨y,mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr b.1,sub hy⟩,b⟩⟩
  unfold fee
  split_ifs <;> omega

/-- An isolated vertex costs at most twelve. If a vertex has a single
bare neighbour in the remaining set, the two together cost at most twelve. -/
private theorem peel (peelable : ∀ T ⊆ S, T.Nonempty → ∃ x ∈ T, (T.filter (Bare G x)).card ≤ 1)
    (sub : S ⊆ U) (z : Fin n) (k : ℕ) (rs : R ⊆ S)
    (limit : ∀ T ⊆ R, (∀ x ∈ T, ∀ y ∈ T, ¬ Bare G x y) → T.card ≤ k) :
    (∑ x ∈ R, (12 - fee G U x)) ≤ 16*k := by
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
    have total : (∑ y ∈ A, (12 - fee G U y)) ≤ 16 := by
      rcases (R.filter (Bare G x)).eq_empty_or_nonempty with e|⟨y,hy⟩
      · simp [A,e]; omega
      have pos := card_pos.mpr (show (R.filter (Bare G x)).Nonempty from ⟨y,hy⟩)
      obtain ⟨a,eq⟩ := card_eq_one.mp (show (R.filter (Bare G x)).card = 1 by omega)
      obtain ⟨ha,b⟩ := mem_filter.mp (show a ∈ R.filter (Bare G x) by simp [eq])
      have xfee := fee_positive G sub (rs ha) b z
      have afee := fee_positive G sub (rs hx) (bare_reverse G b) z
      unfold A
      rw [eq,sum_pair b.1.ne]
      omega
    have smaller : (∑ y ∈ R \ A, (12 - fee G U y)) ≤ 16*k := by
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
    have eq := sum_sdiff (f := fun y => 12 - fee G U y) ar
    rw [Nat.mul_succ]
    omega

private theorem weighted (D : Frontier14.Data G U) (hd : (N G z).card = 11)
    (sub : S ⊆ active G U z)
    (limit : ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, ¬ Bare G x y) → T.card ≤ 3) :
    (∑ x ∈ S, (12 - fee G U x)) ≤ 48 := by
  have core := sub.trans (active_sub G)
  by_cases peelable : ∀ T ⊆ S, T.Nonempty → ∃ x ∈ T, (T.filter (Bare G x)).card ≤ 1
  · exact peel G peelable core z 3 (Subset.refl S) limit
  push Not at peelable
  obtain ⟨T,ts,ne,big⟩ := peelable
  obtain ⟨eq,sz⟩ := dense_small G D hd sub ts ne big
  subst T
  have h := sum_le_sum (s := S) (f := fun x => 12 - fee G U x)
    (g := fun _ => (6 : ℕ)) (by
      intro x hx
      have p := big x hx
      have inc : S.filter (Bare G x) ⊆ (N G x ∩ U).filter (Bare G x) := by
        intro y hy
        obtain ⟨ys,br⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr br.1,core ys⟩,br⟩
      have high : 1 < bareCore G U x := p.trans_le (card_le_card inc)
      have pay : 4 ≤ ∑ v ∈ N G x ∩ U, short14 G U v := by
        have q := sum_le_sum (s := S.filter (Bare G x)) (f := fun _ => (2 : ℕ))
          (g := fun v => short14 G U v) (by
            intro v hv
            have row := big v (mem_filter.mp hv).1
            have core' : S.filter (Bare G v) ⊆ (N G v ∩ U).filter (Bare G v) := by
              intro y hy
              obtain ⟨ys,br⟩ := mem_filter.mp hy
              exact mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr br.1,core ys⟩,br⟩
            exact (row.trans_le (card_le_card core')).trans_le (marked_le G D (core (mem_filter.mp hv).1)))
        have le := q.trans (sum_le_sum_of_subset (inc.trans (filter_subset _ _)))
        rw [sum_const,smul_eq_mul] at le
        omega
      unfold fee
      split_ifs <;> omega)
  rw [sum_const,smul_eq_mul] at h
  omega


theorem eleven (D : Frontier14.Data G U) (hz : z ∉ U) (hd : (N G z).card = 11) :
    12 * (received G U z).card ≤ 48 + ∑ u ∈ received G U z, fee G U u := by
  by_cases few : (received G U z).card ≤ 4
  · omega
  have sub := received_sub G U z
  have w := weighted G D hd sub (by
    intro T ts clean
    by_cases rev : received G U z ⊆ T
    · have inc : T ⊆ pool G U T z := by
        intro u hu
        obtain ⟨um,h,ht,_,e⟩ := Slope.active_in G (sub (ts hu))
        exact mem_biUnion.mpr ⟨h,ht,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,(mem_sdiff.mp um).2⟩,e⟩⟩
      have p := card_le_card inc
      rw [pool_card] at p
      have limit := p.trans (singles_two_local14 G D.fail hz (ts.trans (sub.trans (Slope.active_sub G))) clean
        (fun a ha => Slope.active_clean G (sub (ts ha))) hd)
      exact False.elim (few ((card_le_card rev).trans limit))
    obtain ⟨x,hx,xn⟩ := Finset.not_subset.mp rev
    exact small G D hz hd sub hx xn ts clean)
  have h := sum_le_sum (s := received G U z) (f := fun _ => (12 : ℕ))
    (g := fun u => (12 - fee G U u) + fee G U u) (fun u _ => by omega)
  rw [sum_const,smul_eq_mul,sum_add_distrib] at h
  omega


variable {h k : Fin n}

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
      40 + ∑ u ∈ slot G (received G U z) z k, fee G U u := by
  let S := slot G (received G U z) z k
  let C := S.filter (fun u => NearFlow.bareCore G U u = 0)
  have sm : C.card ≤ 2 := fibre_clean74 G D hz hd hh kk hk full
  have le : S.card ≤ 14 - (N G z).card := slot_cap14 G D.fail (mem_inter.mp kk).1
  have pay : (∑ _u ∈ S \ C, (4 : ℕ)) ≤ ∑ u ∈ S, fee G U u := by
    calc
      _ ≤ ∑ u ∈ S \ C, fee G U u := by
        apply sum_le_sum
        intro u hu
        have nz : NearFlow.bareCore G U u ≠ 0 := fun eq =>
          (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,eq⟩)
        unfold fee
        split_ifs <;> omega
      _ ≤ _ := sum_le_sum_of_subset sdiff_subset
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset (show C ⊆ S from filter_subset _ _)] at pay
  change 12 * S.card ≤ 40 + ∑ u ∈ S, fee G U u
  omega

theorem ten_trim (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 10)
    (ht : (N G z ∩ U).card ≤ 3) :
    12 * (received G U z).card ≤ 36 * (N G z ∩ U).card + 12 +
      ∑ u ∈ received G U z, fee G U u := by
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
      36 * T.card + 12 + ∑ k ∈ T, ∑ u ∈ F k, fee G U u := by
    by_cases ex : ∃ h ∈ T, (F h).card = 4
    · obtain ⟨h,hh,full⟩ := ex

      by_cases another : ∃ j ∈ T.erase h, (F j).card = 4
      · obtain ⟨j,hj,ej⟩ := another
        have point (k : Fin n) (hk : k ∈ T) :
            12 * (F k).card ≤ 40 + ∑ u ∈ F k, fee G U u := by
          by_cases ne : k = h
          · subst k
            exact fibre_cost74 G D hz hd (mem_of_mem_erase hj) hh (mem_erase.mp hj).1 ej
          exact fibre_cost74 G D hz hd hh hk (Ne.symm ne) full
        have tot := sum_le_sum point
        rw [sum_add_distrib,sum_const,smul_eq_mul] at tot
        change T.card ≤ 3 at ht
        omega
      push Not at another
      have point (k : Fin n) (hk : k ∈ T.erase h) : 12 * (F k).card ≤ 36 := by
        have ub : (F k).card ≤ 14 - (N G z).card :=
          slot_cap14 G D.fail (mem_inter.mp (mem_of_mem_erase hk)).1
        have ne := another k hk
        omega
      have tp : 0 < T.card := card_pos.mpr ⟨h,hh⟩
      have tot := sum_le_sum (s := T.erase h) point
      rw [sum_const,smul_eq_mul,card_erase_of_mem hh] at tot
      rw [← add_sum_erase T _ hh]
      omega
    push Not at ex
    have point (k : Fin n) (hk : k ∈ T) : 12 * (F k).card ≤ 36 := by
      have ub : (F k).card ≤ 14 - (N G z).card := slot_cap14 G D.fail (mem_inter.mp hk).1
      have ne := ex k hk
      omega
    have tot := sum_le_sum (s := T) point
    rw [sum_const,smul_eq_mul] at tot
    omega
  change 12 * A.card ≤ 36 * T.card + 12 + ∑ u ∈ A, fee G U u
  rw [poolEq,card_biUnion apart,sum_biUnion apart,mul_sum]
  exact cost



open E151Next.Outside.Joint

lemma fee_le {x : Fin n} : fee G U x ≤ 6 := by unfold fee; split_ifs <;> omega

lemma capSum (U : Finset (Fin n)) (z : Fin n) :
    (∑ u ∈ received G U z, fee G U u) ≤ 6 * (received G U z).card := by
  have le := sum_le_sum (s := received G U z) (f := fee G U) (g := fun _ => 6)
    (fun _ _ => fee_le G)
  rwa [sum_const,smul_eq_mul,Nat.mul_comm _ 6] at le

lemma full_reduced (D : Frontier14.Data G U) (hz : z ∉ U) (hd : (N G z).card = 13) :
    9 * (N G z ∩ U).card ≤ 13 + spill G U z + (∑ v ∈ bareLabels G U z, bareCore G U v) + 9 * cross G U z := by
  have empty := active_empty G D hd
  have sub := card_le_card (received_sub G U z)
  have rev := Outside.full_bound G (d := 13) D.fail (U := sites G U z)
    (fun h => hz (site_core G h)) hd (S := columns G U z) sdiff_subset (discardable G U z)
  have eq : sites G U z \ N G z = sites G U z := by
    ext x
    exact mem_sdiff.trans ⟨fun h => h.1,fun h => ⟨h,site_out G h⟩⟩
  rw [eq] at rev
  have h := NearFlow.active_pressure G D.core rev
  have lc := labels_card G U z
  change (bareLabels G U z).card + NearFlow.cross G U z = _ at lc
  have sc := columns_card G U z
  have le := sum_le_sum_of_subset (f := bareCore G U)
    (show bareLabels G U z ⊆ N G z ∩ U from filter_subset _ _)
  omega

lemma full_base (D : Frontier14.Data G U) (hz : z ∉ U) (hd : (N G z).card = 13) :
    9 * (N G z ∩ U).card ≤ 13 + spill G U z + NearFlow.rough G U z + 9 * cross G U z := by
  have empty := active_empty G D hd
  have sub := card_le_card (received_sub G U z)
  have rev := Outside.full_bound G (d := 13) D.fail (U := sites G U z)
    (fun h => hz (site_core G h)) hd (S := columns G U z) sdiff_subset (discardable G U z)
  have eq : sites G U z \ N G z = sites G U z := by
    ext x
    exact mem_sdiff.trans ⟨fun h => h.1,fun h => ⟨h,site_out G h⟩⟩
  rw [eq] at rev
  have h := NearFlow.active_pressure G D.core rev
  have lc := labels_card G U z
  change (bareLabels G U z).card + NearFlow.cross G U z = _ at lc
  have sc := columns_card G U z
  have le := sum_le_sum_of_subset (f := bareCore G U)
    (show bareLabels G U z ⊆ N G z ∩ U from filter_subset _ _)
  unfold NearFlow.rough
  omega

lemma tiny (D : Frontier14.Data G U) (sm : (N G z ∩ U).card ≤ 1) :
    12 * (received G U z).card + 64 * (N G z ∩ U).card < 96 + weight G U z := by
  have cap := (card_le_card (received_sub G U z)).trans (active_cap G D z)
  have d := D.degree z
  unfold weight
  by_cases empty : (N G z ∩ U).card = 0
  · rw [empty] at cap ⊢
    omega
  rw [show (N G z ∩ U).card = 1 by omega] at cap ⊢
  omega

lemma full (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card ≤ 24)
    (hz : z ∉ U) (hd : (N G z).card = 13) (real : 2 ≤ (N G z ∩ U).card) :
    12 * (received G U z).card + 64 * (N G z ∩ U).card ≤ 96 + weight G U z := by
  have empty := active_empty G D hd
  have sub := card_le_card (received_sub G U z)
  have lc := full_base G D hz hd
  have w := Retain.walk24 G D hz hm
  have pay (v : Fin n) (hv : v ∈ N G z ∩ U) :
      10*bareCore G U v ≤ 10 + (if 2 ≤ bareCore G U v then toll G U z else 0) := by
    have vu := (mem_inter.mp hv).2
    have high := ten G D hn (by omega) vu
    have k := D.core.eight v vu
    have b := bare_gap G U v
    have e := gap_card G U v
    unfold toll
    split_ifs <;> omega
  have b := sum_le_sum pay
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at b
  change 10 * NearFlow.rough G U z ≤ (N G z ∩ U).card * 10 + levy G U z at b
  have beta := sum_le_sum (s := N G z ∩ U) (f := bareCore G U) (g := fun _ => 2) (by
    intro x hx
    have vu := (mem_inter.mp hx).2
    have hi := ten G D hn (by omega) vu
    have k := D.core.eight x vu
    have g := bare_gap G U x
    have e := gap_card G U x
    omega)
  rw [sum_const,smul_eq_mul] at beta
  change NearFlow.rough G U z ≤ (N G z ∩ U).card * 2 at beta
  unfold weight
  rw [hd]
  by_cases many : 6 ≤ (N G z ∩ U).card
  · omega
  have p := pressure G D z
  rw [hd] at p
  have q : (N G z ∩ U).card = 2 ∨ (N G z ∩ U).card = 3 ∨ (N G z ∩ U).card = 4 ∨ (N G z ∩ U).card = 5 := by omega
  by_cases low : (N G z ∩ U).card = 2
  · rw [low] at p
    omega
  have extra (v : Fin n) (hv : v ∈ N G z ∩ U) :
      12*bareCore G U v ≤ 12 + (if 2 ≤ bareCore G U v then toll G U z else 0) := by
    have vu := (mem_inter.mp hv).2
    have high := ten G D hn (by omega) vu
    have k := D.core.eight v vu
    have b := bare_gap G U v
    have e := gap_card G U v
    unfold toll
    split_ifs <;> omega
  have levyMany := sum_le_sum extra
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at levyMany
  change 12 * NearFlow.rough G U z ≤ (N G z ∩ U).card * 12 + levy G U z at levyMany
  have strong := full_reduced G D hz hd
  have fees := sum_le_sum (s := bareLabels G U z)
    (fun v hv => extra v (mem_filter.mp hv).1)
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at fees
  have f := sum_le_sum_of_subset (f := fun v => if 2 ≤ bareCore G U v then toll G U z else 0)
    (show bareLabels G U z ⊆ N G z ∩ U from filter_subset _ _)
  change _ ≤ levy G U z at f
  have lc' := labels_card G U z
  change (bareLabels G U z).card + NearFlow.cross G U z = _ at lc'
  rcases q with e | e | e | e <;> rw [e] at p <;> omega

lemma low (D : Frontier14.Data G U) (hz : z ∉ U) (hm : U.card ≤ 24)
    (hd : (N G z).card ≤ 11) :
    12 * (received G U z).card + 64 * (N G z ∩ U).card ≤ 96 + weight G U z := by
  have cap := (card_le_card (received_sub G U z)).trans (active_cap G D z)
  have w := Retain.walk24 G D hz hm
  unfold weight
  by_cases hi : (N G z).card = 11
  · have e := eleven G D hz hi
    rw [hi]
    by_cases four : (N G z ∩ U).card = 4
    · have p := pressure G D z
      rw [four,hi] at p
      by_cases mid : (received G U z).card ≤ 4 <;> omega
    by_cases sm : (N G z ∩ U).card ≤ 3 <;> omega
  by_cases mid : (N G z).card = 10
  · rw [mid]
    by_cases sm : (N G z ∩ U).card ≤ 3
    · have e := ten_trim G D hz mid sm
      omega
    omega
  have gap : 14 - (N G z).card = (13 - (N G z).card) + 1 := by omega
  rw [gap,Nat.add_mul,one_mul,Nat.mul_comm (13 - (N G z).card)] at cap
  have m := Nat.mul_le_mul_left (N G z ∩ U).card
    (show 4 ≤ 13 - (N G z).card by omega)
  by_cases sm : (N G z ∩ U).card ≤ 3 <;> omega

lemma levy_twelve (U : Finset (Fin n)) (z : Fin n) (hd : (N G z).card = 12)
    (ht : 2 ≤ (N G z ∩ U).card) :
    levy G U z = ∑ h ∈ N G z ∩ U, taxTrim (bareCore G U h) := by
  apply sum_congr rfl
  intro u _
  unfold taxTrim toll
  split_ifs <;> omega

theorem column (D : Frontier14.Data G U) (W : NearFlow.Witness22 G U)
    (hn : n = 74) (hm : U.card ≤ 24) (hz : z ∉ U) :
    12 * (received G U z).card + 64 * (N G z ∩ U).card ≤ 96 + weight G U z := by
  have h := D.degree z
  by_cases sm : (N G z ∩ U).card ≤ 1
  · exact (tiny G D sm).le
  by_cases a : (N G z).card = 13
  · exact full G D hn hm hz a (by omega)
  by_cases b : (N G z).card = 12
  · have t := every12 G D W hn hm hz b
    have more := sum_le_sum (s := received G U z)
      (f := fun u => if bareCore G U u = 0 then 0 else 4)
      (g := fee G U) (by intro u _; unfold fee; split_ifs <;> omega)
    unfold weight
    rw [b,levy_twelve G U z b (by omega)]
    omega
  exact low G D hz hm (by omega)

end Every
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.Every.column
