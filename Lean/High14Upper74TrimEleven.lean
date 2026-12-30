import High14Upper74Rigid
import High14Upper74Trim
import High14Upper74Dense
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Labels E151Next.Outside.Global
namespace Trim
open Retain BarePaths
variable {S V R : Finset (Fin n)} {z x y : Fin n}

/-- An independent four-set cannot leave any other arrival in the column. -/
private lemma small (D : Frontier14.Data G U) (hz : z ∉ U) (hd : (N G z).card = 11)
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

private lemma fee_positive (sub : S ⊆ U) (hy : y ∈ S) (b : Bare G x y) (z : Fin n) :
    4 ≤ feeTrim G U z x := by
  have pos : 0 < bareCore G U x := card_pos.mpr
    ⟨y,mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr b.1,sub hy⟩,b⟩⟩
  unfold feeTrim
  split_ifs <;> omega

/-- An isolated vertex costs at most twelve. If a vertex has a single
bare neighbour in the remaining set, the two together cost at most twelve. -/
private theorem peel (peelable : ∀ T ⊆ S, T.Nonempty → ∃ x ∈ T, (T.filter (Bare G x)).card ≤ 1)
    (sub : S ⊆ U) (z : Fin n) (k : ℕ) (rs : R ⊆ S)
    (limit : ∀ T ⊆ R, (∀ x ∈ T, ∀ y ∈ T, ¬ Bare G x y) → T.card ≤ k) :
    (∑ x ∈ R, (12 - feeTrim G U z x)) ≤ 16*k := by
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
    have total : (∑ y ∈ A, (12 - feeTrim G U z y)) ≤ 16 := by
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
    have smaller : (∑ y ∈ R \ A, (12 - feeTrim G U z y)) ≤ 16*k := by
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
    have eq := sum_sdiff (f := fun y => 12 - feeTrim G U z y) ar
    rw [Nat.mul_succ]
    omega

private theorem weighted (D : Frontier14.Data G U) (hd : (N G z).card = 11)
    (sub : S ⊆ active G U z)
    (limit : ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, ¬ Bare G x y) → T.card ≤ 3) :
    (∑ x ∈ S, (12 - feeTrim G U z x)) ≤ 48 := by
  have core := sub.trans (active_sub G)
  by_cases peelable : ∀ T ⊆ S, T.Nonempty → ∃ x ∈ T, (T.filter (Bare G x)).card ≤ 1
  · exact peel G peelable core z 3 (Subset.refl S) limit
  push Not at peelable
  obtain ⟨T,ts,ne,big⟩ := peelable
  obtain ⟨eq,sz⟩ := dense_small G D hd sub ts ne big
  subst T
  have h := sum_le_sum (s := S) (f := fun x => 12 - feeTrim G U z x)
    (g := fun _ => (6 : ℕ)) (by
      intro x hx
      have p := big x hx
      have inc : S.filter (Bare G x) ⊆ (N G x ∩ U).filter (Bare G x) := by
        intro y hy
        obtain ⟨ys,br⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr br.1,core ys⟩,br⟩
      have high : 1 < bareCore G U x := p.trans_le (card_le_card inc)
      unfold feeTrim
      split_ifs <;> omega)
  rw [sum_const,smul_eq_mul] at h
  omega


theorem eleven (D : Frontier14.Data G U) (hz : z ∉ U) (hd : (N G z).card = 11) :
    12 * (received G U z).card ≤ 48 + ∑ u ∈ received G U z, feeTrim G U z u := by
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
    (g := fun u => (12 - feeTrim G U z u) + feeTrim G U z u) (fun u _ => by omega)
  rw [sum_const,smul_eq_mul,sum_add_distrib] at h
  omega

end Trim
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.Trim.eleven
