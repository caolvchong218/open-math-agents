import High14LowerWalk
import High13Nineteen
namespace E151Next.Frontier14
open E151Bounded SimpleGraph Finset HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.Outside.Counting E151Next.Outside.Joint E151Next.Outside.Labels
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {A B U : Finset (Fin n)}

private lemma one (x : Fin n) : Safe G {x} := by
  intro q hq sq
  have h := card_le_card sq
  rw [card_singleton] at h
  have := hq.2
  omega

private lemma step {k m p : ℕ} (ind : Ramsey G k m)
    (arith : ∀ A : Finset (Fin n), p ≤ A.card →
      (∀ x ∈ A, (N G x ∩ A).card ≤ k) →
      ∃ x ∈ A, m + (N G x ∩ A).card < A.card) : Ramsey G (k+1) p := by
  intro A size
  by_cases hi : ∃ x ∈ A, k + 1 ≤ (N G x ∩ A).card
  · obtain ⟨x,_,hx⟩ := hi
    exact ⟨_,inter_subset_right,hx,neighbourhood G inter_subset_left⟩
  push Not at hi
  obtain ⟨x,hx,lt⟩ := arith A size (fun v hv => Nat.le_of_lt_succ (hi v hv))
  let S := (A \ N G x).erase x
  have big : m ≤ S.card := by
    have part := card_sdiff_add_card_inter A (N G x)
    rw [inter_comm] at part
    unfold S
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨hx,fun h => ((memN G).mp h).ne rfl⟩)]
    omega
  obtain ⟨T,sub,sz,safe⟩ := ind S big
  have xn : x ∉ T := fun h => (mem_erase.mp (sub h)).1 rfl
  refine ⟨{x} ∪ T,union_subset (singleton_subset_iff.mpr hx)
    (sub.trans (erase_subset _ _ |>.trans sdiff_subset)),?_,join G (one G x) safe ?_⟩
  · rw [singleton_union,card_insert_of_notMem xn]
    omega
  intro a ha b hb ab
  obtain rfl : a = x := mem_singleton.mp ha
  exact (mem_sdiff.mp (mem_of_mem_erase (sub hb))).2 ((memN G).mpr ab)

private lemma sum_even (A : Finset (Fin n)) :
    ∃ m : ℕ, (∑ x ∈ A, (N G x ∩ A).card) = 2*m := by
  let D : SimpleGraph (Fin n) := {
    Adj := fun x y => x ∈ A ∧ y ∈ A ∧ G.Adj x y
    symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
    loopless := ⟨fun _ h => h.2.2.ne rfl⟩ }
  have e (x : Fin n) (hx : x ∈ A) : (N G x ∩ A).card = D.degree x := by
    rw [← D.card_neighborFinset_eq_degree]
    congr 1
    ext y
    simp [D,hx,memN,and_comm]
  refine ⟨D.edgeFinset.card,?_⟩
  rw [sum_congr rfl e,← D.sum_degrees_eq_twice_card_edges]
  apply sum_subset (subset_univ _)
  intro x _ hx
  rw [← D.card_neighborFinset_eq_degree]
  apply card_eq_zero.mpr
  ext y
  simp [D,hx]

theorem ramsey_six : Ramsey G 6 19 := by
  apply step G (ramsey_five G)
  intro A h le
  by_contra! none
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  have size : A.card  = 19 := by
    have := none x hx
    have := le x hx
    omega
  have eq (v : Fin n) (hv : v ∈ A) : (N G v ∩ A).card = 5 := by
    have := none v hv
    have := le v hv
    omega
  obtain ⟨m,hm⟩ := sum_even G A
  rw [sum_congr rfl eq,sum_const,smul_eq_mul,size] at hm
  omega

noncomputable def burden14 (U A : Finset (Fin n)) :=
  (∑ x ∈ A, short14 G U x) + ∑ z ∈ Uᶜ, repeats G A z

theorem clear_small14 {k m : ℕ} (bad : ¬ G.cliqueTransversalNumber ≤ n - 14)
    (ar : Ramsey G k m) (sub : A ⊆ U) (safe : Safe G A)
    (size : 14 ≤ A.card+k) : (clearSet G U A).card < m := by
  by_contra! large
  obtain ⟨T,st,ts,ht⟩ := ar _ large
  have dis : Disjoint A T :=
    disjoint_left.mpr fun x hx tx => mem_compl.mp (mem_filter.mp (st tx)).1 (sub hx)
  have total : 13 + 1 ≤ (A ∪ T).card := by
    rw [card_union_of_disjoint dis]
    omega
  obtain ⟨q,hq,sq⟩ := large_set G (d := 13) bad _ total
  exact join G safe ht (fun a ha _ hb => (mem_filter.mp (st hb)).2 a ha) q hq sq

lemma burden14_identity (deg : ∀ x, (N G x).card ≤ 13) (K : CoreData G U)
    (sub : A ⊆ U) :
    n + burden14 G U A = 5*A.card + U.card + (clearSet G U A).card := by
  have rows := sum_congr (s₁ := A) rfl (fun _ hx => outside_five G deg K (sub hx))
  rw [sum_add_distrib,sum_const,smul_eq_mul,edge_sum] at rows
  have col (z : Fin n) (hz : z ∈ Uᶜ) :
      1 + repeats G A z =
        (N G z ∩ A).card + if ∀ x ∈ A, ¬ G.Adj x z then 1 else 0 := by
    unfold repeats
    split
    next none =>
      have h : N G z ∩ A = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨zn,ha⟩ := mem_inter.mp hx
        exact none x ha ((memN G).mp zn).symm
      simp [h]
    next hit =>
      push Not at hit
      obtain ⟨x,hx,xz⟩ := hit
      have pos : 0 < (N G z ∩ A).card :=
        card_pos.mpr ⟨x,mem_inter.mpr ⟨(memN G).mpr xz.symm,hx⟩⟩
      omega
  have cols := sum_congr (s₁ := Uᶜ) rfl col
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_add_distrib,← card_filter] at cols
  rw [card_compl,Fintype.card_fin] at cols
  have sz := card_le_univ U
  rw [Fintype.card_fin] at sz
  unfold burden14 clearSet
  omega


lemma eight_cost14 (D : Frontier14.Data G U) {u : Fin n} (hu : u ∈ U)
    (sub : A ⊆ N G u ∩ U) (few : A.card ≤ 8) :
    n + ∑ x ∈ A, short14 G U x ≤ U.card + 58 := by
  let S := N G u ∩ U
  obtain ⟨T,ts,sz⟩ := exists_subset_card_eq (show 8 - A.card ≤ (S \ A).card by
    rw [card_sdiff_of_subset sub]
    have lo := inner_eight G D.core hu
    omega)
  have dis : Disjoint A T := disjoint_left.mpr fun _ a t => (mem_sdiff.mp (ts t)).2 a
  have size : (A ∪ T).card = 8 := by rw [card_union_of_disjoint dis,sz]; omega
  have su : A ∪ T ⊆ N G u ∩ U := union_subset sub (ts.trans sdiff_subset)
  have safe : Safe G (A ∪ T) := neighbourhood G (su.trans inter_subset_left)
  have lo := clear_small14 G D.fail (ramsey_six G) (su.trans inter_subset_right) safe (by omega)
  have eq := burden14_identity G (fun x => Nat.le_of_lt_succ (D.degree x)) D.core
    (su.trans inter_subset_right)
  have le := sum_le_sum_of_subset (f := short14 G U) (show A ⊆ A ∪ T from subset_union_left)
  unfold burden14 at eq
  omega

lemma one_cost14 (D : Frontier14.Data G U) {x : Fin n} (hx : x ∈ U) :
    n + short14 G U x ≤ U.card + 58 := by
  obtain ⟨u,um⟩ := card_pos.mp ((show 0 < 8 by decide).trans_le (inner_eight G D.core hx))
  obtain ⟨xu,hu⟩ := mem_inter.mp um
  have h := eight_cost14 G D hu (singleton_subset_iff.mpr
    (mem_inter.mpr ⟨(memN G).mpr ((memN G).mp xu).symm,hx⟩)) (by simp)
  simpa using h

lemma local_cost14 (D : Frontier14.Data G U) (bound : U.card + 55 ≤ n)
    (x : Fin n) (hx : x ∈ U) :
    n + burden14 G U (N G x ∩ U) ≤ U.card + 58 + short14 G U x := by
  have h := one_cost14 G D hx
  have r := outside_five G (fun v => Nat.le_of_lt_succ (D.degree v)) D.core hx
  have d := D.degree x
  have k := inner_eight G D.core hx
  have split := split_degree G U x
  have safe : Safe G (N G x ∩ U) := neighbourhood G inter_subset_left
  have eq := burden14_identity G (fun v => Nat.le_of_lt_succ (D.degree v)) D.core
    (show N G x ∩ U ⊆ U from inter_subset_right)
  by_cases lo : (N G x ∩ U).card = 8
  · have := clear_small14 G D.fail (ramsey_six G) inter_subset_right safe (by omega)
    omega
  by_cases nine : (N G x ∩ U).card = 9
  · have := clear_small14 G D.fail (ramsey_five G) inter_subset_right safe (by omega)
    omega
  by_cases ten : (N G x ∩ U).card = 10
  · have := clear_small14 G D.fail (ramsey_four G) inter_subset_right safe (by omega)
    omega
  have := clear_small14 G D.fail (ramsey_three G) inter_subset_right safe (by omega)
  omega

theorem global_cost14 (D : Frontier14.Data G U) (bound : U.card + 55 ≤ n)
    (common : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → ∃ x ∈ U, G.Adj a x ∧ G.Adj b x) :
    6*(∑ x ∈ U, short14 G U x) + n*U.card ≤ U.card*(U.card + 52) + n := by
  have count := sum_le_sum (s := U) (local_cost14 G D bound)
  unfold burden14 at count
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at count
  have pay : 8 * (∑ x ∈ U, short14 G U x) ≤ ∑ v ∈ U, ∑ x ∈ N G v ∩ U, short14 G U x := by
    rw [weighted G U U, mul_sum]
    exact sum_le_sum fun _ h => Nat.mul_le_mul_right _ (inner_eight G D.core h)
  have cols := sum_le_sum (s := Uᶜ) (fun z _ => common_repeats G common z)
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_comm (s := Uᶜ) (t := U)] at cols
  have cut := cut_short14 G D
  have sz := card_le_univ U
  rw [Fintype.card_fin] at sz
  rw [card_compl,Fintype.card_fin] at cols
  rw [Nat.mul_comm n U.card, Nat.mul_add]
  omega

end E151Next.Frontier14
#print axioms E151Next.Frontier14.global_cost14

namespace E151Next.Frontier14
open SimpleGraph Finset E151Bounded OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G E : SimpleGraph (Fin n)) {U : Finset (Fin n)}

private lemma enlarged_free {a b : Fin n} (sep : ∀ w, E.Adj a w → E.Adj b w → False)
    {q : Finset (Fin n)} (hq : E.IsBigMaximalClique q) :
    ¬ q ⊆ insert b (N E a) := by
  intro inc
  obtain ⟨x,hx,nax⟩ := escapes_neighbor E a q hq
  have bq : b ∈ q := by
    rcases mem_insert.mp (inc hx) with rfl|h
    · exact hx
    exact (nax ((memN E).mp h)).elim
  have pos : (q.erase b).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem bq]
    have := hq.2
    omega
  obtain ⟨w,hw⟩ := pos
  obtain ⟨wb,wq⟩ := mem_erase.mp hw
  exact sep w ((memN E).mp ((mem_insert.mp (inc wq)).resolve_left wb))
    (hq.1.1 bq wq (Ne.symm wb))


theorem common20 (D : Frontier14.Data G U) (hn : 75 ≤ n) (hm : U.card ≤ 20)
    (sub : E ≤ G) (no : ¬ HasHit E) (minimal : ∀ K, K < E → HasHit K)
    (inside0 : ∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ links G U u)
    (out : ∀ v ∉ U, N E v = ∅)
    {u v : Fin n} (hu : u ∈ U) (hv : v ∈ U) (ne : u ≠ v) :
    ∃ z ∈ U, E.Adj u z ∧ E.Adj v z := by
  have inside (x : Fin n) (hx : x ∈ U) : 8 ≤ (N E x).card ∧ N E x ⊆ U :=
    ⟨(inside0 x hx).1,(inside0 x hx).2.trans (links_core G U x)⟩
  by_contra none
  have sep : ∀ w, E.Adj u w → E.Adj v w → False :=
    fun w uw vw => none ⟨w,(inside u hu).2 ((memN E).mpr uw),uw,vw⟩
  have uv : ¬ E.Adj u v := by
    intro h
    obtain ⟨z,uz,vz⟩ := MinCore.triangular E no minimal h
    exact sep z uz vz
  let A := insert v (N E u)
  let B := insert u (N E v)
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro w a b
    rcases mem_insert.mp a with a|a <;> rcases mem_insert.mp b with b|b
    · exact ne (b.symm.trans a)
    · exact ((memN E).mp b).ne a.symm
    · exact ((memN E).mp a).ne b.symm
    exact sep w ((memN E).mp a) ((memN E).mp b)
  have inc : A ∪ B ⊆ U :=
    union_subset (insert_subset hv (inside u hu).2) (insert_subset hu (inside v hv).2)
  have sm : (U \ (A ∪ B)).card ≤ 2 := by
    rw [card_sdiff_of_subset inc,card_union_of_disjoint dis]
    have ha : A.card = (N E u).card + 1 :=
      card_insert_of_notMem (fun h => uv ((memN E).mp h))
    have hb : B.card = (N E v).card + 1 :=
      card_insert_of_notMem (fun h => uv ((memN E).mp h).symm)
    have := (inside u hu).1
    have := (inside v hv).1
    omega
  by_cases two : (U \ (A ∪ B)).card = 2
  · obtain ⟨s,t,st,pair⟩ := card_eq_two.mp two
    have cleanA (q : Finset (Fin n)) (hq : E.IsBigMaximalClique q) : ¬ q ⊆ A :=
      enlarged_free E sep hq
    have cleanB (q : Finset (Fin n)) (hq : E.IsBigMaximalClique q) : ¬ q ⊆ B :=
      enlarged_free E (a := v) (b := u) (fun x vx ux => sep x ux vx) hq
    have cover (x : Fin n) (hx : x ∈ U) (nx : x ∉ ({s,t} : Finset (Fin n))) :
        x ∈ A ∪ B := by
      by_contra miss
      exact nx (pair ▸ mem_sdiff.mpr ⟨hx,miss⟩)
    have su : s ∈ U :=
      (mem_sdiff.mp (show s ∈ U \ (A ∪ B) by rw [pair]; simp)).1
    have tu : t ∈ U :=
      (mem_sdiff.mp (show t ∈ U \ (A ∪ B) by rw [pair]; simp)).1
    have first := two_stars_ten E no minimal A B s t out cover cleanA cleanB
    have second := two_stars_ten E no minimal A B t s out
      (by rw [show ({t,s} : Finset (Fin n)) = {s,t} by ext; simp [or_comm]]; exact cover)
      cleanA cleanB
    have five := two_stars_five E no minimal A B s t out cover cleanA cleanB
    obtain ⟨w,wm⟩ := card_pos.mp (show 0 < (N E s ∩ N E t).card by omega)
    obtain ⟨sw,tw⟩ := mem_inter.mp wm
    have wu := (inside s su).2 sw
    have both : ({s,t} : Finset (Fin n)) ⊆ N G w ∩ U :=
      insert_subset (mem_inter.mpr ⟨(memN G).mpr (sub ((memN E).mp sw).symm),su⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(memN G).mpr (sub ((memN E).mp tw).symm),tu⟩))
    have both_le := eight_cost14 G D wu both (by simp [st])
    rw [sum_pair st] at both_le
    have big (x : Fin n) (hx : x ∈ U) (hi : 10 ≤ (N E x).card) : 2 ≤ short14 G U x := by
      have le := (card_le_card (inside0 x hx).2).trans
        (card_le_card (show links G U x ⊆ N G x ∩ U from fun _ h =>
          mem_inter.mpr ⟨links_sub G U x h,links_core G U x h⟩))
      have sp := Outside.split_degree G U x
      have d := D.degree x
      unfold short14
      omega
    have := big s su first
    have := big t tu second
    omega
  have sm : (U \ (A ∪ B)).card ≤ 1 := by omega
  have existsW : ∃ w, ∀ x ∈ U, x ≠ w → x ∈ A ∪ B := by
    rcases (U \ (A ∪ B)).eq_empty_or_nonempty with emp|⟨w,hw⟩
    · refine ⟨u,?_⟩
      intro x hx _
      by_contra nox
      have h := mem_sdiff.mpr ⟨hx,nox⟩
      rw [emp] at h
      exact notMem_empty _ h
    refine ⟨w,?_⟩
    intro x hx xw
    by_contra nox
    exact xw (Finset.card_le_one.mp sm x (mem_sdiff.mpr ⟨hx,nox⟩) w hw)
  obtain ⟨w,cover⟩ := existsW
  exact no (star_cut_hit E A B w out cover (fun _ hq => enlarged_free E sep hq)
    (fun _ hq => enlarged_free E (a := v) (b := u) (fun x vx ux => sep x ux vx) hq))


theorem lower20 (D : Frontier14.Data G U) (hn : 75 ≤ n)
    (sub : E ≤ G) (no : ¬ HasHit E) (minimal : ∀ K, K < E → HasHit K)
    (inside : ∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ links G U u)
    (out : ∀ v ∉ U, N E v = ∅) :
    20 ≤ U.card ∧ (U.card = 20 → (∑ x ∈ U, short14 G U x) ≤ 2) := by
  have lo := minimal_order17 G E U sub no minimal inside out
  by_cases size : U.card ≤ 20
  · have common (a : Fin n) (ha : a ∈ U) (b : Fin n) (hb : b ∈ U) (ab : a ≠ b) :
        ∃ x ∈ U, G.Adj a x ∧ G.Adj b x := by
      obtain ⟨x,xu,ax,bx⟩ := common20 G E D hn size sub no minimal inside out ha hb ab
      exact ⟨x,xu,sub ax,sub bx⟩
    have line := global_cost14 G D (by omega) common
    rcases (show U.card = 17 ∨ U.card = 18 ∨ U.card = 19 ∨ U.card = 20 by omega) with
      h|h|h|h <;> rw [h] at line <;> omega
  omega

end E151Next.Frontier14
#print axioms E151Next.Frontier14.lower20
