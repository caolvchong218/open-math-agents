import High13Unique61

namespace E151Next.NearFlow

open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U S : Finset (Fin n)} {z : Fin n}

private noncomputable def weight61 (U : Finset (Fin n)) (x : Fin n) :=
  4 - alpha61 G U x

private lemma price61 (U : Finset (Fin n)) (x : Fin n) :
    (bareCore G U x + 1) * weight61 G U x ≤ 6 ∧
    (bareCore G U x + 1) * weight61 G U x + weight61 G U x ≤ 8 := by
  unfold weight61 alpha61
  split_ifs <;> omega

/-- Delete a maximum-weight closed bare neighbourhood, reserving
enough to pay for a possible fourth vertex. -/
private lemma peel61 (sub : S ⊆ U) (pos : 0 < ∑ u ∈ S, weight61 G U u) :
    ∃ x ∈ S, ∃ R ⊆ S, x ∉ R ∧ (∀ y ∈ R, ¬ Bare G x y) ∧
      (∀ y ∈ S, weight61 G U y ≤ weight61 G U x) ∧
      (∑ u ∈ S, weight61 G U u) ≤ (∑ u ∈ R, weight61 G U u) + 6 ∧
      (∑ u ∈ S, weight61 G U u) + weight61 G U x ≤
        (∑ u ∈ R, weight61 G U u) + 8 := by
  have ne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h] at pos
    exact h
  obtain ⟨x,hx,hi⟩ := exists_max_image S (weight61 G U) ne
  let B := insert x (S.filter (Bare G x))
  have bs : B ⊆ S := insert_subset hx (filter_subset _ _)
  have sz : B.card ≤ bareCore G U x + 1 := by
    refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_le_card ?_) _)
    intro y hy
    obtain ⟨ys,b⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr b.1,sub ys⟩,b⟩
  have total : (∑ u ∈ B, weight61 G U u) ≤ (bareCore G U x + 1) * weight61 G U x := by
    calc
      _ ≤ ∑ _u ∈ B, weight61 G U x := sum_le_sum fun u hu => hi u (bs hu)
      _ = B.card * weight61 G U x := by rw [sum_const,smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ sz
  have eq := sum_sdiff (f := weight61 G U) bs
  obtain ⟨a,b⟩ := price61 G U x
  refine ⟨x,hx,S \ B,sdiff_subset,fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _),
    ?_,hi,by omega,by omega⟩
  intro y hy br
  exact (mem_sdiff.mp hy).2 (mem_insert_of_mem (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,br⟩))

theorem two_four61 (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 10) :
    4 * (active G U z).card ≤ 20 + ∑ u ∈ active G U z, alpha61 G U u := by
  have split' := sum_le_sum (s := active G U z) (f := fun _ => (4 : ℕ))
    (g := fun u => weight61 G U u + alpha61 G U u) (fun u _ => by unfold weight61; omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at split'
  by_contra! bad
  have sub : active G U z ⊆ U := active_sub G
  obtain ⟨a,aa,B,ba,an,ab,hi,_,one⟩ :=
    peel61 G sub (by omega)
  obtain ⟨b,bb,C,cb,bn,bc,_,two,_⟩ :=
    peel61 G (ba.trans sub) (by omega)
  obtain ⟨c,cc,R,rc,cn,cr,_,three,_⟩ :=
    peel61 G (cb.trans (ba.trans sub)) (by omega)
  let T : Finset (Fin n) := {a,b,c}
  have bs : ({b,c} : Finset (Fin n)) ⊆ B := insert_subset bb (singleton_subset_iff.mpr (cb cc))
  have ts : T ⊆ active G U z := insert_subset aa (bs.trans ba)
  have size : T.card = 3 := by
    rw [show T = insert a {b,c} by rfl,
      card_insert_of_notMem (show a ∉ ({b,c} : Finset (Fin n)) from fun h => an (bs h)),
      card_insert_of_notMem (show b ∉ ({c} : Finset (Fin n)) from
        fun h => bn ((singleton_subset_iff.mpr cc : ({c} : Finset (Fin n)) ⊆ C) h)),card_singleton]
  have no : Clean61 G T := by
    apply insert61 G _ (fun x hx => ab x (bs hx))
    apply insert61 G _ (fun x hx => bc x ((singleton_subset_iff.mpr cc : ({c} : Finset (Fin n)) ⊆ C) hx))
    intro u hu v hv e
    exact e.1.ne ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm)
  have ra := rc.trans (cb.trans ba)
  have fresh (x : Fin n) (hx : x ∈ R) : x ∉ T := by
    simp [T, show x ≠ a from fun e => an (e ▸ cb (rc hx)),
      show x ≠ b from fun e => bn (e ▸ rc hx),show x ≠ c from fun e => cn (e ▸ hx)]
  have clean (x : Fin n) (hx : x ∈ R) : ∀ y ∈ T, ¬ Bare G x y := by
    intro y hy h
    have e := bare_reverse G h
    simp only [T,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact ab x (cb (rc hx)) e
    · exact bc x (rc hx) e
    exact cr x hx e
  have small := unique_ext61 G D hz hd ts size no ra fresh clean
  have left : (∑ x ∈ R, weight61 G U x) ≤ weight61 G U a := by
    have h := sum_le_sum (s := R) (fun x hx => hi x (ra hx))
    rw [sum_const,smul_eq_mul] at h
    exact h.trans ((Nat.mul_le_mul_right _ small).trans_eq (one_mul _))
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.two_four61
