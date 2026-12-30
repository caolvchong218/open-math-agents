import High13Swap23Defs

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}



def RiskRowsBound (U : Finset (Fin n)) : Prop :=
  ∀ z ∉ U, Risk G U z → ∀ a ∈ active G U z, bareCore G U a = 1 →
    ∀ h, (N G z).filter (G.Adj a) = {h} → 5 ≤ c G a h + rough G U z

lemma full_limit23 (D : Data G U) {u : Fin n} (hd : (N G u).card = 12) :
    linkSum G u + 2 * shortfall G u + 7 * (links G U u).card +
      7 * gap G U u + bareCore G U u + cross G Uᶜ u ≤ 96 := by
  have row (x : Fin n) (hx : x ∈ N G u) :
      (if x ∈ U then 7 else 0) + (if x ∈ U ∧ Bare G u x then 1 else 0) +
      (if x ∈ Uᶜ ∧ ¬ Bare G u x then 1 else 0) + (if ¬ Bare G u x then 1 else 0) ≤
      triangleDegree G x := by
    by_cases core : x ∈ U
    · have t := (D.core.eight x core).trans (triangle_degree_core G U x)
      by_cases b : Bare G u x <;> simp [core,b] <;> omega
    by_cases b : Bare G u x
    · simp [core,b]
    have := two_triangle G hx b
    simp [core,b]
    omega
  have total := sum_le_sum (s := N G u) row
  simp only [sum_add_distrib,← sum_filter,← filter_filter,filter_mem_eq_inter,
    sum_const,smul_eq_mul,mul_one] at total
  have h := four_exact G (d := 12) D.fail hd
  have terms : (∑ x ∈ N G u, (N G x).card) + shortfall G u = 144 := by
    unfold shortfall
    rw [← sum_add_distrib]
    trans ∑ _x ∈ N G u, (12 : ℕ)
    · exact sum_congr rfl fun x _ => Nat.add_sub_of_le (Nat.lt_succ_iff.mp (D.degree x))
    simp [hd]
  have s := single_bound G (h := 13) D.cover u
  rw [hd] at s
  have gc := gap_card G U u
  have n0 := D.order
  unfold triangleDegree at total h
  unfold bareCore cross
  omega

lemma risk_hit_cap (U : Finset (Fin n)) (u : Fin n) :
    (riskHits G U u).card ≤ shortfall G u := by
  have sub : riskHits G U u ⊆ N G u := (filter_subset _ _).trans inter_subset_left
  have h : (∑ _z ∈ riskHits G U u, (1 : ℕ)) ≤ shortfall G u := by
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset (f := fun z => 12 - (N G z).card) sub)
    intro z hz
    rw [(mem_filter.mp hz).2.1]
  simpa using h

lemma actives_via {u z h : Fin n} (hz : z ∈ Uᶜ) (hu : u ∈ active G U z)
    (eq : (N G z).filter (G.Adj u) = {h}) : z ∈ slot G Uᶜ u h := by
  have zn : z ∉ N G u := fun hy =>
    (mem_sdiff.mp (mem_filter.mp hu).1).2 ((memN G).mpr ((memN G).mp hy).symm)
  have rev : (N G u).filter (G.Adj z) = (N G z).filter (G.Adj u) := by
    ext y
    simp only [mem_filter,memN,and_comm]
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hz,zn⟩,rev.trans eq⟩

lemma risk_bound23 (D : Data G U) (bound : RiskRowsBound G U)
    {u : Fin n} (hu : u ∈ U) (mark : Marked G U u) :
    4 * (riskRows G U u).card + (links G U u).card ≤
      linkSum G u + ∑ z ∈ riskRows G U u, rough G U z := by
  let _ : Nonempty (Fin n) := ⟨u⟩
  let R := riskRows G U u
  have label (z : Fin n) (hz : z ∈ R) :
      ∃ h ∈ links G U u, (N G z).filter (G.Adj u) = {h} :=
    (mem_filter.mp (mem_filter.mp hz).2.2).2.2
  choose! f fl fe using label
  have inj : Set.InjOn f (↑R : Set (Fin n)) := by
    intro a ha b hb eq
    have inc := links_sub G U u (fl a ha)
    have cap := slot_cap G (V := Uᶜ) D.fail inc
    rw [mark.1] at cap
    exact card_le_one.mp cap a
      (actives_via G (mem_filter.mp ha).1 (mem_filter.mp ha).2.2 (fe a ha)) b
      (actives_via G (mem_filter.mp hb).1 (mem_filter.mp hb).2.2
        ((fe b hb).trans (congrArg (fun h => ({h} : Finset (Fin n))) eq.symm)))
  have risk (z : Fin n) (hz : z ∈ R) :
      4 ≤ (c G u (f z) - 1) + rough G U z := by
    obtain ⟨zo,r,act⟩ := mem_filter.mp hz
    have := bound z (mem_compl.mp zo) r u act mark.2 (f z) (fe z hz)
    omega
  have sub : R.image f ⊆ links G U u := image_subset_iff.mpr fl
  have selected : (∑ z ∈ R, (c G u (f z) - 1)) ≤ ∑ h ∈ links G U u, (c G u h - 1) := by
    have v := sum_le_sum_of_subset (f := fun h => c G u h - 1) sub
    rw [sum_image inj] at v
    exact v
  have pos (h : Fin n) (hh : h ∈ links G U u) : c G u h - 1 + 1 = c G u h := by
    obtain ⟨w,hw,hw'⟩ := (mem_filter.mp hh).2
    have one : 0 < c G u h :=
      card_pos.mpr ⟨w,mem_filter.mpr ⟨(memN G).mpr (mem_filter.mp hw).2,hw'⟩⟩
    omega
  have eq := sum_congr (s₁ := links G U u) rfl pos
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at eq
  have core : ((links G U u).sum (c G u)) ≤ linkSum G u :=
    sum_le_sum_of_subset (links_sub G U u)
  have main := sum_le_sum (s := R) risk
  rw [sum_add_distrib,sum_const,smul_eq_mul] at main
  unfold R at *
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.risk_bound23
