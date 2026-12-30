import High14Upper74Budget
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Labels
variable {u : Fin n}

/-- Each exterior non-neighbour needs two paths from u, save for the
single-path targets; at most 14−d of these can use any given pivot. -/
theorem exterior_lower (D : Frontier14.Data G U) (hu : u ∈ U) :
    2 * ((Uᶜ).card - (N G u ∩ Uᶜ).card) ≤
      (∑ z ∈ Uᶜ, c G u z) + (N G u).card * (14 - (N G u).card) := by
  let B := Uᶜ \ N G u
  let F (h : Fin n) := slot G Uᶜ u h
  let P := (N G u).biUnion F
  have one (z : Fin n) (hz : z ∈ B) : 2 ≤ c G u z + (if z ∈ P then 1 else 0) := by
    obtain ⟨notu,nz⟩ := mem_sdiff.mp hz
    obtain ⟨h,uh,zh⟩ := D.diam u z (fun e => mem_compl.mp notu (e ▸ hu))
      (fun adj => nz ((memN G).mpr adj))
    have bu : h ∈ (N G u).filter (G.Adj z) := mem_filter.mpr ⟨(memN G).mpr uh,zh⟩
    have pos : 0 < c G u z := card_pos.mpr ⟨h,bu⟩
    split
    · omega
    next no =>
      by_contra! small
      obtain ⟨x,eq⟩ := card_eq_one.mp (show ((N G u).filter (G.Adj z)).card = 1 by
        unfold c at *; omega)
      rw [eq,mem_singleton] at bu
      subst x
      exact no (mem_biUnion.mpr ⟨h,(memN G).mpr uh,mem_filter.mpr ⟨hz,eq⟩⟩)
  have cap : P.card ≤ (N G u).card * (14 - (N G u).card) := by
    refine card_biUnion_le.trans ?_
    have h := sum_le_sum (s := N G u) (f := fun h => (F h).card)
      (g := fun _ => 14 - (N G u).card) (fun _ hx => slot_cap14 G D.fail hx)
    rwa [sum_const,smul_eq_mul] at h
  have le := sum_le_sum (s := B) one
  rw [sum_const,smul_eq_mul,sum_add_distrib,← card_filter] at le
  have left := sum_le_sum_of_subset (f := c G u) (show B ⊆ Uᶜ from sdiff_subset)
  have right := card_le_card (show B.filter (fun z => z ∈ P) ⊆ P from
    fun _ h => (mem_filter.mp h).2)
  have bc : B.card + (N G u ∩ Uᶜ).card = (Uᶜ).card := by
    rw [inter_comm]; exact card_sdiff_add_card_inter _ _
  omega

lemma exterior_upper (D : Frontier14.Data G U) (hu : u ∈ U) :
    (∑ z ∈ Uᶜ, c G u z) ≤ 5 * (N G u ∩ U).card + 12 * (N G u ∩ Uᶜ).card := by
  rw [csum]
  let f (x : Fin n) := ((Uᶜ).filter (G.Adj x)).card
  have core (x : Fin n) (hx : x ∈ N G u ∩ U) : f x ≤ 5 := by
    have step := outside_five G (fun y => Nat.le_of_lt_succ (D.degree y)) D.core (mem_inter.mp hx).2
    have inc : (Uᶜ).filter (G.Adj x) ⊆ N G x ∩ Uᶜ := fun _ h =>
      mem_inter.mpr ⟨(memN G).mpr (mem_filter.mp h).2,(mem_filter.mp h).1⟩
    exact (card_le_card inc).trans (by omega)
  have ext (x : Fin n) (hx : x ∈ N G u ∩ Uᶜ) : f x ≤ 12 := by
    have ux := (memN G).mp (mem_inter.mp hx).1
    have inc : insert u ((Uᶜ).filter (G.Adj x)) ⊆ N G x :=
      insert_subset ((memN G).mpr ux.symm) (fun _ h => (memN G).mpr (mem_filter.mp h).2)
    have le := (card_le_card inc).trans_lt (D.degree x)
    rw [card_insert_of_notMem (fun m => mem_compl.mp (mem_filter.mp m).1 hu)] at le
    unfold f
    omega
  have first := sum_le_sum core
  have second := sum_le_sum ext
  rw [sum_const,smul_eq_mul] at first second
  have part : (∑ x ∈ N G u ∩ U, f x) + (∑ x ∈ N G u ∩ Uᶜ, f x) = ∑ x ∈ N G u, f x := by
    have eq : N G u ∩ Uᶜ = N G u \ U := by ext x; simp
    rw [eq]
    exact sum_inter_add_sum_sdiff (N G u) U f
  change (∑ x ∈ N G u, f x) ≤ _
  omega

theorem ten_profile (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card ≤ 25) (hu : u ∈ U) :
    (N G u ∩ U).card ≤ 10 ∧ ((N G u).card ≤ 11 → (N G u ∩ U).card ≤ 9) := by
  have low := (exterior_lower G D hu).trans (Nat.add_le_add_right (exterior_upper G D hu) _)
  have sz : (Uᶜ).card + U.card = n := by simp
  have split := split_degree G U u
  have high := D.degree u
  have eight := inner_eight G D.core hu
  have small : 8 ≤ (N G u).card := by omega
  have size : 49 ≤ (Uᶜ).card := by omega
  interval_cases (N G u).card <;> norm_num at low ⊢ <;> omega

theorem ten (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card ≤ 25) (hu : u ∈ U) :
    (N G u ∩ U).card ≤ 10 := (ten_profile G D hn hm hu).1

theorem no_ten (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card ≤ 25) (hu : u ∈ U)
    (hd : (N G u).card = 11) : (N G u ∩ U).card ≤ 9 := (ten_profile G D hn hm hu).2 hd.le

end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.ten_profile
