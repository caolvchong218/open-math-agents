import High13SwapGlobalDefs

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


noncomputable def outerSpill (U : Finset (Fin n)) (u : Fin n) :=
  ∑ z ∈ Uᶜ \ N G u, (c G u z - 2)

noncomputable def extra (u : Fin n) :=
  ∑ z ∈ outer G u, (c G u z + ((N G u).filter (Bare G z)).card - 4)

noncomputable def extraCost (U : Finset (Fin n)) (u : Fin n) :=
  cost G U u + if (N G u).card = 11 then 2 * extra G u else 0

noncomputable def gap (U : Finset (Fin n)) (u : Fin n) :=
  ((N G u ∩ U) \ links G U u).card

lemma gap_card (U : Finset (Fin n)) (u : Fin n) :
    gap G U u + (links G U u).card = (N G u ∩ U).card := by
  have sub : links G U u ⊆ N G u ∩ U := fun _ h =>
    mem_inter.mpr ⟨links_sub G U u h,links_core G U u h⟩
  unfold gap
  rw [card_sdiff_of_subset sub,Nat.sub_add_cancel (card_le_card sub)]

lemma spill_sub {u : Fin n} (hu : u ∈ U) : Uᶜ \ N G u ⊆ outer G u := by
  intro z hz
  obtain ⟨a,b⟩ := mem_sdiff.mp hz
  exact mem_filter.mpr ⟨mem_univ _,fun e => mem_compl.mp a (e ▸ hu),
    fun h => b ((memN G).mpr h)⟩

lemma spill_eq (U : Finset (Fin n)) :
    (∑ z ∈ Uᶜ, spill G U z) = ∑ u ∈ U, outerSpill G U u := by
  have eq (x : Fin n) (A : Finset (Fin n)) : A \ N G x = A.filter (fun y => ¬ G.Adj x y) := by
    ext y
    simp [memN]
  simp only [spill,outerSpill,eq,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun z _ => by rw [G.adj_comm]

lemma low_spill {u : Fin n} (hu : u ∈ U) :
    outerSpill G U u ≤ excess G u := sum_le_sum_of_subset (spill_sub G hu)

lemma extra_le (u : Fin n) : 2 * extra G u ≤ totalLoss G u := by
  unfold totalLoss extra
  rw [mul_sum]
  refine le_trans (sum_le_sum ?_) (Nat.le_add_right _ _)
  intro y _
  have := row_overflow G u y
  unfold initialCost at this
  omega

lemma cross_le (D : Data G U) {v : Fin n} (hv : v ∈ U) :
    cross G Uᶜ v ≤ triangleDegree G v - 8 := by
  have h := triangle_cross G D hv
  rw [← card_filter] at h
  exact h

lemma cost_last (D : Data G U) {u : Fin n} (hu : u ∈ U) {x : Fin n} (hx : x ∈ N G u) :
    cross G Uᶜ x + (if x ∈ U then 7 else 0) + (if ¬ Bare G u x then 1 else 0) ≤
      triangleDegree G x := by
  by_cases core : x ∈ U
  · rw [if_pos core]
    have := cross_le G D core
    have := (D.core.eight x core).trans (triangle_degree_core G U x)
    split <;> omega
  rw [if_neg core,add_zero]
  let Z := (N G x ∩ Uᶜ).filter (fun z => ¬ Bare G x z)
  have incl : Z ⊆ (N G x).filter (fun y => ¬ Bare G x y) := by
    intro y hy
    exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hy).1).1,(mem_filter.mp hy).2⟩
  by_cases bare : Bare G u x
  · simpa only [bare,not_true_eq_false,if_false,add_zero] using
      (show cross G Uᶜ x ≤ triangleDegree G x from card_le_card incl)
  rw [if_pos bare]
  have ux : u ∈ (N G x).filter (fun y => ¬ Bare G x y) :=
    mem_filter.mpr ⟨(memN G).mpr ((memN G).mp hx).symm,fun b => bare (bare_reverse G b)⟩
  have no : u ∉ Z := fun h => mem_compl.mp (mem_inter.mp (mem_filter.mp h).1).2 hu
  have c := card_le_card (insert_subset_iff.mpr ⟨ux,incl⟩)
  rw [card_insert_of_notMem no] at c
  exact c

lemma cross_at (D : Data G U) {u : Fin n} (hu : u ∈ U) :
    (∑ x ∈ N G u, cross G Uᶜ x) + 7 * gap G U u ≤ triangleLoss G U u := by
  have tot := sum_le_sum (s := N G u) (fun _ hx => cost_last G D hu hx)
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one,filter_mem_eq_inter] at tot
  have id := triangle_loss_eq G D.core u
  have eq := gap_card G U u
  unfold triangleDegree at tot id
  omega

lemma spill_row (u z : Fin n) :
    2 * (c G u z - 2) ≤ (c G u z + ((N G u).filter (Bare G z)).card - 4) +
      ((N G u).filter (fun x => G.Adj x z ∧ ¬ Bare G x z)).card := by
  let A := (N G u).filter (G.Adj z)
  have eq : A.filter (Bare G z) = (N G u).filter (Bare G z) := by
    ext x
    simp only [A,mem_filter]
    exact ⟨fun p => ⟨p.1.1,p.2⟩,fun p => ⟨⟨p.1,p.2.1⟩,p.2⟩⟩
  have neq : A.filter (fun x => ¬ Bare G z x) =
      (N G u).filter (fun x => G.Adj x z ∧ ¬ Bare G x z) := by
    ext x
    have iff : Bare G z x ↔ Bare G x z := ⟨bare_reverse G,bare_reverse G⟩
    have sym : G.Adj z x ↔ G.Adj x z := G.adj_comm z x
    simp only [A,mem_filter,iff,and_assoc,sym]
  have h := card_filter_add_card_filter_not (s := A) (Bare G z)
  rw [eq,neq] at h
  change _ + _ = c G u z at h
  omega

lemma spill_high (D : Data G U) {u : Fin n} (hu : u ∈ U) :
    2 * outerSpill G U u + 7 * gap G U u ≤ extra G u + triangleLoss G U u := by
  have h := sum_le_sum (s := Uᶜ \ N G u) (fun z _ => spill_row G u z)
  rw [← mul_sum,sum_add_distrib] at h
  have a : (∑ z ∈ Uᶜ \ N G u, (c G u z + ((N G u).filter (Bare G z)).card - 4)) ≤ extra G u :=
    sum_le_sum_of_subset (spill_sub G hu)
  have b : (∑ z ∈ Uᶜ \ N G u, ((N G u).filter (fun x => G.Adj x z ∧ ¬ Bare G x z)).card) ≤
      ∑ x ∈ N G u, cross G Uᶜ x := by
    refine le_trans (sum_le_sum_of_subset sdiff_subset) (le_of_eq ?_)
    unfold cross
    have eq (x : Fin n) :
        ((N G x ∩ Uᶜ).filter fun z => ¬ Bare G x z) =
        (Uᶜ).filter (fun z => G.Adj x z ∧ ¬ Bare G x z) := by
      ext z
      simp [memN,and_left_comm,and_comm]
    simp only [eq,card_filter]
    rw [sum_comm]
  have f := cross_at G D hu
  unfold outerSpill
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.spill_high
