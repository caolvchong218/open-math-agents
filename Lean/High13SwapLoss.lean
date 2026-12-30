import HighSwapFour

namespace E151Next.HighSwap
open SimpleGraph Finset E151Bounded OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n d : ℕ} (G : SimpleGraph (Fin n))

/-- Number of edges incident to x that are in at least one triangle. -/
noncomputable def triangleDegree (x : Fin n) :=
  ((N G x).filter fun y => ¬ Bare G x y).card

lemma triangle_degree_partition (x : Fin n) :
    ((N G x).filter (Bare G x)).card + triangleDegree G x = (N G x).card :=
  card_filter_add_card_filter_not (s := N G x) (Bare G x)

lemma triangle_degree_le (x : Fin n) : triangleDegree G x ≤ (N G x).card :=
  card_le_card (filter_subset _ _)

lemma triangle_degree_core (U : Finset (Fin n)) (x : Fin n) :
    (links G U x).card ≤ triangleDegree G x := by
  apply card_le_card
  intro y hy
  obtain ⟨z,hz,yz⟩ := (mem_filter.mp hy).2
  exact mem_filter.mpr ⟨links_sub G U x hy,fun bare => bare.2 z (mem_filter.mp hz).2 yz⟩

lemma bare_reverse {x y : Fin n} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm,fun t yt xt => h.2 t xt yt⟩

/-- A bare last edge never finishes back in the initial neighbourhood.
Only walks returning to the starting vertex have to be subtracted. -/
theorem bare_identity (u : Fin n) :
    (∑ y ∈ outer G u, ((N G u).filter (Bare G y)).card) + (N G u).card +
      (∑ x ∈ N G u, triangleDegree G x) =
      (∑ x ∈ N G u, (N G x).card) + triangleDegree G u := by
  have swap : (∑ y ∈ outer G u, ((N G u).filter (Bare G y)).card) =
      ∑ x ∈ N G u, ((outer G u).filter (fun y => Bare G y x)).card := by
    simp only [card_filter]
    rw [sum_comm]
  have each (x : Fin n) (hx : x ∈ N G u) :
      ((outer G u).filter (fun y => Bare G y x)).card +
      (if Bare G u x then 1 else 0) + triangleDegree G x = (N G x).card := by
    have ux := (memN G).mp hx
    have eq : (outer G u).filter (fun y => Bare G y x) =
        ((N G x).filter (Bare G x)).erase u := by
      ext y
      constructor
      · intro hy
        obtain ⟨yo,b⟩ := mem_filter.mp hy
        exact mem_erase.mpr ⟨(mem_filter.mp yo).2.1,mem_filter.mpr
          ⟨(memN G).mpr b.1.symm,bare_reverse G b⟩⟩
      intro hy
      obtain ⟨yu,yn⟩ := mem_erase.mp hy
      have b := (mem_filter.mp yn).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,yu,fun uy => b.2 u ux.symm uy.symm⟩,
        bare_reverse G b⟩
    rw [eq]
    by_cases b : Bare G u x
    · have h := mem_filter.mpr ⟨(memN G).mpr ux.symm,bare_reverse G b⟩
      rw [if_pos b,card_erase_add_one h,triangle_degree_partition]
    have no : u ∉ (N G x).filter (Bare G x) :=
      fun h => b (bare_reverse G (mem_filter.mp h).2)
    rw [if_neg b,erase_eq_of_notMem no,add_zero,triangle_degree_partition]
  have sum := sum_congr (s₁ := N G u) rfl each
  rw [sum_add_distrib,sum_add_distrib,← card_filter] at sum
  have part := triangle_degree_partition G u
  rw [swap,← part,← sum]
  ac_rfl

/-- Walks, bare last edges, and the single-path correction,
before assigning any pivot charge. -/
noncomputable def initialCost (u y : Fin n) :=
  c G u y + ((N G u).filter (Bare G y)).card + (if y ∈ singles G u then 1 else 0)

/-- Only an outside point with an actual shortfall may claim a pivot. -/
noncomputable def spent (u y x : Fin n) : ℕ :=
  if initialCost G u y < 4 then price G u y x else 0

noncomputable def columnLoss (u x : Fin n) :=
  2 - ∑ y ∈ outer G u, spent G u y x

noncomputable def rowLoss (u y : Fin n) :=
  2 * initialCost G u y + (∑ x ∈ N G u, spent G u y x) - 8

noncomputable def totalLoss (u : Fin n) :=
  (∑ y ∈ outer G u, rowLoss G u y) + ∑ x ∈ N G u, columnLoss G u x

theorem paid_row (bad : ¬ G.cliqueTransversalNumber ≤ n - (d + 1))
    {u y : Fin n} (hd : (N G u).card = d) (hy : y ∈ outer G u) :
    8 + rowLoss G u y = 2 * initialCost G u y + ∑ x ∈ N G u, spent G u y x := by
  unfold rowLoss
  apply Nat.add_sub_of_le
  by_cases need : initialCost G u y < 4
  · simp only [spent,if_pos need]
    have h := price_row G bad hd hy
    unfold initialCost
    by_cases s : y ∈ singles G u <;> simp only [s, if_true, if_false] at h ⊢ <;> omega
  omega

theorem paid_column (bad : ¬ G.cliqueTransversalNumber ≤ n - (d + 1))
    {u x : Fin n} (hd : (N G u).card = d) (hx : x ∈ N G u) :
    (∑ y ∈ outer G u, spent G u y x) + columnLoss G u x = 2 := by
  unfold columnLoss
  apply Nat.add_sub_of_le
  refine le_trans ?_ (price_column G bad hd hx)
  apply sum_le_sum
  intro y _
  unfold spent
  split <;> omega

theorem lost_column {u x : Fin n}
    (no : ∀ y ∈ outer G u, initialCost G u y < 4 → ¬ Marks G u y x) :
    columnLoss G u x = 2 := by
  have eq (y : Fin n) (hy : y ∈ outer G u) : spent G u y x = 0 := by
    by_cases need : initialCost G u y < 4
    · have nf : ¬ Firm G u y x := fun f => no y hy need f.1
      have nl : ¬ Loose G u y x := fun f => no y hy need f.1
      simp [spent,price,nf,nl]
    simp [spent,need]
  unfold columnLoss
  rw [sum_eq_zero eq,Nat.sub_zero]

theorem row_overflow (u y : Fin n) :
    2 * initialCost G u y ≤ 8 + rowLoss G u y := by
  unfold rowLoss
  omega

/-- Exact full-degree accounting. Losses are measured in half units.
The identity keeps both the price remainder and every triangle edge,
including those that are absent from the chosen core. -/
theorem four_exact (bad : ¬ G.cliqueTransversalNumber ≤ n - (d+1))
    {u : Fin n} (hd : (N G u).card = d) :
    8 * (n - 1 - d) + 2 * (linkSum G u + d + ∑ x ∈ N G u, triangleDegree G x) +
      totalLoss G u =
    4 * (∑ x ∈ N G u, (N G x).card) + 2 * (triangleDegree G u + (singles G u).card) := by
  have rs := sum_congr (s₁ := outer G u) rfl (fun _ hy => paid_row G bad hd hy)
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_add_distrib,← mul_sum] at rs
  have cs := sum_congr (s₁ := N G u) rfl (fun _ hx => paid_column G bad hd hx)
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_comm] at cs
  have ss : (outer G u).filter (· ∈ singles G u) = singles G u := by
    ext y
    refine mem_filter.trans ⟨fun p => p.2,fun h => ⟨?_,h⟩⟩
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1,(mem_filter.mp h).2.2.1⟩
  simp only [initialCost,sum_add_distrib,← card_filter,ss] at rs
  have walk := outside_walks G u
  have bare := bare_identity G u
  have sz : (outer G u).card + (N G u).card + 1 = n := by
    have := outside_size G u (mem_univ u)
    rw [card_univ,Fintype.card_fin] at this
    exact this
  unfold totalLoss
  omega

end E151Next.HighSwap
#print axioms E151Next.HighSwap.four_exact
