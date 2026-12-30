import Degree11

namespace E151Next
open E151Bounded Finset SimpleGraph
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))

private lemma count_across (A B : Finset (Fin n)) :
    (∑ x ∈ A, (N G x ∩ B).card) = ∑ y ∈ B, (N G y ∩ A).card := by
  have e (x : Fin n) (T : Finset (Fin n)) :
      (N G x ∩ T).card = ∑ y ∈ T, if G.Adj x y then 1 else 0 := by
    rw [← card_filter]
    apply congrArg Finset.card
    ext y
    simp [memN,and_comm]
  simp only [e]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [G.adj_comm]

private lemma outside_degree (U : Finset (Fin n)) (x : Fin n) :
    (N G x ∩ Uᶜ).card + (N G x ∩ U).card = (N G x).card := by
  have h : N G x ∩ Uᶜ = N G x \ (N G x ∩ U) := by ext; simp
  rw [h,card_sdiff_of_subset inter_subset_left]
  exact Nat.sub_add_cancel (card_le_card inter_subset_left)

private lemma four_across (U : Finset (Fin n))
    (full : ∀ u ∈ U, (N G u).card = 12)
    (reg : ∀ u ∈ U, (N G u ∩ U).card = 8) :
    (∑ z ∈ Uᶜ, (N G z ∩ U).card) = U.card * 4 := by
  rw [count_across]
  trans ∑ _x ∈ U, (4 : ℕ)
  · apply sum_congr rfl
    intro u hu
    have := outside_degree G U u
    rw [full u hu, reg u hu] at this
    omega
  · simp

/-- The closed core neighbourhoods of the core neighbours of an
outside point are pairwise disjoint. Count their incidences in U. -/
theorem nine_pack (U : Finset (Fin n))
    (reg : ∀ u ∈ U, (N G u ∩ U).card = 8)
    (pack : ∀ z ∉ U, ∀ u ∈ U, ∀ v ∈ U, G.Adj z u → G.Adj z v → u ≠ v →
      ¬ G.Adj u v ∧ ∀ t ∈ U, G.Adj u t → ¬ G.Adj v t)
    {z : Fin n} (hz : z ∉ U) : 9 * (N G z ∩ U).card ≤ U.card := by
  let T := N G z ∩ U
  have sub : T ⊆ U := inter_subset_right
  have inc (a : Fin n) (ha : a ∈ T) : G.Adj z a := (memN G).mp (mem_inter.mp ha).1
  have localBound (w : Fin n) (hw : w ∈ U) :
      (if w ∈ T then 1 else 0) + (N G w ∩ T).card ≤ 1 := by
    by_cases ht : w ∈ T
    · have none : N G w ∩ T = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        obtain ⟨wa,at'⟩ := mem_inter.mp ha
        have h := (memN G).mp wa
        exact (pack z hz w hw a (sub at') (inc w ht) (inc a at') h.ne).1 h
      simp [none,ht]
    · have small : (N G w ∩ T).card ≤ 1 := by
        apply card_le_one.mpr
        intro a ha b hb
        obtain ⟨wa,at'⟩ := mem_inter.mp ha
        obtain ⟨wb,bt⟩ := mem_inter.mp hb
        by_contra ab
        exact (pack z hz a (sub at') b (sub bt) (inc a at') (inc b bt) ab).2 w hw
          ((memN G).mp wa).symm ((memN G).mp wb).symm
      simpa [ht] using small
  have total : (∑ w ∈ U, (N G w ∩ T).card) = T.card * 8 := by
    rw [count_across]
    trans ∑ _x ∈ T, (8 : ℕ)
    · exact sum_congr rfl fun x hx => reg x (sub hx)
    · simp
  have eq : U.filter (fun x => x ∈ T) = T := by
    ext x
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨sub h,h⟩⟩
  have hs := sum_le_sum (s := U) localBound
  rw [sum_add_distrib, ← card_filter,eq,total,sum_const,smul_eq_mul,mul_one] at hs
  change 9 * T.card ≤ U.card
  omega

theorem packed_order (U : Finset (Fin n)) (hn : n = 63) (ne : U.Nonempty)
    (full : ∀ u ∈ U, (N G u).card = 12)
    (reg : ∀ u ∈ U, (N G u ∩ U).card = 8)
    (pack : ∀ z ∉ U, ∀ u ∈ U, ∀ v ∈ U, G.Adj z u → G.Adj z v → u ≠ v →
      ¬ G.Adj u v ∧ ∀ t ∈ U, G.Adj u t → ¬ G.Adj v t) :
    U.card ≤ 21 ∨ U.card = 27 := by
  have out : (Uᶜ).card = 63 - U.card := by rw [card_compl,Fintype.card_fin]; omega
  have tot := four_across G U full reg
  have upper : U.card ≤ 27 := by
    have h : (∑ z ∈ Uᶜ, 9 * (N G z ∩ U).card) ≤ ∑ _z ∈ Uᶜ, U.card :=
      sum_le_sum fun _ hz => nine_pack G U reg pack (mem_compl.mp hz)
    rw [← mul_sum,tot,sum_const,smul_eq_mul,out] at h
    have hh : 36 * U.card ≤ (63 - U.card) * U.card := by
      convert h using 1
      ring
    have := Nat.le_of_mul_le_mul_right hh (card_pos.mpr ne)
    omega
  by_cases eq : U.card = 27
  · exact Or.inr eq
  have h : (∑ z ∈ Uᶜ, (N G z ∩ U).card) ≤ ∑ _z ∈ Uᶜ, (2 : ℕ) := by
    apply sum_le_sum
    intro z hz
    have := nine_pack G U reg pack (mem_compl.mp hz)
    omega
  rw [tot,sum_const,smul_eq_mul,out] at h
  omega

/-- At order 27 all thirty-six exterior vertices would have three
core neighbours. Counting walks from a core point to the exterior
then gives 68 walks, while 32 possible endpoints allow at most 64. -/
theorem packed_small (U : Finset (Fin n)) (hn : n = 63) (ne : U.Nonempty)
    (full : ∀ u ∈ U, (N G u).card = 12)
    (reg : ∀ u ∈ U, (N G u ∩ U).card = 8)
    (pack : ∀ z ∉ U, ∀ u ∈ U, ∀ v ∈ U, G.Adj z u → G.Adj z v → u ≠ v →
      ¬ G.Adj u v ∧ ∀ t ∈ U, G.Adj u t → ¬ G.Adj v t)
    (near : ∀ z ∉ U, 2 ≤ (N G z ∩ U).card → (N G z).card = 12)
    (empty : ∀ u ∈ U, ∀ z ∉ U, G.Adj u z → c G u z = 0)
    (two : ∀ u ∈ U, ∀ z ∉ U, c G u z ≤ 2) : U.card ≤ 21 := by
  rcases packed_order G U hn ne full reg pack with done|eq
  · exact done
  have out : (Uᶜ).card = 36 := by rw [card_compl,Fintype.card_fin]; omega
  have tot := four_across G U full reg
  have cap (z : Fin n) (hz : z ∈ Uᶜ) : (N G z ∩ U).card ≤ 3 := by
    have := nine_pack G U reg pack (mem_compl.mp hz)
    omega
  have each (z : Fin n) (hz : z ∉ U) : (N G z ∩ U).card = 3 := by
    have hzc := mem_compl.mpr hz
    have le := cap z hzc
    by_contra h
    have lt := sum_lt_sum (s := Uᶜ) cap ⟨z,hzc,lt_of_le_of_ne le h⟩
    rw [tot,sum_const,smul_eq_mul,out,eq] at lt
    omega
  obtain ⟨u,hu⟩ := ne
  have du := full u hu
  have d1 : ((N G u).filter fun x => x ∈ U).card = 8 := by
    rw [filter_mem_eq_inter]
    exact reg u hu
  have d2 : ((Uᶜ).filter (G.Adj u)).card = 4 := by
    have h : (Uᶜ).filter (G.Adj u) = N G u ∩ Uᶜ := by ext; simp [memN,and_comm]
    rw [h]
    have := outside_degree G U u
    rw [du,reg u hu] at this
    omega
  have walks (x : Fin n) (_ : x ∈ N G u) :
      ((Uᶜ).filter (G.Adj x)).card + (if x ∈ U then 5 else 0) = 9 := by
    have h : (Uᶜ).filter (G.Adj x) = N G x ∩ Uᶜ := by ext; simp [memN,and_comm]
    rw [h]
    have := outside_degree G U x
    by_cases hx : x ∈ U
    · rw [full x hx,reg x hx] at this
      rw [if_pos hx]
      omega
    · have h3 := each x hx
      rw [near x hx (by omega),h3] at this
      rw [if_neg hx]
      omega
  have many := sum_congr (s₁ := N G u) rfl walks
  rw [sum_add_distrib,← csum,← sum_filter,sum_const,d1,sum_const,du,smul_eq_mul,smul_eq_mul] at many
  have localCap (z : Fin n) (hz : z ∈ Uᶜ) : c G u z + (if G.Adj u z then 2 else 0) ≤ 2 := by
    have hz' := mem_compl.mp hz
    split
    · next h => rw [empty u hu z hz' h]
    · simpa using two u hu z hz'
  have few := sum_le_sum (s := Uᶜ) localCap
  rw [sum_add_distrib,← sum_filter,sum_const,d2,sum_const,out,smul_eq_mul,smul_eq_mul] at few
  omega

end E151Next

#print axioms E151Next.packed_order
#print axioms E151Next.packed_small
