import High14BranchRepetitions
import High14LowerOrientation
namespace E151Next.Frontier14.Slope.Single
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside E151Next.Outside.Joint
open E151Next.Outside.Counting E151Next.Outside.Labels
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

theorem column_load (hm : U.card = 21)
    (degree : ∀ u ∈ U, (N G u ∩ U).card = 8 + bareCore G U u) (z : Fin n) :
    9 * (N G z ∩ U).card + rough G U z ≤
      21 + (∑ u ∈ U, repeats G (N G u ∩ U) z) + cross G U z := by
  have row (u : Fin n) (_ : u ∈ U) :
      (N G u ∩ (N G z ∩ U)).card + (if Bare G z u then 1 else 0) ≤
        1 + repeats G (N G u ∩ U) z := by
    by_cases br : Bare G z u
    · have zero : N G u ∩ (N G z ∩ U) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y ym
        obtain ⟨a,b⟩ := mem_inter.mp ym
        exact br.2 y ((memN G).mp (mem_inter.mp b).1) ((memN G).mp a)
      rw [zero,card_empty,if_pos br]
      omega
    have perm : N G u ∩ (N G z ∩ U) = N G z ∩ (N G u ∩ U) := by
      ext x
      simp only [mem_inter]
      tauto
    unfold repeats
    rw [perm,if_neg br]
    omega
  have total := sum_le_sum row
  rw [sum_add_distrib,sum_add_distrib,edge_sum G U (N G z ∩ U),
      ← card_filter,sum_const,smul_eq_mul,hm] at total
  have count : (∑ x ∈ N G z ∩ U, (N G x ∩ U).card) =
      8 * (N G z ∩ U).card + rough G U z := by
    rw [sum_congr (s₁ := N G z ∩ U) rfl (fun x hx => degree x (mem_inter.mp hx).2),
        sum_add_distrib,sum_const,smul_eq_mul,mul_comm]
    rfl
  have eq : U.filter (Bare G z) = (N G z ∩ U).filter (Bare G z) := by
    ext x
    simp only [mem_filter,mem_inter,memN]
    exact ⟨fun h => ⟨⟨h.2.1,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
  rw [eq,count] at total
  have split := card_filter_add_card_filter_not (s := N G z ∩ U) (Bare G z)
  unfold cross
  omega

/-- Among the 53 exterior vertices, at least 30 have precisely two neighbours
in the core. At least 24 of these pairs use only edges outside triangles. -/
theorem many_pairs (hn : n = 74) (hm : U.card = 21)
    (degree : ∀ u ∈ U, (N G u ∩ U).card = 8 + bareCore G U u)
    (walk : (∑ u ∈ U, (N G u ∩ Uᶜ).card) = 101)
    (rep : (∑ z ∈ Uᶜ, ∑ u ∈ U, repeats G (N G u ∩ U) z) ≤ 52)
    (special : 6 + 3 * (∑ z ∈ Uᶜ, cross G U z) ≤ (Patch.Narrow.special21 G U).card) :
    30 ≤ (Uᶜ.filter fun z => (N G z ∩ U).card = 2).card ∧
    24 ≤ (Uᶜ.filter fun z => (N G z ∩ U).card = 2 ∧ cross G U z = 0).card := by
  have load (z : Fin n) (_ : z ∈ Uᶜ) :
      6 * ((N G z ∩ U).card - 2) ≤ (∑ u ∈ U, repeats G (N G u ∩ U) z) + cross G U z := by
    have := column_load G hm degree z
    omega
  have pairs (z : Fin n) (_ : z ∈ Uᶜ) :
      (N G z ∩ U).card ≤ 1 + (if (N G z ∩ U).card = 2 then 1 else 0) +
        2 * ((N G z ∩ U).card - 2) := by split <;> omega
  have clean (z : Fin n) (_ : z ∈ Uᶜ) :
      (if (N G z ∩ U).card = 2 then 1 else 0) ≤
        (if (N G z ∩ U).card = 2 ∧ cross G U z = 0 then 1 else 0) + cross G U z := by
    split_ifs <;> omega
  have sub : Patch.Narrow.special21 G U ⊆
      (Uᶜ.filter fun z => (N G z ∩ U).card = 2 ∧ cross G U z = 0) := by
    intro z hz
    obtain ⟨zo,_,ht,_,p,_⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨zo,ht,p⟩
  have cost := sum_le_sum load
  rw [← mul_sum,sum_add_distrib] at cost
  have high := sum_le_sum pairs
  rw [edge_sum G Uᶜ U,walk,sum_add_distrib,sum_add_distrib,sum_const,
    smul_eq_mul,card_compl,Fintype.card_fin,← card_filter,← mul_sum] at high
  have pure := sum_le_sum clean
  rw [sum_add_distrib,← card_filter,← card_filter] at pure
  have many := special.trans (card_le_card sub)
  have incl : (Uᶜ.filter fun z => (N G z ∩ U).card = 2 ∧ cross G U z = 0) ⊆
      (Uᶜ.filter fun z => (N G z ∩ U).card = 2) := by
    intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.1⟩
  have order := card_le_card incl
  constructor <;> omega

end E151Next.Frontier14.Slope.Single
#print axioms E151Next.Frontier14.Slope.Single.many_pairs
