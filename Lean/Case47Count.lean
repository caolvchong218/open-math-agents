import Case48Dual
import Results52
namespace E151Next
open SimpleGraph Finset E151Bounded E151Bounded.Link11 OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))

noncomputable def ordinaryOuter (u : Fin n) := (outer G u).filter
  (fun y => c G u y ≤ 2 ∧ ¬ (c G u y = 2 ∧
    ∀ w ∈ N G u, G.Adj y w → ∀ z, G.Adj y z → ¬ G.Adj w z))

/-- Each outside vertex costs at least three walks, less a discount of two
for ordinary vertices and one for the double triangle-free exception. -/
theorem outside_count (H : DegreeData G) (u : Fin n) (hd : (N G u).card = 10)
    (ho : (ordinaryOuter G u).card ≤ 10) (he : (dualOuter G u).card ≤ 17)
    (ht : 20 ≤ linkSum G u) (hn : 47 ≤ n) : False := by
  have localCount (y : Fin n) :
      3 + (if y ∈ N G u then c G u y else 0) +
        (if y = u then (N G u).card else 0) ≤
      c G u y + (if y = u then 3 else 0) + (if y ∈ N G u then 3 else 0) +
        (if y ∈ ordinaryOuter G u then 2 else 0) + (if y ∈ dualOuter G u then 1 else 0) := by
    by_cases hy : y = u
    · subst y
      have hc : c G u u = (N G u).card := by
        unfold c
        rw [filter_true_of_mem (fun _ hj => (memN G).mp hj)]
      simp [ordinaryOuter,dualOuter,outer,memN,hc,Nat.add_comm]
    by_cases adj : G.Adj u y
    · simp [ordinaryOuter,dualOuter,outer,memN,hy,adj,Nat.add_comm]
    have yo : y ∈ outer G u := mem_filter.mpr ⟨mem_univ _,hy,adj⟩
    have yn : y ∉ N G u := fun h => adj ((memN G).mp h)
    obtain ⟨w,hw,hw'⟩ := H.diam u y (Ne.symm hy) adj
    have hp : 0 < c G u y := card_pos.mpr
      ⟨w,mem_filter.mpr ⟨(memN G).mpr hw,hw'⟩⟩
    simp only [if_neg hy, if_neg yn, add_zero]
    by_cases he' : y ∈ dualOuter G u
    · have hc := (mem_filter.mp he').2.1
      rw [if_pos he']
      omega
    by_cases hle : c G u y ≤ 2
    · have hyo : y ∈ ordinaryOuter G u := mem_filter.mpr
        ⟨yo,hle,fun h => he' (mem_filter.mpr ⟨yo,h⟩)⟩
      rw [if_pos hyo]
      omega
    omega
  have hs := sum_le_sum (s := univ) (fun y _ => localCount y)
  simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, card_univ,
    Fintype.card_fin, filter_mem_eq_inter, univ_inter, mul_one] at hs
  have hself : (univ.filter fun y : Fin n => y = u) = {u} := by ext; simp
  rw [hself,card_singleton,hd,csum G u univ] at hs
  have upper : (∑ x ∈ N G u, (univ.filter (G.Adj x)).card) ≤ 100 := by
    calc
      _ ≤ ∑ _x ∈ N G u, 10 := sum_le_sum (fun x _ => Nat.le_of_lt_succ (H.deg x))
      _ = 100 := by simp [hd]
  unfold linkSum at ht
  omega

theorem via_swaps (swap : ∀ v, (N G v).card = 10 → (ordinaryOuter G v).card ≤ 10)
    {U : Finset (Fin n)} (H : DegreeData G) (K : CoreData G U)
    (strong : ∀ v ∈ U, 20 ≤ linkSum G v) (hn : 47 ≤ n) : False := by
  obtain ⟨u,hu,hd⟩ := full_exists G H K hn
  exact outside_count G H u hd (swap u hd) (dual_bound G H K hu hd) (strong u hu) hn
end E151Next
#print axioms E151Next.via_swaps
